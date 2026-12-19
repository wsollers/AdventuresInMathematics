# -*- coding: utf-8 -*-
"""Give chosen signs a font that has them, so Docs does not fall back to a small one.
Run:  python fix_font.py <saved read_doc result> <font> <first index> <signs as hex code points...>
Writes fix-font.json (ASCII) to the output folder and prints the count per sign."""
import io, json, os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT

path, font, first = sys.argv[1], sys.argv[2], int(sys.argv[3])
signs = [chr(int(h, 16)) for h in sys.argv[4:]]
d = json.load(io.open(path, encoding="utf-8")); c = d.get("content", d)
body = c["tabs"][0]["documentTab"]["body"]["content"]
ranges, count = [], collections.Counter()

def walk(items):
    for it in items:
        if "paragraph" in it:
            for el in it["paragraph"]["elements"]:
                tr = el.get("textRun")
                if not tr: continue
                have = tr.get("textStyle", {}).get("weightedFontFamily", {}).get("fontFamily")
                pos = el["startIndex"]
                for ch in tr["content"]:
                    n = len(ch.encode("utf-16-le")) // 2
                    if ch in signs and have != font and pos >= first:
                        count[ch] += 1
                        if ranges and ranges[-1][1] == pos: ranges[-1][1] = pos + n
                        else: ranges.append([pos, pos + n])
                    pos += n
        elif "table" in it:
            for row in it["table"]["tableRows"]:
                for cell in row["tableCells"]:
                    walk(cell["content"])
walk(body)
reqs = [{"updateTextStyle": {"range": {"startIndex": a, "endIndex": b},
         "textStyle": {"weightedFontFamily": {"fontFamily": font, "weight": 400}},
         "fields": "weightedFontFamily"}} for a, b in ranges]
io.open(os.path.join(OUT, "fix-font.json"), "w").write(json.dumps(reqs, ensure_ascii=True, separators=(",", ":")))
print("revision of this read:", c["revisionId"])
print({("U+%04X" % ord(k)): v for k, v in count.items()}, "ranges", len(reqs))
