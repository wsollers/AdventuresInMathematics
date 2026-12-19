# -*- coding: utf-8 -*-
"""fix_union.py <read_doc result> <font>|- [tree]
tree: replace the diagram of the union part by the aligned one.
font: give every big-union sign from "The Union Axiom" on this font ("-" for none)."""
import json, sys, io
OLD = ["              F", "       +------+------+", "       A      B      C",
       "     / | \\  / | \\  / | \\", "    1  2  3 3 4  5 5 6  7"]
NEW = ["               F", "       +-------+-------+", "       A       B       C",
       "     / | \\   / | \\   / | \\", "    1  2  3 3  4  5 5  6  7"]
d = json.load(io.open(sys.argv[1], encoding="utf-8")); c = d.get("content", d)
font, tree = sys.argv[2], len(sys.argv) > 3
paras = []
def walk(content):
    for el in content:
        if "paragraph" in el:
            t = "".join(r.get("textRun", {}).get("content", "") for r in el["paragraph"]["elements"])
            paras.append((el["startIndex"], t))
        elif "table" in el:
            for row in el["table"]["tableRows"]:
                for cl in row["tableCells"]:
                    walk(cl["content"])
walk(c["tabs"][0]["documentTab"]["body"]["content"])
print("revision", c["revisionId"], file=sys.stderr)
reqs, shift, at = [], 0, None
mono = {"weightedFontFamily": {"fontFamily": "Roboto Mono", "weight": 400}}
if tree:
    i = [k for k, p in enumerate(paras) if p[1] == OLD[0] + "\n"]
    assert len(i) == 1, i
    i = i[0]
    assert [p[1] for p in paras[i:i + 5]] == [l + "\n" for l in OLD]
    at = paras[i][0]
    old, new = "\n".join(OLD), "\n".join(NEW)
    shift = len(new) - len(old)
    reqs += [{"deleteContentRange": {"range": {"startIndex": at, "endIndex": at + len(old)}}},
             {"insertText": {"location": {"index": at}, "text": new}},
             {"updateTextStyle": {"range": {"startIndex": at, "endIndex": at + len(new)}, "textStyle": mono, "fields": "weightedFontFamily"}},
             {"updateParagraphStyle": {"range": {"startIndex": at, "endIndex": at + len(new)},
                                       "paragraphStyle": {"spaceBelow": {"magnitude": 0, "unit": "PT"}, "lineSpacing": 100}, "fields": "spaceBelow,lineSpacing"}}]
    print("tree at", at, "shift", shift, file=sys.stderr)
if font != "-":
    start = [p[0] for p in paras if p[1] == "The Union Axiom\n"][0]
    n = 0
    for a, t in paras:
        if a < start: continue
        for k, ch in enumerate(t):
            if ch == "\u22c3":
                x = a + k + (shift if at is not None and a + k > at else 0)
                reqs.append({"updateTextStyle": {"range": {"startIndex": x, "endIndex": x + 1},
                             "textStyle": {"weightedFontFamily": {"fontFamily": font, "weight": 400}}, "fields": "weightedFontFamily"}})
                n += 1
    print("union signs", n, file=sys.stderr)
print(json.dumps(reqs, ensure_ascii=True))
