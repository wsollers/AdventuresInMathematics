# -*- coding: utf-8 -*-
"""check_doc.py <read_doc result> [batch-style.json]
Prints the outline of the document; with a style batch, checks every
range and table start in it against the document as read."""
import json, sys, io

d = json.load(io.open(sys.argv[1], encoding="utf-8"))
c = d.get("content", d)
tab = c["tabs"][0]["documentTab"]
chars, tables, paras = {}, {}, []


def walk(content):
    for el in content:
        if "paragraph" in el:
            p = el["paragraph"]
            paras.append((el["startIndex"], el["endIndex"], p["paragraphStyle"].get("namedStyleType"), p))
            for r in p["elements"]:
                if "textRun" in r:
                    for k, ch in enumerate(r["textRun"]["content"]):
                        chars[r["startIndex"] + k] = (ch, r["textRun"]["textStyle"])
        elif "table" in el:
            tables[el["startIndex"]] = el
            for row in el["table"]["tableRows"]:
                for cell in row["tableCells"]:
                    walk(cell["content"])


walk(tab["body"]["content"])
text = lambda a, b: "".join(chars.get(i, ("¦",))[0] for i in range(a, b))
print("revision", c["revisionId"])
print("end", tab["body"]["content"][-1]["endIndex"], "tables at", sorted(tables))
if len(sys.argv) > 2:
    bad = 0
    for rq in json.load(io.open(sys.argv[2], encoding="utf-8")):
        (kind, body), = rq.items()
        if "range" in body:
            a, b = body["range"]["startIndex"], body["range"]["endIndex"]
            if kind == "updateTextStyle" and body["fields"] in ("weightedFontFamily", "bold", "italic", "bold,italic") and b - a < 60:
                print("  %-12s %r" % (body["fields"][:12], text(a, b)))
            elif kind == "updateParagraphStyle" and "namedStyleType" in body["paragraphStyle"]:
                t = text(a, b); ok = t.endswith("\n") and "\n" not in t[:-1]
                bad += not ok; print("  HEADING", ok, repr(t))
            else:
                t = text(a, min(b, a + 30)); print("  %-20s %d-%d %r" % (kind[6:] + ":" + body["fields"][:14], a, b, t))
        else:
            loc = body.get("tableStartLocation") or body["tableRange"]["tableCellLocation"]["tableStartLocation"]
            ok = loc["index"] in tables; bad += not ok
            if not ok: print("  BAD TABLE START", loc["index"])
    print("bad:", bad)
else:
    for a, b, st, p in paras:
        print(a, b, st, repr(text(a, b))[:70])
