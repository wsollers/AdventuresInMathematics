# -*- coding: utf-8 -*-
"""Compares what a document's generators say with the document as read.

Each generator is run with placeholder indices into a temporary folder.
The text of its insert requests is compared, paragraph by paragraph, with
the document from its first Heading 1 to its end. Empty paragraphs are
ignored on both sides. Formatting is not compared; check_doc.py does that
for a style batch.

Used by the verify.py of each document folder:
    run(folder, [(script, [arguments], insert batch file), ...], read result)
"""
import difflib, io, json, os, subprocess, sys, tempfile


def generated(folder, generators):
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, DOCGEN_OUT=tmp, PYTHONIOENCODING="utf-8")
        for script, args, batch in generators:
            r = subprocess.run([sys.executable, os.path.join(folder, script)] + args,
                               env=env, capture_output=True, text=True, encoding="utf-8")
            if r.returncode != 0:
                sys.exit("%s failed:\n%s" % (script, r.stderr))
            print("%-22s %s" % (script, r.stdout.strip().split("\n")[-1][:150]))
            out += paragraphs(json.load(io.open(os.path.join(tmp, batch), encoding="utf-8")))
    return out


def paragraphs(requests):
    """The inserted text in document order, one entry per paragraph.

    Requests come in document order, except that docgen fills the cells of
    a table from the last cell to the first, so that earlier indices stay
    valid. The cell texts of each table are put back in order here."""
    out, i = [], 0
    while i < len(requests):
        rq = requests[i]
        i += 1
        if "insertText" in rq:
            out.append(rq["insertText"]["text"])
        elif "insertTable" in rq:
            cells, n = [], rq["insertTable"]["rows"] * rq["insertTable"]["columns"]
            while (i < len(requests) and len(cells) < n and "insertText" in requests[i]
                   and (not cells or requests[i]["insertText"]["location"]["index"]
                        < cells[-1]["insertText"]["location"]["index"])):
                cells.append(requests[i])
                i += 1
            out += [c["insertText"]["text"] for c in reversed(cells)]
    return [t for text in out for t in text.split("\n") if t.strip()]


def in_document(path):
    d = json.load(io.open(path, encoding="utf-8"))
    body = d.get("content", d)["tabs"][0]["documentTab"]["body"]["content"]
    out, started = [], False

    def walk(content, top):
        nonlocal started
        for el in content:
            if "paragraph" in el:
                p = el["paragraph"]
                if top and p["paragraphStyle"].get("namedStyleType") == "HEADING_1":
                    started = True
                t = "".join(r.get("textRun", {}).get("content", "") for r in p["elements"]).rstrip("\n")
                if started and t.strip():
                    out.append(t)
            elif "table" in el:
                for row in el["table"]["tableRows"]:
                    for cell in row["tableCells"]:
                        walk(cell["content"], False)

    walk(body, True)
    return out


def run(folder, generators, read_path):
    gen, doc = generated(folder, generators), in_document(read_path)
    diff = list(difflib.unified_diff(doc, gen, "document", "generators", lineterm="", n=0))
    for line in diff:
        print(line[:200])
    changed = sum(1 for l in diff if l[:1] in "+-" and l[:3] not in ("+++", "---"))
    print("paragraphs: document %d, generators %d; %s" % (
        len(doc), len(gen),
        "the texts agree" if not diff else "THE TEXTS DIFFER in %d lines" % changed))
    sys.exit(1 if diff else 0)
