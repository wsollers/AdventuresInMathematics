# -*- coding: utf-8 -*-
"""verify.py <read_doc result>

Checks that the two generators in this folder still say what the Google
Doc "Category Theory Notes" says. It runs each generator with placeholder
indices into a temporary folder, takes the text of its insert requests,
and compares it, paragraph by paragraph, with the document as read (from
the first Heading 1 to the end). Empty paragraphs are ignored on both
sides. Formatting is not compared; check_doc.py does that for a batch.

Exit code 0 when the texts agree, 1 when they do not.
"""
import difflib, io, json, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
GENERATORS = [("add_parts_1_2.py", "batch-insert.json"), ("add_part_3.py", "p3-insert.json")]


def generated():
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, DOCGEN_OUT=tmp, PYTHONIOENCODING="utf-8")
        for script, batch in GENERATORS:
            r = subprocess.run([sys.executable, os.path.join(HERE, script), "1", "2"],
                               env=env, capture_output=True, text=True, encoding="utf-8")
            if r.returncode != 0:
                sys.exit("%s failed:\n%s" % (script, r.stderr))
            last = r.stdout.strip().split("\n")[-1]
            print("%-18s %s" % (script, last))
            for rq in json.load(io.open(os.path.join(tmp, batch), encoding="utf-8")):
                if "insertText" in rq:
                    out += [t for t in rq["insertText"]["text"].split("\n") if t.strip()]
    return out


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


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    gen, doc = generated(), in_document(sys.argv[1])
    diff = list(difflib.unified_diff(doc, gen, "document", "generators", lineterm="", n=0))
    for line in diff:
        print(line[:200])
    print("paragraphs: document %d, generators %d; %s" % (
        len(doc), len(gen), "the texts agree" if not diff else "THE TEXTS DIFFER"))
    sys.exit(1 if diff else 0)
