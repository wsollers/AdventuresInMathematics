# -*- coding: utf-8 -*-
"""retype.py <read_doc result> a|b|c : the three batches that move "Set Theory
Notes" from `Type u` to `Type` (18 December 2026).
a: replaceAllText requests (checked against the text as read)
b: index deletes, built from a read taken after a
c: code-font requests for the new sentences, from a read taken after b"""
import json, sys, io

REPL = [  # (old, new) applied in order; later olds are matched after earlier replacements
    ("Type u", "Type"),
    ("ZFCSet.{u}", "ZFCSet"),
    ("declares a universe, declares the type of sets,", "says which universe the sets live in, declares the type of sets,"),
    ("The type of sets has to live somewhere, so the next line declares a universe for it.",
     "The type of sets has to live somewhere. In Lean every type lives in a universe, and we put the sets in the first one, Type."),
    ("The line universe u gives the name u to a universe level. After it, Type means “the universe at level u”, whichever level that turns out to be. Because the level is left open, the declarations below hold at every level, and we never have to choose one.",
     "Type is the first universe, and ordinary mathematical objects live there. Lean can also leave the level open: universe u names a level, and Type u is the universe at that level. A declaration made that way exists once for every level. We do not do that for sets, because ZFC has one universe of sets."),
    ("First, a repair: one universe for both sides of ∈", "First, a repair: one universe of sets"),
    ("In “Starting Out” membership was declared for two sets of type ZFCSet, with no universe level written. The type ZFCSet was declared in Type, so there is one type of sets at each level. Where no level is written, Lean gives each occurrence of ZFCSet a level of its own.",
     "The type of sets was first declared in Type u, with the level u left open. That gave one type of sets at each level. Membership was then declared for two sets of type ZFCSet with no level written, and where no level is written Lean gives each occurrence of ZFCSet a level of its own."),
    ("The repair names the level in the two lines that set up membership.",
     "There are two repairs. One writes the level at every use, as ZFCSet.{u}, so that both sides of ∈ are the same type. The other gives the sets a single universe. The file now uses the second: ZFC has one universe of sets, and one type is enough."),
    ("These two lines replace the ones shown in “Starting Out”. Membership is now a relation between two sets of the same level, and each statement built on it has one level.",
     "This line replaces the one first written, and “Starting Out” above now shows it. With one type of sets, membership relates two sets of the same type, and no level has to be written anywhere."),
    ("With the levels shown, #check ZFCSet.Mem reports one level, u, for both sets, so the repair has worked.",
     "With the first declaration, #check ZFCSet.Mem printed two different levels for its two sets. Now it prints none, because there is one type of sets."),
]
# code-font fragments of the new sentences: (sentence start, [fragments in order of appearance])
MONO = [
    ("The type of sets has to live somewhere. In Lean", ["Type."]),
    ("Type is the first universe, and ordinary", ["Type", "universe u", "Type u"]),
    ("The type of sets was first declared in", ["Type u", " u ", "ZFCSet", "ZFCSet"]),
    ("There are two repairs.", ["ZFCSet.{u}", "∈"]),
    ("With the first declaration,", ["#check ZFCSet.Mem"]),
]

d = json.load(io.open(sys.argv[1], encoding="utf-8")); c = d.get("content", d)
body = c["tabs"][0]["documentTab"]["body"]["content"]
paras, tables = [], []
def walk(content, cell=None):
    for el in content:
        if "paragraph" in el:
            t = "".join(r.get("textRun", {}).get("content", "") for r in el["paragraph"]["elements"])
            paras.append([el["startIndex"], el["endIndex"], t, cell])
        elif "table" in el:
            tables.append(el)
            for row in el["table"]["tableRows"]:
                for cl in row["tableCells"]:
                    walk(cl["content"], el["startIndex"])
walk(body)
print("revision", c["revisionId"], file=sys.stderr)
mode = sys.argv[2]
if mode == "a":
    texts = [p[2] for p in paras]
    reqs = []
    for old, new in REPL:
        n = sum(t.count(old) for t in texts)
        print(n, repr(old[:50]), file=sys.stderr)
        texts = [t.replace(old, new) for t in texts]
        reqs.append({"replaceAllText": {"containsText": {"text": old, "matchCase": True}, "replaceText": new}})
    print(json.dumps(reqs, ensure_ascii=True))
elif mode == "b":
    def table_with(first):
        for t in tables:
            cell = t["table"]["tableRows"][0]["tableCells"][0]["content"]
            txt = "".join(r.get("textRun", {}).get("content", "") for e in cell for r in e.get("paragraph", {}).get("elements", []))
            if txt.startswith(first):
                return t, cell, txt
        raise SystemExit("no table " + first)
    dels = []
    # 1. part 2: the code block `universe u`
    t, cell, txt = table_with("universe u\n"); assert txt == "universe u\n", txt
    dels.append((t["startIndex"], t["endIndex"], "table universe u"))
    # 2. part 2, the file so far: the line `universe u` and the blank line after it
    t, cell, txt = table_with("namespace Aim\n\nuniverse u\n")
    a = cell[0]["startIndex"] + txt.index("universe u\n")
    dels.append((a, a + len("universe u\n\n"), "lines universe u"))
    # 3. part 4: the repair code block becomes one line
    t, cell, txt = table_with("axiom Mem (x A : ZFCSet) : Prop\n\ninstance : Membership ZFCSet ZFCSet where\n  mem")
    a = cell[0]["startIndex"]
    dels.append((a, a + len(txt) - 1, "repair code", "axiom ZFCSet : Type"))
    # 4. part 4: the spacer paragraph and the Lean note "Universe annotations"
    n, ncell, ntxt = table_with("Lean note — Universe annotations.")
    assert n["startIndex"] == t["endIndex"] + 1, (n["startIndex"], t["endIndex"])
    dels.append((t["endIndex"], n["endIndex"], "spacer + note"))
    reqs = []
    for x in sorted(dels, key=lambda x: -x[0]):
        print(x, file=sys.stderr)
        reqs.append({"deleteContentRange": {"range": {"startIndex": x[0], "endIndex": x[1]}}})
        if len(x) > 3:
            reqs.append({"insertText": {"location": {"index": x[0]}, "text": x[3]}})
    print(json.dumps(reqs, ensure_ascii=True))
else:
    reqs = []
    mono = {"weightedFontFamily": {"fontFamily": "Roboto Mono", "weight": 400}}
    for start, frags in MONO:
        hits = [p for p in paras if start in p[2]]
        assert len(hits) == 1, (start, len(hits))
        p = hits[0]; pos = p[2].index(start)
        for f in frags:
            k = p[2].index(f, pos); core = f.strip().rstrip(".") if f != "ZFCSet.{u}" else f
            a = p[0] + k + f.index(core)
            reqs.append({"updateTextStyle": {"range": {"startIndex": a, "endIndex": a + len(core)}, "textStyle": mono, "fields": "weightedFontFamily"}})
            print(repr(p[2][k + f.index(core):k + f.index(core) + len(core)]), a, file=sys.stderr)
            pos = k + len(f)
    hits = [p for p in paras if p[2] == "axiom ZFCSet : Type\n" and p[3] is not None]
    print("code cells with the one line:", [(h[0], h[3]) for h in hits], file=sys.stderr)
    for h in hits:
        reqs.append({"updateTextStyle": {"range": {"startIndex": h[0], "endIndex": h[1] - 1}, "textStyle": mono, "fields": "weightedFontFamily"}})
    print(json.dumps(reqs, ensure_ascii=True))
