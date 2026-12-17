# Proof log

Started 16 December 2026, on William's instruction: "Lets start a log with
the rigorous english version of the proof. Then we will work that to the
lean."

One file for each theorem, named by its Lean name. The theorems are taken in
the order of [architecture/proof-order.md](../../architecture/proof-order.md).

## What an entry holds

1. A table: the source and page, the Lean name and file, and the state of
   the English proof and of the Lean proof.
2. The statement, in English and as the Lean file has it.
3. What may be used: the axioms and the lemmas already proved.
4. The proof in English, in numbered steps. Each step has a claim and a
   proof, and each line of the proof names what it uses.
5. A table of which step uses what.
6. What is to be settled before the Lean is written.
7. Troubles: the questions and errors met while working the proof.

The English proof is written first and the Lean is worked from it. The log
does not hold the Lean proof; that is in the file under `Aim/`.

## Entries

| # | Lean name | File | Source | English | Lean |
|---:|---|---|---|---|---|
| 1 | [`recursion`](recursion.md) | `Aim/PeanoSystem/Theorems/Recursion.lean` | Feferman, Theorem 3.4, pp. 68–70 | written 16 December 2026 | open |

That the log is a folder with one file for each theorem, and the layout of
an entry, were chosen by Claude and can be changed.
