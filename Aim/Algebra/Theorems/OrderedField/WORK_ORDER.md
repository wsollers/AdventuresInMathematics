# Order of work for the ordered-field lemmas

A temporary worklist. Work through the files in this order, top to
bottom in each. Every lemma comes after the lemmas its usual proof uses,
so nothing that is needed stands below the place where it is needed.

- **#** is the place in the order. Click a lemma name to open it.
- Only lemmas with an open proof are listed. A proved lemma is left out.
- **Uses** names earlier open lemmas by number; hover over a number to
  see the name. A lemma that is already proved, in this folder or
  outside it, is given by name.
- The Uses column is a reading of the standard proofs. It was not
  compiled. A proof may go another way and use a different earlier lemma.
- The line numbers in the links were looked up when this file was made.
  They drift as proofs are written; the links still open the right file.

49 open lemmas when this file was made. The 5 already proved are left out.

## [Addition.lean](Addition.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 1 | [`add_lt_add_right`](Addition.lean#L63) | [`add_le_add_right`](Addition.lean#L19), [`le_of_add_le_add_right`](Addition.lean#L33), [`lt_iff_le_and_ne`](../../../OrderTheory/PartialOrder.lean#L77) |
| 2 | [`add_lt_add_left`](Addition.lean#L68) | [1](Addition.lean#L63 "add_lt_add_right"), commutativity of `+` |
| 3 | [`lt_of_add_lt_add_right`](Addition.lean#L73) | [`add_le_add_right`](Addition.lean#L19), [`not_lt`](../../../OrderTheory/TotalOrder.lean#L73) |
| 4 | [`lt_of_add_lt_add_left`](Addition.lean#L78) | [3](Addition.lean#L73 "lt_of_add_lt_add_right"), commutativity of `+` |
| 5 | [`add_lt_add`](Addition.lean#L83) | [1](Addition.lean#L63 "add_lt_add_right"), [2](Addition.lean#L68 "add_lt_add_left"), [`lt_trans`](../../../OrderTheory/Preorder.lean#L63) |

## [Negation.lean](Negation.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 6 | [`neg_le_neg`](Negation.lean#L17) | [`add_le_add_right`](Addition.lean#L19), [`add_le_add_left`](Addition.lean#L25), either one is enough |
| 7 | [`neg_le_neg_iff`](Negation.lean#L22) | [6](Negation.lean#L17 "neg_le_neg"), [`neg_neg`](../Operation.lean#L249) |
| 8 | [`neg_lt_neg`](Negation.lean#L27) | [1](Addition.lean#L63 "add_lt_add_right"), [2](Addition.lean#L68 "add_lt_add_left"), either one is enough |
| 9 | [`neg_lt_neg_iff`](Negation.lean#L32) | [8](Negation.lean#L27 "neg_lt_neg"), [`neg_neg`](../Operation.lean#L249) |
| 10 | [`neg_lt_zero`](Negation.lean#L37) | [9](Negation.lean#L32 "neg_lt_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 11 | [`neg_pos`](Negation.lean#L42) | [9](Negation.lean#L32 "neg_lt_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 12 | [`neg_le_zero`](Negation.lean#L47) | [7](Negation.lean#L22 "neg_le_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 13 | [`neg_nonneg`](Negation.lean#L52) | [7](Negation.lean#L22 "neg_le_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 14 | [`neg_neg_of_pos`](Negation.lean#L57) | [10](Negation.lean#L37 "neg_lt_zero") |
| 15 | [`neg_pos_of_neg`](Negation.lean#L62) | [11](Negation.lean#L42 "neg_pos") |
| 16 | [`neg_nonpos_of_nonneg`](Negation.lean#L66) | [12](Negation.lean#L47 "neg_le_zero") |
| 17 | [`neg_nonneg_of_nonpos`](Negation.lean#L71) | [13](Negation.lean#L52 "neg_nonneg") |

## [Subtraction.lean](Subtraction.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 18 | [`sub_nonneg`](Subtraction.lean#L17) | [`add_le_add_right`](Addition.lean#L19), [`le_of_add_le_add_right`](Addition.lean#L33) |
| 19 | [`sub_pos`](Subtraction.lean#L22) | [1](Addition.lean#L63 "add_lt_add_right"), [3](Addition.lean#L73 "lt_of_add_lt_add_right") |

## [Multiplication.lean](Multiplication.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 20 | [`mul_nonneg`](Multiplication.lean#L19) | [`mul_pos`](../../Laws/Ordered.lean#L27), [`lt_or_eq_of_le`](../../../OrderTheory/PartialOrder.lean#L72), [`zero_mul`](../Field.lean#L42), [`mul_zero`](../Field.lean#L31) |
| 21 | [`mul_lt_mul_of_pos_right`](Multiplication.lean#L24) | [19](Subtraction.lean#L22 "sub_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`sub_mul`](../Field.lean#L83) |
| 22 | [`mul_lt_mul_of_pos_left`](Multiplication.lean#L29) | [21](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), commutativity of `*` |
| 23 | [`mul_le_mul_of_nonneg_right`](Multiplication.lean#L34) | [18](Subtraction.lean#L17 "sub_nonneg"), [20](Multiplication.lean#L19 "mul_nonneg"), [`sub_mul`](../Field.lean#L83) |
| 24 | [`mul_le_mul_of_nonneg_left`](Multiplication.lean#L39) | [23](Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), commutativity of `*` |
| 25 | [`mul_lt_mul_of_neg_right`](Multiplication.lean#L44) | [9](Negation.lean#L32 "neg_lt_neg_iff"), [15](Negation.lean#L62 "neg_pos_of_neg"), [21](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [`mul_neg`](../Field.lean#L69) |
| 26 | [`mul_lt_mul_of_neg_left`](Multiplication.lean#L49) | [25](Multiplication.lean#L44 "mul_lt_mul_of_neg_right"), commutativity of `*` |
| 27 | [`mul_le_mul_of_nonpos_right`](Multiplication.lean#L54) | [7](Negation.lean#L22 "neg_le_neg_iff"), [17](Negation.lean#L71 "neg_nonneg_of_nonpos"), [23](Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), [`mul_neg`](../Field.lean#L69) |
| 28 | [`mul_le_mul_of_nonpos_left`](Multiplication.lean#L59) | [27](Multiplication.lean#L54 "mul_le_mul_of_nonpos_right"), commutativity of `*` |

## [Signs.lean](Signs.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 29 | [`mul_self_pos`](Signs.lean#L22) | [15](Negation.lean#L62 "neg_pos_of_neg"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51), [`neg_mul`](../Field.lean#L55), [`mul_neg`](../Field.lean#L69), [`neg_neg`](../Operation.lean#L249) |
| 30 | [`mul_self_nonneg`](Signs.lean#L27) | [29](Signs.lean#L22 "mul_self_pos"), [`zero_mul`](../Field.lean#L42) |
| 31 | [`zero_lt_one`](Signs.lean#L31) | [29](Signs.lean#L22 "mul_self_pos"), [`zero_ne_one`](../../Laws/Operation.lean#L90) |
| 32 | [`zero_le_one`](Signs.lean#L35) | [31](Signs.lean#L31 "zero_lt_one") |

## [Inverse.lean](Inverse.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 33 | [`inv_pos`](Inverse.lean#L17) | [21](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [31](Signs.lean#L31 "zero_lt_one"), [`inv_ne_zero`](../Field.lean#L91), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51) |
| 34 | [`inv_neg`](Inverse.lean#L22) | [21](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [31](Signs.lean#L31 "zero_lt_one"), [`inv_ne_zero`](../Field.lean#L91), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51) |

## [Division.lean](Division.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 35 | [`div_pos`](Division.lean#L19) | [33](Inverse.lean#L17 "inv_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27) |
| 36 | [`div_nonneg`](Division.lean#L24) | [20](Multiplication.lean#L19 "mul_nonneg"), [33](Inverse.lean#L17 "inv_pos") |
| 37 | [`div_le_div_right`](Division.lean#L29) | [23](Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), [33](Inverse.lean#L17 "inv_pos") |
| 38 | [`div_lt_div_right`](Division.lean#L34) | [21](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [33](Inverse.lean#L17 "inv_pos") |
| 39 | [`div_le_div_right_of_neg`](Division.lean#L39) | [27](Multiplication.lean#L54 "mul_le_mul_of_nonpos_right"), [34](Inverse.lean#L22 "inv_neg") |
| 40 | [`div_lt_div_right_of_neg`](Division.lean#L44) | [25](Multiplication.lean#L44 "mul_lt_mul_of_neg_right"), [34](Inverse.lean#L22 "inv_neg") |
| 41 | [`div_le_iff`](Division.lean#L49) | [37](Division.lean#L29 "div_le_div_right") |
| 42 | [`div_lt_iff`](Division.lean#L54) | [38](Division.lean#L34 "div_lt_div_right") |
| 43 | [`le_div_iff`](Division.lean#L59) | [37](Division.lean#L29 "div_le_div_right") |
| 44 | [`lt_div_iff`](Division.lean#L64) | [38](Division.lean#L34 "div_lt_div_right") |

## [Halves.lean](Halves.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 45 | [`two_pos`](Halves.lean#L26) | [5](Addition.lean#L83 "add_lt_add"), [31](Signs.lean#L31 "zero_lt_one"), [`two_eq_one_add_one`](../../Numerals.lean#L51) |
| 46 | [`half_pos`](Halves.lean#L33) | [35](Division.lean#L19 "div_pos"), [45](Halves.lean#L26 "two_pos") |
| 47 | [`add_halves`](Halves.lean#L40) | [45](Halves.lean#L26 "two_pos"), for `2 ≠ 0`; the field axioms |
| 48 | [`midpoint_between`](Halves.lean#L48) | [1](Addition.lean#L63 "add_lt_add_right"), [2](Addition.lean#L68 "add_lt_add_left"), [42](Division.lean#L54 "div_lt_iff"), [44](Division.lean#L64 "lt_div_iff"), [45](Halves.lean#L26 "two_pos") |
| 49 | [`le_of_forall_pos_le_add`](Halves.lean#L62) | [2](Addition.lean#L68 "add_lt_add_left"), [19](Subtraction.lean#L22 "sub_pos"), [46](Halves.lean#L33 "half_pos"), [47](Halves.lean#L40 "add_halves"), [`not_le`](../../../OrderTheory/TotalOrder.lean#L62) |

## Small facts the proofs will want that are not in the project

Each is a few rewrites, done inline or as a `have`.

- `(-a) * (-b) = a * b`
- `x * 2 = x + x`
- `2 ≠ 0`
