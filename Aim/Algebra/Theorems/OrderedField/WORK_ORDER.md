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

88 open lemmas when this file was made. The 6 already proved are left out.

## [Addition.lean](Addition.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 1 | [`add_lt_add_left`](Addition.lean#L83) | [`add_lt_add_right`](Addition.lean#L63), commutativity of `+` |
| 2 | [`lt_of_add_lt_add_right`](Addition.lean#L88) | [`add_le_add_right`](Addition.lean#L19), [`lt_of_not_ge`](../../../OrderTheory/TotalOrder.lean#L39), [`not_le_of_gt`](../../../OrderTheory/Preorder.lean#L43) |
| 3 | [`lt_of_add_lt_add_left`](Addition.lean#L93) | [2](Addition.lean#L88 "lt_of_add_lt_add_right"), commutativity of `+` |
| 4 | [`add_lt_add`](Addition.lean#L98) | [1](Addition.lean#L83 "add_lt_add_left"), [`add_lt_add_right`](Addition.lean#L63), [`lt_trans`](../../../OrderTheory/Preorder.lean#L63) |
| 5 | [`add_lt_add_of_le_of_lt`](Addition.lean#L110) | [1](Addition.lean#L83 "add_lt_add_left"), [`add_le_add_right`](Addition.lean#L19), [`lt_of_le_of_lt`](../../../OrderTheory/Preorder.lean#L95) |
| 6 | [`add_lt_add_of_lt_of_le`](Addition.lean#L117) | [`add_lt_add_right`](Addition.lean#L63), [`add_le_add_left`](Addition.lean#L25), [`lt_of_lt_of_le`](../../../OrderTheory/Preorder.lean#L80) |
| 7 | [`add_le_add_iff_left`](Addition.lean#L124) | [`add_le_add_left`](Addition.lean#L25), [`le_of_add_le_add_left`](Addition.lean#L44) |
| 8 | [`add_le_add_iff_right`](Addition.lean#L131) | [`add_le_add_right`](Addition.lean#L19), [`le_of_add_le_add_right`](Addition.lean#L33) |
| 9 | [`add_lt_add_iff_left`](Addition.lean#L138) | [1](Addition.lean#L83 "add_lt_add_left"), [3](Addition.lean#L93 "lt_of_add_lt_add_left") |
| 10 | [`add_lt_add_iff_right`](Addition.lean#L145) | [2](Addition.lean#L88 "lt_of_add_lt_add_right"), [`add_lt_add_right`](Addition.lean#L63) |

## [AdditionSigns.lean](AdditionSigns.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 11 | [`add_nonneg`](AdditionSigns.lean#L28) | [`add_le_add`](Addition.lean#L55), [`zero_add`](../Operation.lean#L87) |
| 12 | [`add_pos`](AdditionSigns.lean#L35) | [4](Addition.lean#L98 "add_lt_add"), [`zero_add`](../Operation.lean#L87) |
| 13 | [`add_pos_of_pos_of_nonneg`](AdditionSigns.lean#L42) | [6](Addition.lean#L117 "add_lt_add_of_lt_of_le"), [`zero_add`](../Operation.lean#L87) |
| 14 | [`add_pos_of_nonneg_of_pos`](AdditionSigns.lean#L49) | [5](Addition.lean#L110 "add_lt_add_of_le_of_lt"), [`zero_add`](../Operation.lean#L87) |
| 15 | [`add_nonpos`](AdditionSigns.lean#L56) | [`add_le_add`](Addition.lean#L55), [`zero_add`](../Operation.lean#L87) |
| 16 | [`add_neg`](AdditionSigns.lean#L66) | [4](Addition.lean#L98 "add_lt_add"), [`zero_add`](../Operation.lean#L87) |
| 17 | [`lt_add_of_pos_right`](AdditionSigns.lean#L75) | [1](Addition.lean#L83 "add_lt_add_left"), [`add_zero`](../Operation.lean#L80) |
| 18 | [`lt_add_of_pos_left`](AdditionSigns.lean#L82) | [`add_lt_add_right`](Addition.lean#L63), [`zero_add`](../Operation.lean#L87) |

## [Negation.lean](Negation.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 19 | [`neg_le_neg`](Negation.lean#L17) | [`add_le_add_right`](Addition.lean#L19), [`add_le_add_left`](Addition.lean#L25), either one is enough |
| 20 | [`neg_le_neg_iff`](Negation.lean#L22) | [19](Negation.lean#L17 "neg_le_neg"), [`neg_neg`](../Operation.lean#L249) |
| 21 | [`neg_lt_neg`](Negation.lean#L27) | [1](Addition.lean#L83 "add_lt_add_left"), [`add_lt_add_right`](Addition.lean#L63), either one is enough |
| 22 | [`neg_lt_neg_iff`](Negation.lean#L32) | [21](Negation.lean#L27 "neg_lt_neg"), [`neg_neg`](../Operation.lean#L249) |
| 23 | [`neg_lt_zero`](Negation.lean#L37) | [22](Negation.lean#L32 "neg_lt_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 24 | [`neg_pos`](Negation.lean#L42) | [22](Negation.lean#L32 "neg_lt_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 25 | [`neg_nonpos`](Negation.lean#L47) | [20](Negation.lean#L22 "neg_le_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 26 | [`neg_nonneg`](Negation.lean#L52) | [20](Negation.lean#L22 "neg_le_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 27 | [`neg_neg_of_pos`](Negation.lean#L57) | [23](Negation.lean#L37 "neg_lt_zero") |
| 28 | [`neg_pos_of_neg`](Negation.lean#L62) | [24](Negation.lean#L42 "neg_pos") |
| 29 | [`neg_nonpos_of_nonneg`](Negation.lean#L66) | [25](Negation.lean#L47 "neg_nonpos") |
| 30 | [`neg_nonneg_of_nonpos`](Negation.lean#L71) | [26](Negation.lean#L52 "neg_nonneg") |
| 31 | [`neg_lt`](Negation.lean#L80) | [22](Negation.lean#L32 "neg_lt_neg_iff"), [`neg_neg`](../Operation.lean#L249) |
| 32 | [`lt_neg`](Negation.lean#L87) | [22](Negation.lean#L32 "neg_lt_neg_iff"), [`neg_neg`](../Operation.lean#L249) |
| 33 | [`neg_lt_self`](Negation.lean#L94) | [27](Negation.lean#L57 "neg_neg_of_pos"), [`lt_trans`](../../../OrderTheory/Preorder.lean#L63) |

## [Subtraction.lean](Subtraction.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 34 | [`sub_nonneg`](Subtraction.lean#L17) | [`add_le_add_right`](Addition.lean#L19), [`le_of_add_le_add_right`](Addition.lean#L33) |
| 35 | [`sub_pos`](Subtraction.lean#L22) | [2](Addition.lean#L88 "lt_of_add_lt_add_right"), [`add_lt_add_right`](Addition.lean#L63) |
| 36 | [`sub_nonpos`](Subtraction.lean#L30) | [`add_le_add_right`](Addition.lean#L19), [`le_of_add_le_add_right`](Addition.lean#L33) |
| 37 | [`sub_neg`](Subtraction.lean#L38) | [2](Addition.lean#L88 "lt_of_add_lt_add_right"), [`add_lt_add_right`](Addition.lean#L63) |
| 38 | [`sub_lt_sub_right`](Subtraction.lean#L50) | [`add_lt_add_right`](Addition.lean#L63), subtraction is adding the negation |
| 39 | [`sub_lt_sub_left`](Subtraction.lean#L57) | [21](Negation.lean#L27 "neg_lt_neg"), [1](Addition.lean#L83 "add_lt_add_left") |
| 40 | [`sub_lt_sub`](Subtraction.lean#L65) | [38](Subtraction.lean#L50 "sub_lt_sub_right"), [39](Subtraction.lean#L57 "sub_lt_sub_left"), [`lt_trans`](../../../OrderTheory/Preorder.lean#L63) |
| 41 | [`lt_sub_iff_add_lt`](Subtraction.lean#L72) | [10](Addition.lean#L145 "add_lt_add_iff_right"), [`sub_add_cancel_right`](../Operation.lean#L360) |
| 42 | [`sub_lt_iff_lt_add`](Subtraction.lean#L79) | [10](Addition.lean#L145 "add_lt_add_iff_right"), [`sub_add_cancel_right`](../Operation.lean#L360) |

## [Multiplication.lean](Multiplication.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 43 | [`mul_nonneg`](Multiplication.lean#L19) | [`mul_pos`](../../Laws/Ordered.lean#L27), [`lt_or_eq_of_le`](../../../OrderTheory/PartialOrder.lean#L72), [`zero_mul`](../Field.lean#L42), [`mul_zero`](../Field.lean#L31) |
| 44 | [`mul_lt_mul_of_pos_right`](Multiplication.lean#L24) | [35](Subtraction.lean#L22 "sub_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`sub_mul`](../Field.lean#L83) |
| 45 | [`mul_lt_mul_of_pos_left`](Multiplication.lean#L29) | [44](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), commutativity of `*` |
| 46 | [`mul_le_mul_of_nonneg_right`](Multiplication.lean#L34) | [34](Subtraction.lean#L17 "sub_nonneg"), [43](Multiplication.lean#L19 "mul_nonneg"), [`sub_mul`](../Field.lean#L83) |
| 47 | [`mul_le_mul_of_nonneg_left`](Multiplication.lean#L39) | [46](Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), commutativity of `*` |
| 48 | [`mul_lt_mul_of_neg_right`](Multiplication.lean#L44) | [22](Negation.lean#L32 "neg_lt_neg_iff"), [28](Negation.lean#L62 "neg_pos_of_neg"), [44](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [`mul_neg`](../Field.lean#L69) |
| 49 | [`mul_lt_mul_of_neg_left`](Multiplication.lean#L49) | [48](Multiplication.lean#L44 "mul_lt_mul_of_neg_right"), commutativity of `*` |
| 50 | [`mul_le_mul_of_nonpos_right`](Multiplication.lean#L54) | [20](Negation.lean#L22 "neg_le_neg_iff"), [30](Negation.lean#L71 "neg_nonneg_of_nonpos"), [46](Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), [`mul_neg`](../Field.lean#L69) |
| 51 | [`mul_le_mul_of_nonpos_left`](Multiplication.lean#L59) | [50](Multiplication.lean#L54 "mul_le_mul_of_nonpos_right"), commutativity of `*` |
| 52 | [`mul_lt_mul`](Multiplication.lean#L72) | [44](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [47](Multiplication.lean#L39 "mul_le_mul_of_nonneg_left"), [`lt_of_lt_of_le`](../../../OrderTheory/Preorder.lean#L80) |
| 53 | [`mul_lt_mul'`](Multiplication.lean#L79) | [46](Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), [45](Multiplication.lean#L29 "mul_lt_mul_of_pos_left"), [`lt_of_le_of_lt`](../../../OrderTheory/Preorder.lean#L95) |
| 54 | [`lt_of_mul_lt_mul_left`](Multiplication.lean#L86) | [47](Multiplication.lean#L39 "mul_le_mul_of_nonneg_left"), [`lt_of_not_ge`](../../../OrderTheory/TotalOrder.lean#L39), [`not_le_of_gt`](../../../OrderTheory/Preorder.lean#L43) |
| 55 | [`lt_of_mul_lt_mul_right`](Multiplication.lean#L93) | [46](Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), [`lt_of_not_ge`](../../../OrderTheory/TotalOrder.lean#L39), [`not_le_of_gt`](../../../OrderTheory/Preorder.lean#L43) |
| 56 | [`mul_lt_mul_iff_of_pos_left`](Multiplication.lean#L100) | [45](Multiplication.lean#L29 "mul_lt_mul_of_pos_left"), [54](Multiplication.lean#L86 "lt_of_mul_lt_mul_left"), [`le_of_lt`](../../../OrderTheory/Preorder.lean#L32) |
| 57 | [`mul_lt_mul_iff_of_pos_right`](Multiplication.lean#L107) | [44](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [55](Multiplication.lean#L93 "lt_of_mul_lt_mul_right"), [`le_of_lt`](../../../OrderTheory/Preorder.lean#L32) |

## [Signs.lean](Signs.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 58 | [`mul_pos_of_neg_of_neg`](Signs.lean#L27) | [28](Negation.lean#L62 "neg_pos_of_neg"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`neg_mul`](../Field.lean#L55), [`mul_neg`](../Field.lean#L69), [`neg_neg`](../Operation.lean#L249) |
| 59 | [`mul_neg_of_pos_of_neg`](Signs.lean#L34) | [28](Negation.lean#L62 "neg_pos_of_neg"), [24](Negation.lean#L42 "neg_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`mul_neg`](../Field.lean#L69) |
| 60 | [`mul_neg_of_neg_of_pos`](Signs.lean#L41) | [28](Negation.lean#L62 "neg_pos_of_neg"), [24](Negation.lean#L42 "neg_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`neg_mul`](../Field.lean#L55) |
| 61 | [`mul_self_pos`](Signs.lean#L51) | [58](Signs.lean#L27 "mul_pos_of_neg_of_neg"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51) |
| 62 | [`mul_self_nonneg`](Signs.lean#L56) | [61](Signs.lean#L51 "mul_self_pos"), [`zero_mul`](../Field.lean#L42) |
| 63 | [`zero_lt_one`](Signs.lean#L60) | [61](Signs.lean#L51 "mul_self_pos"), [`zero_ne_one`](../../Laws/Operation.lean#L90) |
| 64 | [`zero_le_one`](Signs.lean#L64) | [63](Signs.lean#L60 "zero_lt_one"), [`le_of_lt`](../../../OrderTheory/Preorder.lean#L32) |
| 65 | [`one_pos`](Signs.lean#L71) | [63](Signs.lean#L60 "zero_lt_one") |
| 66 | [`lt_add_one`](Signs.lean#L77) | [17](AdditionSigns.lean#L75 "lt_add_of_pos_right"), [63](Signs.lean#L60 "zero_lt_one") |
| 67 | [`mul_pos_iff`](Signs.lean#L85) | [58](Signs.lean#L27 "mul_pos_of_neg_of_neg"), [59](Signs.lean#L34 "mul_neg_of_pos_of_neg"), [60](Signs.lean#L41 "mul_neg_of_neg_of_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51), [`lt_asymm`](../../../OrderTheory/Preorder.lean#L56), [`lt_irrefl`](../../../OrderTheory/Preorder.lean#L26), [`zero_mul`](../Field.lean#L42), [`mul_zero`](../Field.lean#L31) |
| 68 | [`mul_neg_iff`](Signs.lean#L92) | [58](Signs.lean#L27 "mul_pos_of_neg_of_neg"), [59](Signs.lean#L34 "mul_neg_of_pos_of_neg"), [60](Signs.lean#L41 "mul_neg_of_neg_of_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51), [`lt_asymm`](../../../OrderTheory/Preorder.lean#L56), [`lt_irrefl`](../../../OrderTheory/Preorder.lean#L26), [`zero_mul`](../Field.lean#L42), [`mul_zero`](../Field.lean#L31) |

## [Inverse.lean](Inverse.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 69 | [`inv_pos_of_pos`](Inverse.lean#L17) | [44](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [63](Signs.lean#L60 "zero_lt_one"), [`inv_ne_zero`](../Field.lean#L91), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51) |
| 70 | [`inv_neg_of_neg`](Inverse.lean#L22) | [44](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [63](Signs.lean#L60 "zero_lt_one"), [`inv_ne_zero`](../Field.lean#L91), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51) |

## [Division.lean](Division.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 71 | [`div_pos`](Division.lean#L19) | [69](Inverse.lean#L17 "inv_pos_of_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27) |
| 72 | [`div_nonneg`](Division.lean#L24) | [43](Multiplication.lean#L19 "mul_nonneg"), [69](Inverse.lean#L17 "inv_pos_of_pos"), [`le_of_lt`](../../../OrderTheory/Preorder.lean#L32) |
| 73 | [`div_le_div_iff_of_pos_right`](Division.lean#L29) | [46](Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), [69](Inverse.lean#L17 "inv_pos_of_pos") |
| 74 | [`div_lt_div_iff_of_pos_right`](Division.lean#L34) | [44](Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [69](Inverse.lean#L17 "inv_pos_of_pos") |
| 75 | [`div_le_div_right_of_neg`](Division.lean#L39) | [50](Multiplication.lean#L54 "mul_le_mul_of_nonpos_right"), [70](Inverse.lean#L22 "inv_neg_of_neg") |
| 76 | [`div_lt_div_right_of_neg`](Division.lean#L44) | [48](Multiplication.lean#L44 "mul_lt_mul_of_neg_right"), [70](Inverse.lean#L22 "inv_neg_of_neg") |
| 77 | [`div_le_iff₀`](Division.lean#L49) | [73](Division.lean#L29 "div_le_div_iff_of_pos_right") |
| 78 | [`div_lt_iff₀`](Division.lean#L54) | [74](Division.lean#L34 "div_lt_div_iff_of_pos_right") |
| 79 | [`le_div_iff₀`](Division.lean#L59) | [73](Division.lean#L29 "div_le_div_iff_of_pos_right") |
| 80 | [`lt_div_iff₀`](Division.lean#L64) | [74](Division.lean#L34 "div_lt_div_iff_of_pos_right") |
| 81 | [`div_neg_of_neg_of_pos`](Division.lean#L73) | [69](Inverse.lean#L17 "inv_pos_of_pos"), [60](Signs.lean#L41 "mul_neg_of_neg_of_pos") |

## [Halves.lean](Halves.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 82 | [`two_pos`](Halves.lean#L26) | [4](Addition.lean#L98 "add_lt_add"), [63](Signs.lean#L60 "zero_lt_one"), [`two_eq_one_add_one`](../../Numerals.lean#L51) |
| 83 | [`one_lt_two`](Halves.lean#L33) | [66](Signs.lean#L77 "lt_add_one"), [`two_eq_one_add_one`](../../Numerals.lean#L51) |
| 84 | [`half_pos`](Halves.lean#L40) | [71](Division.lean#L19 "div_pos"), [82](Halves.lean#L26 "two_pos") |
| 85 | [`add_halves`](Halves.lean#L47) | [82](Halves.lean#L26 "two_pos"), for `2 ≠ 0`; the field axioms |
| 86 | [`half_lt_self`](Halves.lean#L54) | [84](Halves.lean#L40 "half_pos"), [85](Halves.lean#L47 "add_halves"), [17](AdditionSigns.lean#L75 "lt_add_of_pos_right") |
| 87 | [`midpoint_between`](Halves.lean#L62) | [1](Addition.lean#L83 "add_lt_add_left"), [78](Division.lean#L54 "div_lt_iff₀"), [80](Division.lean#L64 "lt_div_iff₀"), [82](Halves.lean#L26 "two_pos"), [`add_lt_add_right`](Addition.lean#L63) |
| 88 | [`le_of_forall_pos_le_add`](Halves.lean#L76) | [1](Addition.lean#L83 "add_lt_add_left"), [35](Subtraction.lean#L22 "sub_pos"), [84](Halves.lean#L40 "half_pos"), [85](Halves.lean#L47 "add_halves"), [`not_le`](../../../OrderTheory/TotalOrder.lean#L62) |

## Small facts the proofs will want that are not in the project

Each is a few rewrites, done inline or as a `have`.

- `x * 2 = x + x`
- `2 ≠ 0`
