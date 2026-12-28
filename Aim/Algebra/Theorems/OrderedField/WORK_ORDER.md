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

Since 15 December 2026 the lemmas of `Addition/` and `Subtraction/` no
longer ask for `[OrderedField F]`. The names, the statements and the Uses
column are unchanged.

| Folder | Binders | A proof there may cite |
|---|---|---|
| [`Arithmetic/Addition/`](../../Arithmetic/Addition/AdditionAggregator.lean) | `{X : Type u} [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X]` for ordered addition | The laws of `+` and `0`, and order theory |
| `Subtraction/` | `{X : Type u} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]` | the same, and `Subtraction/`, `-c`, `a - b` and their laws |

Neither may cite a lemma that still asks for an ordered field
(`Multiplication/`, `Division/`, `AbsoluteValue/`).

22 more were added to `Subtraction.lean` on 15 December 2026, numbers 89
to 110. They are listed in their own section near the end.

## [Order.lean](../../Arithmetic/Addition/Order.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 1 | [`add_lt_add_right`](../../Arithmetic/Addition/Order.lean#L88) | [`add_lt_add_left`](../../Arithmetic/Addition/Order.lean#L80), commutativity of `+` |
| 2 | [`lt_of_add_lt_add_right`](../../Arithmetic/Addition/Order.lean#L103) | [`add_le_add_left`](../../Arithmetic/Addition/Order.lean#L34), [`lt_of_not_ge`](../../../OrderTheory/TotalOrder.lean#L39), [`not_le_of_gt`](../../../OrderTheory/Preorder.lean#L43) |
| 3 | [`lt_of_add_lt_add_left`](../../Arithmetic/Addition/Order.lean#L117) | [2](../../Arithmetic/Addition/Order.lean#L103 "lt_of_add_lt_add_right"), commutativity of `+` |
| 4 | [`add_lt_add`](../../Arithmetic/Addition/Order.lean#L131) | [1](../../Arithmetic/Addition/Order.lean#L88 "add_lt_add_right"), [`add_lt_add_left`](../../Arithmetic/Addition/Order.lean#L80), [`lt_trans`](../../../OrderTheory/Preorder.lean#L63) |
| 5 | [`add_lt_add_of_le_of_lt`](../../Arithmetic/Addition/Order.lean#L146) | [1](../../Arithmetic/Addition/Order.lean#L88 "add_lt_add_right"), [`add_le_add_left`](../../Arithmetic/Addition/Order.lean#L34), [`lt_of_le_of_lt`](../../../OrderTheory/Preorder.lean#L95) |
| 6 | [`add_lt_add_of_lt_of_le`](../../Arithmetic/Addition/Order.lean#L156) | [`add_lt_add_left`](../../Arithmetic/Addition/Order.lean#L80), [`add_le_add_right`](../../Arithmetic/Addition/Order.lean#L42), [`lt_of_lt_of_le`](../../../OrderTheory/Preorder.lean#L80) |
| 7 | [`add_le_add_iff_left`](../../Arithmetic/Addition/Order.lean#L166) | [`add_le_add_right`](../../Arithmetic/Addition/Order.lean#L42), [`le_of_add_le_add_left`](../../Arithmetic/Addition/Order.lean#L62) |
| 8 | [`add_le_add_iff_right`](../../Arithmetic/Addition/Order.lean#L178) | [`add_le_add_left`](../../Arithmetic/Addition/Order.lean#L34), [`le_of_add_le_add_right`](../../Arithmetic/Addition/Order.lean#L51) |
| 9 | [`add_lt_add_iff_left`](../../Arithmetic/Addition/Order.lean#L190) | [1](../../Arithmetic/Addition/Order.lean#L88 "add_lt_add_right"), [3](../../Arithmetic/Addition/Order.lean#L117 "lt_of_add_lt_add_left") |
| 10 | [`add_lt_add_iff_right`](../../Arithmetic/Addition/Order.lean#L202) | [2](../../Arithmetic/Addition/Order.lean#L103 "lt_of_add_lt_add_right"), [`add_lt_add_left`](../../Arithmetic/Addition/Order.lean#L80) |

## [Signs.lean](../../Arithmetic/Addition/Signs.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 11 | [`add_nonneg`](../../Arithmetic/Addition/Signs.lean#L32) | [`add_le_add`](../../Arithmetic/Addition/Order.lean#L70), [`zero_add`](../../Arithmetic/Addition/Basic.lean#L55) |
| 12 | [`add_pos`](../../Arithmetic/Addition/Signs.lean#L42) | [4](../../Arithmetic/Addition/Order.lean#L131 "add_lt_add"), [`zero_add`](../../Arithmetic/Addition/Basic.lean#L55) |
| 13 | [`add_pos_of_pos_of_nonneg`](../../Arithmetic/Addition/Signs.lean#L63) | [6](../../Arithmetic/Addition/Order.lean#L156 "add_lt_add_of_lt_of_le"), [`zero_add`](../../Arithmetic/Addition/Basic.lean#L55) |
| 14 | [`add_pos_of_nonneg_of_pos`](../../Arithmetic/Addition/Signs.lean#L52) | [5](../../Arithmetic/Addition/Order.lean#L146 "add_lt_add_of_le_of_lt"), [`zero_add`](../../Arithmetic/Addition/Basic.lean#L55) |
| 15 | [`add_nonpos`](../../Arithmetic/Addition/Signs.lean#L73) | [`add_le_add`](../../Arithmetic/Addition/Order.lean#L70), [`zero_add`](../../Arithmetic/Addition/Basic.lean#L55) |
| 16 | [`add_neg`](../../Arithmetic/Addition/Signs.lean#L86) | [4](../../Arithmetic/Addition/Order.lean#L131 "add_lt_add"), [`zero_add`](../../Arithmetic/Addition/Basic.lean#L55) |
| 17 | [`lt_add_of_pos_right`](../../Arithmetic/Addition/Signs.lean#L98) | [1](../../Arithmetic/Addition/Order.lean#L88 "add_lt_add_right"), [`add_zero`](../../Arithmetic/Addition/Basic.lean#L48) |
| 18 | [`lt_add_of_pos_left`](../../Arithmetic/Addition/Signs.lean#L108) | [`add_lt_add_left`](../../Arithmetic/Addition/Order.lean#L80), [`zero_add`](../../Arithmetic/Addition/Basic.lean#L55) |

## [Negation.lean](Subtraction/Negation.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 19 | [`neg_le_neg`](Subtraction/Negation.lean#L17) | [`add_le_add_left`](../../Arithmetic/Addition/Order.lean#L34), [`add_le_add_right`](../../Arithmetic/Addition/Order.lean#L42), either one is enough |
| 20 | [`neg_le_neg_iff`](Subtraction/Negation.lean#L22) | [19](Subtraction/Negation.lean#L17 "neg_le_neg"), [`neg_neg`](../Operation.lean#L249) |
| 21 | [`neg_lt_neg`](Subtraction/Negation.lean#L27) | [1](../../Arithmetic/Addition/Order.lean#L88 "add_lt_add_right"), [`add_lt_add_left`](../../Arithmetic/Addition/Order.lean#L80), either one is enough |
| 22 | [`neg_lt_neg_iff`](Subtraction/Negation.lean#L32) | [21](Subtraction/Negation.lean#L27 "neg_lt_neg"), [`neg_neg`](../Operation.lean#L249) |
| 23 | [`neg_lt_zero`](Subtraction/Negation.lean#L37) | [22](Subtraction/Negation.lean#L32 "neg_lt_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 24 | [`neg_pos`](Subtraction/Negation.lean#L42) | [22](Subtraction/Negation.lean#L32 "neg_lt_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 25 | [`neg_nonpos`](Subtraction/Negation.lean#L47) | [20](Subtraction/Negation.lean#L22 "neg_le_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 26 | [`neg_nonneg`](Subtraction/Negation.lean#L52) | [20](Subtraction/Negation.lean#L22 "neg_le_neg_iff"), [`neg_zero`](../Operation.lean#L257) |
| 27 | [`neg_neg_of_pos`](Subtraction/Negation.lean#L57) | [23](Subtraction/Negation.lean#L37 "neg_lt_zero") |
| 28 | [`neg_pos_of_neg`](Subtraction/Negation.lean#L62) | [24](Subtraction/Negation.lean#L42 "neg_pos") |
| 29 | [`neg_nonpos_of_nonneg`](Subtraction/Negation.lean#L66) | [25](Subtraction/Negation.lean#L47 "neg_nonpos") |
| 30 | [`neg_nonneg_of_nonpos`](Subtraction/Negation.lean#L71) | [26](Subtraction/Negation.lean#L52 "neg_nonneg") |
| 31 | [`neg_lt`](Subtraction/Negation.lean#L80) | [22](Subtraction/Negation.lean#L32 "neg_lt_neg_iff"), [`neg_neg`](../Operation.lean#L249) |
| 32 | [`lt_neg`](Subtraction/Negation.lean#L87) | [22](Subtraction/Negation.lean#L32 "neg_lt_neg_iff"), [`neg_neg`](../Operation.lean#L249) |
| 33 | [`neg_lt_self`](Subtraction/Negation.lean#L94) | [27](Subtraction/Negation.lean#L57 "neg_neg_of_pos"), [`lt_trans`](../../../OrderTheory/Preorder.lean#L63) |

## [Subtraction.lean](Subtraction/Subtraction.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 34 | [`sub_nonneg`](Subtraction/Subtraction.lean#L18) | [`add_le_add_left`](../../Arithmetic/Addition/Order.lean#L34), [`le_of_add_le_add_right`](../../Arithmetic/Addition/Order.lean#L51) |
| 35 | [`sub_pos`](Subtraction/Subtraction.lean#L23) | [2](../../Arithmetic/Addition/Order.lean#L103 "lt_of_add_lt_add_right"), [`add_lt_add_left`](../../Arithmetic/Addition/Order.lean#L80) |
| 36 | [`sub_nonpos`](Subtraction/Subtraction.lean#L31) | [`add_le_add_left`](../../Arithmetic/Addition/Order.lean#L34), [`le_of_add_le_add_right`](../../Arithmetic/Addition/Order.lean#L51) |
| 37 | [`sub_neg`](Subtraction/Subtraction.lean#L39) | [2](../../Arithmetic/Addition/Order.lean#L103 "lt_of_add_lt_add_right"), [`add_lt_add_left`](../../Arithmetic/Addition/Order.lean#L80) |
| 38 | [`sub_lt_sub_right`](Subtraction/Subtraction.lean#L51) | [`add_lt_add_left`](../../Arithmetic/Addition/Order.lean#L80), subtraction is adding the negation |
| 39 | [`sub_lt_sub_left`](Subtraction/Subtraction.lean#L58) | [21](Subtraction/Negation.lean#L27 "neg_lt_neg"), [1](../../Arithmetic/Addition/Order.lean#L88 "add_lt_add_right") |
| 40 | [`sub_lt_sub`](Subtraction/Subtraction.lean#L66) | [38](Subtraction/Subtraction.lean#L51 "sub_lt_sub_right"), [39](Subtraction/Subtraction.lean#L58 "sub_lt_sub_left"), [`lt_trans`](../../../OrderTheory/Preorder.lean#L63) |
| 41 | [`lt_sub_iff_add_lt`](Subtraction/Subtraction.lean#L73) | [10](../../Arithmetic/Addition/Order.lean#L202 "add_lt_add_iff_right"), [`sub_add_cancel`](../Operation.lean#L360) |
| 42 | [`sub_lt_iff_lt_add`](Subtraction/Subtraction.lean#L80) | [10](../../Arithmetic/Addition/Order.lean#L202 "add_lt_add_iff_right"), [`sub_add_cancel`](../Operation.lean#L360) |

## [Multiplication.lean](Multiplication/Multiplication.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 43 | [`mul_nonneg`](Multiplication/Multiplication.lean#L19) | [`mul_pos`](../../Laws/Ordered.lean#L27), [`lt_or_eq_of_le`](../../../OrderTheory/PartialOrder.lean#L72), [`zero_mul`](../Field.lean#L42), [`mul_zero`](../Field.lean#L31) |
| 44 | [`mul_lt_mul_of_pos_right`](Multiplication/Multiplication.lean#L24) | [35](Subtraction/Subtraction.lean#L23 "sub_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`sub_mul`](../Field.lean#L83) |
| 45 | [`mul_lt_mul_of_pos_left`](Multiplication/Multiplication.lean#L29) | [44](Multiplication/Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), commutativity of `*` |
| 46 | [`mul_le_mul_of_nonneg_right`](Multiplication/Multiplication.lean#L34) | [34](Subtraction/Subtraction.lean#L18 "sub_nonneg"), [43](Multiplication/Multiplication.lean#L19 "mul_nonneg"), [`sub_mul`](../Field.lean#L83) |
| 47 | [`mul_le_mul_of_nonneg_left`](Multiplication/Multiplication.lean#L39) | [46](Multiplication/Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), commutativity of `*` |
| 48 | [`mul_lt_mul_of_neg_right`](Multiplication/Multiplication.lean#L44) | [22](Subtraction/Negation.lean#L32 "neg_lt_neg_iff"), [28](Subtraction/Negation.lean#L62 "neg_pos_of_neg"), [44](Multiplication/Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [`mul_neg`](../Field.lean#L69) |
| 49 | [`mul_lt_mul_of_neg_left`](Multiplication/Multiplication.lean#L49) | [48](Multiplication/Multiplication.lean#L44 "mul_lt_mul_of_neg_right"), commutativity of `*` |
| 50 | [`mul_le_mul_of_nonpos_right`](Multiplication/Multiplication.lean#L54) | [20](Subtraction/Negation.lean#L22 "neg_le_neg_iff"), [30](Subtraction/Negation.lean#L71 "neg_nonneg_of_nonpos"), [46](Multiplication/Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), [`mul_neg`](../Field.lean#L69) |
| 51 | [`mul_le_mul_of_nonpos_left`](Multiplication/Multiplication.lean#L59) | [50](Multiplication/Multiplication.lean#L54 "mul_le_mul_of_nonpos_right"), commutativity of `*` |
| 52 | [`mul_lt_mul`](Multiplication/Multiplication.lean#L72) | [44](Multiplication/Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [47](Multiplication/Multiplication.lean#L39 "mul_le_mul_of_nonneg_left"), [`lt_of_lt_of_le`](../../../OrderTheory/Preorder.lean#L80) |
| 53 | [`mul_lt_mul'`](Multiplication/Multiplication.lean#L79) | [46](Multiplication/Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), [45](Multiplication/Multiplication.lean#L29 "mul_lt_mul_of_pos_left"), [`lt_of_le_of_lt`](../../../OrderTheory/Preorder.lean#L95) |
| 54 | [`lt_of_mul_lt_mul_left`](Multiplication/Multiplication.lean#L86) | [47](Multiplication/Multiplication.lean#L39 "mul_le_mul_of_nonneg_left"), [`lt_of_not_ge`](../../../OrderTheory/TotalOrder.lean#L39), [`not_le_of_gt`](../../../OrderTheory/Preorder.lean#L43) |
| 55 | [`lt_of_mul_lt_mul_right`](Multiplication/Multiplication.lean#L93) | [46](Multiplication/Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), [`lt_of_not_ge`](../../../OrderTheory/TotalOrder.lean#L39), [`not_le_of_gt`](../../../OrderTheory/Preorder.lean#L43) |
| 56 | [`mul_lt_mul_iff_of_pos_left`](Multiplication/Multiplication.lean#L100) | [45](Multiplication/Multiplication.lean#L29 "mul_lt_mul_of_pos_left"), [54](Multiplication/Multiplication.lean#L86 "lt_of_mul_lt_mul_left"), [`le_of_lt`](../../../OrderTheory/Preorder.lean#L32) |
| 57 | [`mul_lt_mul_iff_of_pos_right`](Multiplication/Multiplication.lean#L107) | [44](Multiplication/Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [55](Multiplication/Multiplication.lean#L93 "lt_of_mul_lt_mul_right"), [`le_of_lt`](../../../OrderTheory/Preorder.lean#L32) |

## [Signs.lean](Multiplication/Signs.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 58 | [`mul_pos_of_neg_of_neg`](Multiplication/Signs.lean#L27) | [28](Subtraction/Negation.lean#L62 "neg_pos_of_neg"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`neg_mul`](../Field.lean#L55), [`mul_neg`](../Field.lean#L69), [`neg_neg`](../Operation.lean#L249) |
| 59 | [`mul_neg_of_pos_of_neg`](Multiplication/Signs.lean#L34) | [28](Subtraction/Negation.lean#L62 "neg_pos_of_neg"), [24](Subtraction/Negation.lean#L42 "neg_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`mul_neg`](../Field.lean#L69) |
| 60 | [`mul_neg_of_neg_of_pos`](Multiplication/Signs.lean#L41) | [28](Subtraction/Negation.lean#L62 "neg_pos_of_neg"), [24](Subtraction/Negation.lean#L42 "neg_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`neg_mul`](../Field.lean#L55) |
| 61 | [`mul_self_pos`](Multiplication/Signs.lean#L51) | [58](Multiplication/Signs.lean#L27 "mul_pos_of_neg_of_neg"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51) |
| 62 | [`mul_self_nonneg`](Multiplication/Signs.lean#L56) | [61](Multiplication/Signs.lean#L51 "mul_self_pos"), [`zero_mul`](../Field.lean#L42) |
| 63 | [`zero_lt_one`](Multiplication/Signs.lean#L60) | [61](Multiplication/Signs.lean#L51 "mul_self_pos"), [`zero_ne_one`](../../Laws/Operation.lean#L90) |
| 64 | [`zero_le_one`](Multiplication/Signs.lean#L64) | [63](Multiplication/Signs.lean#L60 "zero_lt_one"), [`le_of_lt`](../../../OrderTheory/Preorder.lean#L32) |
| 65 | [`one_pos`](Multiplication/Signs.lean#L71) | [63](Multiplication/Signs.lean#L60 "zero_lt_one") |
| 66 | [`lt_add_one`](Multiplication/Signs.lean#L77) | [17](../../Arithmetic/Addition/Signs.lean#L98 "lt_add_of_pos_right"), [63](Multiplication/Signs.lean#L60 "zero_lt_one") |
| 67 | [`mul_pos_iff`](Multiplication/Signs.lean#L85) | [58](Multiplication/Signs.lean#L27 "mul_pos_of_neg_of_neg"), [59](Multiplication/Signs.lean#L34 "mul_neg_of_pos_of_neg"), [60](Multiplication/Signs.lean#L41 "mul_neg_of_neg_of_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51), [`lt_asymm`](../../../OrderTheory/Preorder.lean#L56), [`lt_irrefl`](../../../OrderTheory/Preorder.lean#L26), [`zero_mul`](../Field.lean#L42), [`mul_zero`](../Field.lean#L31) |
| 68 | [`mul_neg_iff`](Multiplication/Signs.lean#L92) | [58](Multiplication/Signs.lean#L27 "mul_pos_of_neg_of_neg"), [59](Multiplication/Signs.lean#L34 "mul_neg_of_pos_of_neg"), [60](Multiplication/Signs.lean#L41 "mul_neg_of_neg_of_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51), [`lt_asymm`](../../../OrderTheory/Preorder.lean#L56), [`lt_irrefl`](../../../OrderTheory/Preorder.lean#L26), [`zero_mul`](../Field.lean#L42), [`mul_zero`](../Field.lean#L31) |

## [Inverse.lean](Division/Inverse.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 69 | [`inv_pos_of_pos`](Division/Inverse.lean#L17) | [44](Multiplication/Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [63](Multiplication/Signs.lean#L60 "zero_lt_one"), [`inv_ne_zero`](../Field.lean#L91), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51) |
| 70 | [`inv_neg_of_neg`](Division/Inverse.lean#L22) | [44](Multiplication/Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [63](Multiplication/Signs.lean#L60 "zero_lt_one"), [`inv_ne_zero`](../Field.lean#L91), [`lt_trichotomy`](../../../OrderTheory/TotalOrder.lean#L51) |

## [Division.lean](Division/Division.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 71 | [`div_pos`](Division/Division.lean#L19) | [69](Division/Inverse.lean#L17 "inv_pos_of_pos"), [`mul_pos`](../../Laws/Ordered.lean#L27) |
| 72 | [`div_nonneg`](Division/Division.lean#L24) | [43](Multiplication/Multiplication.lean#L19 "mul_nonneg"), [69](Division/Inverse.lean#L17 "inv_pos_of_pos"), [`le_of_lt`](../../../OrderTheory/Preorder.lean#L32) |
| 73 | [`div_le_div_iff_of_pos_right`](Division/Division.lean#L29) | [46](Multiplication/Multiplication.lean#L34 "mul_le_mul_of_nonneg_right"), [69](Division/Inverse.lean#L17 "inv_pos_of_pos") |
| 74 | [`div_lt_div_iff_of_pos_right`](Division/Division.lean#L34) | [44](Multiplication/Multiplication.lean#L24 "mul_lt_mul_of_pos_right"), [69](Division/Inverse.lean#L17 "inv_pos_of_pos") |
| 75 | [`div_le_div_right_of_neg`](Division/Division.lean#L39) | [50](Multiplication/Multiplication.lean#L54 "mul_le_mul_of_nonpos_right"), [70](Division/Inverse.lean#L22 "inv_neg_of_neg") |
| 76 | [`div_lt_div_right_of_neg`](Division/Division.lean#L44) | [48](Multiplication/Multiplication.lean#L44 "mul_lt_mul_of_neg_right"), [70](Division/Inverse.lean#L22 "inv_neg_of_neg") |
| 77 | [`div_le_iff₀`](Division/Division.lean#L49) | [73](Division/Division.lean#L29 "div_le_div_iff_of_pos_right") |
| 78 | [`div_lt_iff₀`](Division/Division.lean#L54) | [74](Division/Division.lean#L34 "div_lt_div_iff_of_pos_right") |
| 79 | [`le_div_iff₀`](Division/Division.lean#L59) | [73](Division/Division.lean#L29 "div_le_div_iff_of_pos_right") |
| 80 | [`lt_div_iff₀`](Division/Division.lean#L64) | [74](Division/Division.lean#L34 "div_lt_div_iff_of_pos_right") |
| 81 | [`div_neg_of_neg_of_pos`](Division/Division.lean#L73) | [69](Division/Inverse.lean#L17 "inv_pos_of_pos"), [60](Multiplication/Signs.lean#L41 "mul_neg_of_neg_of_pos") |

## [Halves.lean](Division/Halves.lean)

| # | Lemma | Uses |
| --- | --- | --- |
| 82 | [`two_pos`](Division/Halves.lean#L26) | [4](../../Arithmetic/Addition/Order.lean#L131 "add_lt_add"), [63](Multiplication/Signs.lean#L60 "zero_lt_one"), [`two_eq_one_add_one`](../../Numerals.lean#L51) |
| 83 | [`one_lt_two`](Division/Halves.lean#L33) | [66](Multiplication/Signs.lean#L77 "lt_add_one"), [`two_eq_one_add_one`](../../Numerals.lean#L51) |
| 84 | [`half_pos`](Division/Halves.lean#L40) | [71](Division/Division.lean#L19 "div_pos"), [82](Division/Halves.lean#L26 "two_pos") |
| 85 | [`add_halves`](Division/Halves.lean#L47) | [82](Division/Halves.lean#L26 "two_pos"), for `2 ≠ 0`; the field axioms |
| 86 | [`half_lt_self`](Division/Halves.lean#L54) | [84](Division/Halves.lean#L40 "half_pos"), [85](Division/Halves.lean#L47 "add_halves"), [17](../../Arithmetic/Addition/Signs.lean#L98 "lt_add_of_pos_right") |
| 87 | [`midpoint_between`](Division/Halves.lean#L62) | [1](../../Arithmetic/Addition/Order.lean#L88 "add_lt_add_right"), [78](Division/Division.lean#L54 "div_lt_iff₀"), [80](Division/Division.lean#L64 "lt_div_iff₀"), [82](Division/Halves.lean#L26 "two_pos"), [`add_lt_add_left`](../../Arithmetic/Addition/Order.lean#L80) |
| 88 | [`le_of_forall_pos_le_add`](Division/Halves.lean#L76) | [1](../../Arithmetic/Addition/Order.lean#L88 "add_lt_add_right"), [35](Subtraction/Subtraction.lean#L23 "sub_pos"), [84](Division/Halves.lean#L40 "half_pos"), [85](Division/Halves.lean#L47 "add_halves"), [`not_le`](../../../OrderTheory/TotalOrder.lean#L62) |

## [Subtraction.lean](Subtraction/Subtraction.lean), added 15 December 2026

The `≤` forms and the rest of Mathlib's order lemmas for subtraction.
They are numbered after the others so that no earlier number moves.
Work them after number 42.

| # | Lemma | Uses |
| --- | --- | --- |
| 89 | [`sub_le_sub_right`](Subtraction/Subtraction.lean#L91) | [`add_le_add_left`](../../Arithmetic/Addition/Order.lean), subtraction is adding the negation |
| 90 | [`sub_le_sub_left`](Subtraction/Subtraction.lean#L98) | [19](Subtraction/Negation.lean "neg_le_neg"), [`add_le_add_right`](../../Arithmetic/Addition/Order.lean) |
| 91 | [`sub_le_sub`](Subtraction/Subtraction.lean#L106) | [89](Subtraction/Subtraction.lean "sub_le_sub_right"), [90](Subtraction/Subtraction.lean "sub_le_sub_left"), `le_trans` |
| 92 | [`le_sub_iff_add_le`](Subtraction/Subtraction.lean#L113) | [`add_le_add_iff_right`](../../Arithmetic/Addition/Order.lean), [`sub_add_cancel`](../Operation.lean) |
| 93 | [`sub_le_iff_le_add`](Subtraction/Subtraction.lean#L120) | [`add_le_add_iff_right`](../../Arithmetic/Addition/Order.lean), [`sub_add_cancel`](../Operation.lean) |
| 94 | [`le_sub_iff_add_le'`](Subtraction/Subtraction.lean#L134) | [92](Subtraction/Subtraction.lean "le_sub_iff_add_le"), commutativity of `+` |
| 95 | [`sub_le_iff_le_add'`](Subtraction/Subtraction.lean#L142) | [93](Subtraction/Subtraction.lean "sub_le_iff_le_add"), commutativity of `+` |
| 96 | [`lt_sub_iff_add_lt'`](Subtraction/Subtraction.lean#L150) | [41](Subtraction/Subtraction.lean "lt_sub_iff_add_lt"), commutativity of `+` |
| 97 | [`sub_lt_iff_lt_add'`](Subtraction/Subtraction.lean#L158) | [42](Subtraction/Subtraction.lean "sub_lt_iff_lt_add"), commutativity of `+` |
| 98 | [`sub_le_sub_iff_right`](Subtraction/Subtraction.lean#L168) | [`add_le_add_iff_right`](../../Arithmetic/Addition/Order.lean), subtraction is adding the negation |
| 99 | [`sub_le_sub_iff_left`](Subtraction/Subtraction.lean#L176) | [20](Subtraction/Negation.lean "neg_le_neg_iff"), [`add_le_add_iff_left`](../../Arithmetic/Addition/Order.lean) |
| 100 | [`sub_lt_sub_iff_right`](Subtraction/Subtraction.lean#L184) | [10](../../Arithmetic/Addition/Order.lean "add_lt_add_iff_right"), subtraction is adding the negation |
| 101 | [`sub_lt_sub_iff_left`](Subtraction/Subtraction.lean#L192) | [22](Subtraction/Negation.lean "neg_lt_neg_iff"), [9](../../Arithmetic/Addition/Order.lean "add_lt_add_iff_left") |
| 102 | [`sub_le_sub_iff`](Subtraction/Subtraction.lean#L200) | [93](Subtraction/Subtraction.lean "sub_le_iff_le_add"), [92](Subtraction/Subtraction.lean "le_sub_iff_add_le"), [`sub_add_eq_add_sub`](../Operation.lean) |
| 103 | [`sub_le_self`](Subtraction/Subtraction.lean#L209) | [93](Subtraction/Subtraction.lean "sub_le_iff_le_add"), [`add_le_add_right`](../../Arithmetic/Addition/Order.lean), `add_zero` |
| 104 | [`sub_lt_self`](Subtraction/Subtraction.lean#L216) | [42](Subtraction/Subtraction.lean "sub_lt_iff_lt_add"), [17](../../Arithmetic/Addition/Signs.lean "lt_add_of_pos_right") |
| 105 | [`sub_le_self_iff`](Subtraction/Subtraction.lean#L224) | [93](Subtraction/Subtraction.lean "sub_le_iff_le_add"), [`add_le_add_iff_left`](../../Arithmetic/Addition/Order.lean), `add_zero` |
| 106 | [`sub_lt_self_iff`](Subtraction/Subtraction.lean#L232) | [42](Subtraction/Subtraction.lean "sub_lt_iff_lt_add"), [9](../../Arithmetic/Addition/Order.lean "add_lt_add_iff_left"), `add_zero` |
| 107 | [`sub_le_comm`](Subtraction/Subtraction.lean#L241) | [93](Subtraction/Subtraction.lean "sub_le_iff_le_add"), [95](Subtraction/Subtraction.lean "sub_le_iff_le_add'") |
| 108 | [`le_sub_comm`](Subtraction/Subtraction.lean#L248) | [92](Subtraction/Subtraction.lean "le_sub_iff_add_le"), [94](Subtraction/Subtraction.lean "le_sub_iff_add_le'") |
| 109 | [`sub_lt_comm`](Subtraction/Subtraction.lean#L255) | [42](Subtraction/Subtraction.lean "sub_lt_iff_lt_add"), [97](Subtraction/Subtraction.lean "sub_lt_iff_lt_add'") |
| 110 | [`lt_sub_comm`](Subtraction/Subtraction.lean#L262) | [41](Subtraction/Subtraction.lean "lt_sub_iff_add_lt"), [96](Subtraction/Subtraction.lean "lt_sub_iff_add_lt'") |

The 17 identities added the same day are in
[`Operation.lean`](../Operation.lean), under "Subtraction: the remaining
identities". They use no order and are not numbered here.

## Added 15 December 2026: the rest of Mathlib's arithmetic

222 statements that Mathlib has and the project lacked, each with Mathlib's
statement, each open. They are not numbered and have no "Uses" column:
within a file they stand in an order in which each can be proved from
what is above it or in an earlier file.

| File | Added | Names |
| --- | --- | --- |
| [Signs.lean](../../Arithmetic/Addition/Signs.lean) | 28 | `add_neg_of_neg_of_nonpos`, `add_neg_of_nonpos_of_neg`, `le_add_of_nonneg_right`, `le_add_of_nonneg_left`, `add_le_of_nonpos_right`, `add_le_of_nonpos_left`, `add_lt_of_neg_right`, `add_lt_of_neg_left`, `le_add_iff_nonneg_right`, `le_add_iff_nonneg_left`, `lt_add_iff_pos_right`, `lt_add_iff_pos_left`, `add_le_iff_nonpos_right`, `add_le_iff_nonpos_left`, `add_lt_iff_neg_right`, `add_lt_iff_neg_left`, `le_add_of_le_of_nonneg`, `le_add_of_nonneg_of_le`, `lt_add_of_lt_of_pos`, `lt_add_of_pos_of_lt`, `lt_add_of_lt_of_nonneg`, `lt_add_of_le_of_pos`, `add_le_of_le_of_nonpos`, `add_lt_of_lt_of_nonpos`, `add_lt_of_le_of_neg`, `add_lt_of_lt_of_neg`, `add_eq_zero_iff_of_nonneg`, `add_le_add_three` |
| [Negation.lean](Subtraction/Negation.lean) | 18 | `neg_le`, `le_neg`, `neg_le_of_neg_le`, `le_neg_of_le_neg`, `neg_lt_of_neg_lt`, `lt_neg_of_lt_neg`, `neg_le_self_iff`, `neg_lt_self_iff`, `le_neg_self_iff`, `lt_neg_self_iff`, `neg_le_iff_add_nonneg`, `neg_lt_iff_pos_add`, `lt_neg_iff_add_neg`, `neg_le_sub_iff_le_add`, `neg_add_le_iff_le_add`, `le_neg_add_iff_add_le`, `neg_add_lt_iff_lt_add`, `lt_neg_add_iff_add_lt` |
| [Multiplication.lean](Multiplication/Multiplication.lean) | 6 | `mul_le_mul`, `mul_le_mul_iff_of_pos_left`, `mul_le_mul_left_of_neg`, `mul_lt_mul_left_of_neg`, `le_of_mul_le_mul_left`, `le_of_mul_le_mul_right` |
| [Signs.lean](Multiplication/Signs.lean) | 25 | `mul_nonpos_of_nonneg_of_nonpos`, `mul_nonpos_of_nonpos_of_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_nonneg_iff`, `mul_nonpos_iff`, `pos_and_pos_or_neg_and_neg_of_mul_pos`, `pos_iff_pos_of_mul_pos`, `mul_self_le_mul_self`, `mul_self_lt_mul_self`, `mul_self_le_mul_self_iff`, `mul_self_lt_mul_self_iff`, `le_mul_of_one_le_right`, `le_mul_of_one_le_left`, `mul_le_of_le_one_right`, `mul_le_of_le_one_left`, `lt_mul_of_one_lt_right`, `lt_mul_of_one_lt_left`, `mul_lt_of_lt_one_right`, `mul_lt_of_lt_one_left`, `one_le_mul_of_one_le_of_one_le`, `mul_le_one₀`, `one_lt_mul_of_le_of_lt`, `one_lt_mul_of_lt_of_le`, `mul_lt_one_of_nonneg_of_lt_one_left`, `mul_lt_one_of_nonneg_of_lt_one_right` |
| [Inverse.lean](Division/Inverse.lean) | 24 | `inv_le_inv₀`, `inv_lt_inv₀`, `inv_anti₀`, `inv_strictAnti₀`, `inv_le_inv_of_neg`, `inv_lt_inv_of_neg`, `inv_le_one₀`, `inv_lt_one₀`, `one_le_inv₀`, `one_lt_inv₀`, `inv_le_one_of_one_le₀`, `inv_lt_one_of_one_lt₀`, `inv_le_comm₀`, `le_inv_comm₀`, `inv_lt_comm₀`, `lt_inv_comm₀`, `inv_mul_le_iff₀`, `le_inv_mul_iff₀`, `mul_inv_le_iff₀`, `le_mul_inv_iff₀`, `inv_mul_lt_iff₀`, `lt_inv_mul_iff₀`, `mul_inv_lt_iff₀`, `lt_mul_inv_iff₀` |
| [Division.lean](Division/Division.lean) | 25 | `div_neg_of_pos_of_neg`, `div_pos_of_neg_of_neg`, `one_div_le_one_div_of_le`, `one_div_lt_one_div_of_lt`, `div_le_div_of_nonneg_left`, `div_lt_div_of_pos_left`, `div_lt_div_of_pos_right`, `div_le_div_iff_of_pos_left`, `div_lt_div_iff_of_pos_left`, `le_div_iff₀'`, `div_le_iff₀'`, `lt_div_iff₀'`, `div_lt_iff₀'`, `le_div_iff_of_neg`, `div_le_iff_of_neg`, `lt_div_iff_of_neg`, `div_lt_iff_of_neg`, `div_le_one`, `div_lt_one`, `one_le_div`, `one_lt_div`, `div_le_self`, `div_lt_self`, `le_div_self`, `mul_le_of_le_div₀` |
| [Halves.lean](Division/Halves.lean) | 8 | `two_mul`, `mul_two`, `half_le_self`, `sub_half`, `left_lt_add_div_two`, `add_div_two_lt_right`, `exists_between`, `le_of_forall_pos_lt_add` |
| [AbsoluteValue.lean](AbsoluteValue/AbsoluteValue.lean) | 27 | `abs_of_pos`, `abs_one`, `abs_ne_zero`, `abs_nonpos_iff`, `abs_eq_self`, `abs_eq_neg_self`, `abs_by_cases`, `neg_abs_le`, `le_abs`, `abs_le_abs`, `abs_le_abs_of_nonneg`, `abs_le_max_abs_abs`, `abs_eq`, `abs_eq_abs`, `eq_of_abs_sub_nonpos`, `eq_of_abs_sub_le_all`, `abs_sub`, `abs_sub_le`, `abs_sub_abs_le_abs_sub`, `abs_add_three`, `abs_sub_le_iff`, `abs_sub_lt_of_nonneg_of_lt`, `abs_mul_abs_self`, `abs_mul_self`, `abs_le_iff_mul_self_le`, `abs_lt_iff_mul_self_lt`, `abs_le_one_iff_mul_self_le_one` |
| [Field.lean](../Field.lean) | 46 | `neg_one_mul`, `mul_neg_one`, `neg_eq_neg_one_mul`, `neg_mul_eq_neg_mul`, `neg_mul_eq_mul_neg`, `neg_mul_comm`, `mul_right_comm`, `mul_mul_mul_comm`, `mul_eq_zero`, `zero_eq_mul`, `mul_ne_zero`, `mul_ne_zero_iff`, `mul_self_eq_zero`, `mul_eq_zero_of_left`, `mul_eq_zero_of_right`, `mul_self_eq_mul_self_iff`, `mul_self_eq_one_iff`, `inv_one`, `inv_eq_one_div`, `eq_inv_of_mul_eq_one_left`, `eq_inv_of_mul_eq_one_right`, `inv_eq_of_mul_eq_one_left`, `inv_eq_of_mul_eq_one_right`, `div_self`, `div_one`, `one_div`, `zero_div`, `mul_one_div`, `div_ne_zero`, `neg_div`, `add_div`, `sub_div`, `div_sub_div_same`, `mul_div_assoc`, `div_mul_eq_mul_div`, `mul_div_right_comm`, `div_eq_iff`, `eq_div_iff`, `eq_div_of_mul_eq`, `div_eq_of_eq_mul`, `div_eq_one_iff_eq`, `div_eq_div_iff`, `div_add_div`, `div_sub_div`, `same_add_div`, `same_sub_div` |
| [Basic.lean](../../Arithmetic/Addition/Basic.lean), for `[AddCommAssocMagma R]` | 3 | `add_left_comm`, `add_right_comm`, `add_add_add_comm` |
| [Cancellation.lean](../../Arithmetic/Addition/Cancellation.lean) | 2 | `add_left_inj`, `add_right_inj` |
| [Operation.lean](../Operation.lean) | 10 | `neg_add_cancel_left`, `add_neg_cancel_left`, `neg_add_cancel_right`, `add_neg_cancel_right`, `add_eq_zero_iff_eq_neg`, `add_eq_zero_iff_neg_eq`, `eq_neg_iff_add_eq_zero`, `neg_eq_zero`, `neg_ne_zero`, `neg_inj` |

42 statements of Mathlib need a value for `0⁻¹`. A field here asks
`a * a⁻¹ = 1` of the nonzero elements only, so they cannot be proved as
Mathlib writes them. Decided 15 December 2026: the field stays as it is,
and the ones analysis will use are stated with the inverted elements
nonzero. 14 are in, all open:

| File | Added | Names |
| --- | --- | --- |
| [Field.lean](../Field.lean) | 10 | `inv_inv`, `mul_inv`, `inv_neg`, `inv_div`, `div_neg`, `div_div`, `div_div_eq_mul_div`, `div_mul_div_comm`, `mul_div_mul_left`, `mul_div_mul_right` |
| [Division.lean](Division/Division.lean) | 2 | `div_le_div_of_pos_right`, `one_div_pos_of_pos` |
| [AbsoluteValue.lean](AbsoluteValue/AbsoluteValue.lean) | 2 | `abs_inv`, `abs_div` |

Prove `mul_inv` and `inv_inv` first: the other eight in `Field.lean` and
the two with `abs` use them. The remaining 28 of the 42 are not stated;
the list is in the notes, Q347 and Q350.

## Small facts the proofs will want that are not in the project

Each is a few rewrites, done inline or as a `have`.

- `x * 2 = x + x`
- `2 ≠ 0`
