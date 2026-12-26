# The open proofs, one by one, in the order to do them

Made 17 December 2026 from the compiled project (`lake build` passed, 282 jobs). It has 569 declarations with a `sorry` of their own, in 55 files: 560 theorems, 8 definitions and 1 instance.

Go down the list. When a proof is written, every lemma it can cite stands above it in this list and is already proved. The reasons for the order, and what in it is exact and what is a reading by Claude, are in [proof-order.md](proof-order.md).

Each line gives the name without the leading `Aim.` and the line of the declaration in its file. A file is in top-to-bottom order unless a note under its heading says otherwise. This is a snapshot: the line numbers and the counts go out of date as the files change.

| # | Track | Files | Open | Numbers |
|---|---|---:|---:|---|
| 1 | [Peano systems and the single proofs](#1-peano-systems-and-the-single-proofs) | 7 | 19 | 1 to 19 |
| 2 | [Sets](#2-sets) | 11 | 126 | 20 to 145 |
| 3 | [Order theory](#3-order-theory) | 7 | 91 | 146 to 236 |
| 4 | [Algebra](#4-algebra) | 9 | 221 | 237 to 457 |
| 5 | [Natural numbers](#5-natural-numbers) | 9 | 60 | 458 to 517 |
| 6 | [Metalanguage](#6-metalanguage) | 2 | 24 | 518 to 541 |
| 7 | [Metric and topology](#7-metric-and-topology) | 9 | 27 | 542 to 568 |
| 8 | [Borrowed](#8-borrowed) | 1 | 1 | 569 to 569 |

## 1. Peano systems and the single proofs

The first seven files. `Successor` and `Recursion` need nothing; `IsPeanoSystem` comes after `Graph` and `GeneratedFrom`.

### [Theorems/Successor](../Aim/PeanoSystem/Theorems/Successor.lean) (6)

`succ_ne_self` has its base case written; the step is open.

1. `PeanoSystem.succ_ne_self`, line 60
2. `PeanoSystem.eq_base_or_exists_succ`, line 72
3. `PeanoSystem.exists_succ_eq_of_ne_base`, line 78
4. `PeanoSystem.existsUnique_succ_eq_of_ne_base`, line 84
5. `PeanoSystem.ne_base_iff_existsUnique_succ_eq`, line 91
6. `PeanoSystem.eq_base_iff_forall_succ_ne`, line 97

### [Theorems/Recursion](../Aim/PeanoSystem/Theorems/Recursion.lean) (1)

7. `recursion`, line 36

### [LeanPair/LeanPair](../Aim/SetTheory/Constructions/LeanPair/LeanPair.lean) (1)

8. `orderedPair_eq_iff`, line 22

### [Theorems/Graph](../Aim/Relations/Functions/Theorems/Graph.lean) (1)

9. `Relation.total_and_singleValued_iff`, line 100

### [Satisfies/Identity](../Aim/IdentityAndEquality/Constructions/LeanEquality/Satisfies/Identity.lean) (1)

10. `instIdentityEq`, line 15

### [Induction/GeneratedFrom](../Aim/Induction/GeneratedFrom.lean) (5)

11. `mem_stepFrom_iff`, line 56
12. `stepFrom_isMonotoneOperator`, line 62
13. `start_mem_generatedFrom`, line 67
14. `step_mem_generatedFrom`, line 72
15. `generatedFrom_induction`, line 78

### [Theorems/IsPeanoSystem](../Aim/PeanoSystem/Theorems/IsPeanoSystem.lean) (4)

`IsPeanoSystem.induction` has lines written and is open.

16. `IsPeanoSystem.start_mem`, line 37
17. `IsPeanoSystem.step_mem`, line 44
18. `IsPeanoSystem.induction`, line 50
19. `PeanoSystem.isPeanoSystem`, line 63

## 2. Sets

### [Theorems/Pair](../Aim/SetTheory/Theorems/Pair.lean) (3)

20. `Set.mem_pair_iff`, line 23
21. `Set.pair_comm`, line 29
22. `Set.pair_eq_pair_iff`, line 34

### [KuratowskiPair/KuratowskiPair](../Aim/SetTheory/Constructions/KuratowskiPair/KuratowskiPair.lean) (2)

23. `Set.mem_kuratowskiPair_iff`, line 46
24. `Set.kuratowskiPair_eq_iff`, line 52

### [Theorems/Predicates](../Aim/SetTheory/Theorems/Predicates.lean) (2)

25. `Set.PartiallyOverlaps.symm`, line 31
26. `Set.disjoint_iff_not_overlaps`, line 42

### [Theorems/Complement](../Aim/SetTheory/Theorems/Complement.lean) (4)

27. `Set.subset_iff_compl_subset_compl`, line 125
28. `Set.compl_eq_compl_iff`, line 130
29. `Set.inter_compl_self`, line 135
30. `Set.union_compl_self`, line 140

### [Theorems/Indexed](../Aim/SetTheory/Theorems/Indexed.lean) (28)

31. `Set.subset_iUnion`, line 17
32. `Set.iUnion_subset_iff`, line 22
33. `Set.iInter_subset`, line 27
34. `Set.subset_iInter_iff`, line 32
35. `Set.iUnion_mono`, line 37
36. `Set.iInter_mono`, line 42
37. `Set.iUnion_eq_empty_of_isEmpty`, line 47
38. `Set.iInter_eq_univ_of_isEmpty`, line 52
39. `Set.inter_iUnion`, line 57
40. `Set.union_iInter`, line 62
41. `Set.compl_iUnion`, line 67
42. `Set.compl_iInter`, line 72
43. `Set.subset_sUnion`, line 77
44. `Set.sUnion_subset_iff`, line 82
45. `Set.sInter_subset`, line 87
46. `Set.subset_sInter_iff`, line 92
47. `Set.sUnion_mono`, line 97
48. `Set.sInter_anti`, line 102
49. `Set.sUnion_empty`, line 107
50. `Set.sInter_empty`, line 112
51. `Set.sInter_pair`, line 117
52. `Set.sUnion_range`, line 123
53. `Set.sInter_range`, line 128
54. `Set.sUnion_union`, line 135
55. `Set.sInter_union`, line 140
56. `Set.iUnion_comm`, line 148
57. `Set.iInter_comm`, line 153
58. `Set.iUnion_iInter_subset`, line 158

### [Theorems/SymmetricDifference](../Aim/SetTheory/Theorems/SymmetricDifference.lean) (17)

59. `Set.symmDiff_eq_sdiff_union_sdiff`, line 25
60. `Set.symmDiff_eq_union_sdiff_inter`, line 30
61. `Set.symmDiff_subset_union`, line 35
62. `Set.symmDiff_comm`, line 40
63. `Set.symmDiff_empty`, line 45
64. `Set.empty_symmDiff`, line 50
65. `Set.symmDiff_self`, line 55
66. `Set.symmDiff_univ`, line 60
67. `Set.univ_symmDiff`, line 65
68. `Set.symmDiff_compl_self`, line 70
69. `Set.compl_symmDiff_compl`, line 75
70. `Set.inter_symmDiff_distrib_left`, line 80
71. `Set.inter_symmDiff_distrib_right`, line 85
72. `Set.symmDiff_assoc`, line 90
73. `Set.symmDiff_eq_empty_iff`, line 95
74. `Set.symmDiff_symmDiff_cancel_left`, line 100
75. `Set.symmDiff_subset_symmDiff_union_symmDiff`, line 105

### [Theorems/Finite](../Aim/SetTheory/Theorems/Finite.lean) (18)

`Set.Finite.sUnion` wants `Set.sUnion_empty` of `Indexed`, which this file does not import.

76. `Set.insert_empty_eq`, line 50
77. `Set.finite_empty`, line 57
78. `Set.finite_singleton`, line 63
79. `Set.Finite.induction_on`, line 70
80. `Set.Finite.union`, line 85
81. `Set.Finite.subset`, line 92
82. `Set.Finite.inter_of_left`, line 100
83. `Set.Finite.inter_of_right`, line 105
84. `Set.Finite.sdiff`, line 110
85. `Set.finite_insert_iff`, line 115
86. `Set.finite_union_iff`, line 120
87. `Set.Finite.sUnion`, line 127
88. `Set.not_infinite_iff`, line 136
89. `Set.finite_or_infinite`, line 141
90. `Set.Infinite.mono`, line 146
91. `Set.Infinite.nonempty`, line 151
92. `Set.Infinite.sdiff`, line 156
93. `Set.infinite_union_iff`, line 161

### [Theorems/IndexSets](../Aim/SetTheory/Theorems/IndexSets.lean) (28)

94. `Set.subset_biUnion`, line 34
95. `Set.biUnion_subset_iff`, line 39
96. `Set.biInter_subset`, line 44
97. `Set.subset_biInter_iff`, line 49
98. `Set.biUnion_subset_biUnion_of_subset`, line 57
99. `Set.biInter_subset_biInter_of_subset`, line 62
100. `Set.biUnion_empty`, line 67
101. `Set.biInter_empty`, line 72
102. `Set.biUnion_univ`, line 77
103. `Set.biInter_univ`, line 82
104. `Set.biUnion_singleton`, line 87
105. `Set.biInter_singleton`, line 92
106. `Set.biUnion_union`, line 97
107. `Set.biInter_union`, line 102
108. `Set.inter_biUnion`, line 110
109. `Set.union_biInter`, line 115
110. `Set.compl_biUnion`, line 120
111. `Set.compl_biInter`, line 126
112. `Set.sdiff_biUnion`, line 132
113. `Set.sdiff_biInter`, line 139
114. `Set.sUnion_eq_biUnion`, line 147
115. `Set.sInter_eq_biInter`, line 152
116. `Set.inter_sUnion`, line 157
117. `Set.union_sInter`, line 162
118. `Set.compl_sUnion`, line 167
119. `Set.compl_sInter`, line 173
120. `Set.sdiff_sUnion`, line 179
121. `Set.sdiff_sInter`, line 185

### [Theorems/Powerset](../Aim/SetTheory/Theorems/Powerset.lean) (10)

122. `Set.union_powerset_subset`, line 118
123. `Set.powerset_sdiff_ne`, line 124
124. `Set.powerset_singleton`, line 175
125. `Set.sUnion_powerset`, line 180
126. `Set.sInter_powerset`, line 185
127. `Set.subset_powerset_sUnion`, line 190
128. `Set.subset_powerset_iff_sUnion_subset`, line 195
129. `Set.powerset_mem_powerset_powerset_sUnion`, line 200
130. `Set.powerset_iInter`, line 206
131. `Set.iUnion_powerset_subset`, line 211

### [Theorems/Cover](../Aim/SetTheory/Theorems/Cover.lean) (10)

132. `Collection.covers_iff`, line 28
133. `Collection.covers_sUnion`, line 39
134. `Collection.covers_of_mem`, line 44
135. `Collection.covers_empty`, line 49
136. `Collection.covers_univ_iff`, line 54
137. `Collection.Covers.mono`, line 62
138. `Collection.Covers.subset`, line 68
139. `Collection.Covers.union`, line 75
140. `Collection.Covers.trans`, line 80
141. `Collection.covers_range_iff`, line 88

### [Theorems/Image](../Aim/Relations/Functions/Theorems/Image.lean) (4)

142. `mem_range_iff`, line 34
143. `mem_image_iff`, line 48
144. `mem_preimage_iff`, line 54
145. `range_eq_image_univ`, line 63

## 3. Order theory

### [OrderTheory/Monotone](../Aim/OrderTheory/Monotone.lean) (2)

146. `monotone_iff`, line 59
147. `antitone_iff`, line 66

### [OrderTheory/SetOrder](../Aim/OrderTheory/SetOrder.lean) (7)

148. `setBelow_iff_upperBounds`, line 59
149. `setBelow_iff_lowerBounds`, line 64
150. `SetStrictlyBelow.disjoint`, line 69
151. `SetBelow.trans`, line 74
152. `EgliMilner.refl`, line 80
153. `EgliMilner.trans`, line 85
154. `exists_egliMilner_not_antisymm`, line 90

### [OrderTheory/MinMaxComparisons](../Aim/OrderTheory/MinMaxComparisons.lean) (12)

155. `max_le_iff`, line 30
156. `le_max_iff`, line 37
157. `le_min_iff`, line 44
158. `min_le_iff`, line 51
159. `max_lt`, line 60
160. `max_lt_iff`, line 67
161. `lt_max_of_lt_left`, line 74
162. `lt_max_of_lt_right`, line 81
163. `lt_max_iff`, line 88
164. `lt_min`, line 96
165. `lt_min_iff`, line 103
166. `min_lt_iff`, line 111

### [OrderTheory/Chains](../Aim/OrderTheory/Chains.lean) (27)

167. `isChain_empty`, line 70
168. `isChain_singleton`, line 77
169. `IsChain.subset`, line 84
170. `isChain_pair_iff`, line 91
171. `isChain_insert_iff`, line 98
172. `isChain_union_iff`, line 108
173. `isChain_sUnion`, line 120
174. `IsChain.lt_trichotomy`, line 133
175. `isAntichain_empty`, line 143
176. `isAntichain_singleton`, line 150
177. `IsAntichain.subset`, line 157
178. `isAntichain_iff_incomparable`, line 164
179. `isAntichain_pair_iff`, line 174
180. `IsChain.eq_of_isAntichain`, line 186
181. `isChain_of_forall_eq`, line 194
182. `isAntichain_of_forall_eq`, line 201
183. `isChain_univ_iff_isLETotal`, line 210
184. `isChain_of_total`, line 217
185. `IsAntichain.eq_of_total`, line 224
186. `IsChain.isGreatest_of_isMaximal`, line 237
187. `IsChain.isLeast_of_isMinimal`, line 244
188. `IsChain.isMaximal_iff_isGreatest`, line 251
189. `IsChain.isMinimal_iff_isLeast`, line 258
190. `isAntichain_iff_forall_isMaximal`, line 267
191. `isAntichain_iff_forall_isMinimal`, line 274
192. `isAntichain_setOf_isMaximal`, line 281
193. `isAntichain_setOf_isMinimal`, line 288

### [OrderTheory/Inclusion](../Aim/OrderTheory/Inclusion.lean) (12)

194. `Set.isLUB_sUnion`, line 204
195. `Set.isGLB_sInter`, line 209
196. `Set.isLUB_iUnion`, line 215
197. `Set.isGLB_iInter`, line 220
198. `Set.isLUB_union`, line 226
199. `Set.isGLB_inter`, line 231
200. `Set.isLeast_sInter_of_mem`, line 243
201. `Set.eq_sInter_of_isLeast`, line 249
202. `Set.exists_isLeast_iff_sInter_mem`, line 254
203. `Set.isGreatest_sUnion_of_mem`, line 260
204. `Set.eq_sUnion_of_isGreatest`, line 265
205. `Set.exists_isGreatest_iff_sUnion_mem`, line 270

### [OrderTheory/ClosureSystem](../Aim/OrderTheory/ClosureSystem.lean) (29)

206. `Collection.IsClosureSystem.univ_mem`, line 88
207. `Collection.IsClosureSystem.sInter_mem`, line 93
208. `Collection.IsClosureSystem.inter_mem`, line 98
209. `Collection.IsClosureSystem.isLeast_sInter`, line 103
210. `Collection.mem_generate_iff`, line 113
211. `Collection.subset_generate`, line 119
212. `Collection.generate_subset_of_mem`, line 124
213. `Collection.generate_subset_iff_of_mem`, line 130
214. `Collection.IsClosureSystem.generate_mem`, line 136
215. `Collection.IsClosureSystem.isLeast_generate`, line 143
216. `Collection.eq_generate_of_isLeast`, line 150
217. `Collection.eq_generate_of_subset_generate`, line 157
218. `Collection.generate_induction`, line 163
219. `Collection.generate_mono`, line 176
220. `Collection.generate_anti`, line 181
221. `Collection.IsClosureSystem.generate_eq_self_iff`, line 186
222. `Collection.IsClosureSystem.generate_generate`, line 192
223. `Collection.isClosureSystem_setOf_subset`, line 221
224. `Collection.isClosureSystem_setOf_closed_unary`, line 226
225. `Collection.isClosureSystem_setOf_closed_binary`, line 231
226. `Collection.isClosureSystem_setOf_closed_operation`, line 236
227. `Collection.isClosureSystem_setOf_closed_rule`, line 247
228. `Collection.isClosureSystem_setOf_step_subset`, line 253
229. `Collection.IsClosureSystem.inter`, line 260
230. `Collection.isClosureSystem_sInter`, line 267
231. `Collection.IsClosureSystem.isClosureOperator_generate`, line 306
232. `IsClosureOperator.isClosureSystem_setOf_eq_self`, line 312
233. `IsClosureOperator.generate_setOf_eq_self`, line 319
234. `generatedSet_eq_generate`, line 334

### [OrderTheory/Intervals](../Aim/OrderTheory/Intervals.lean) (2)

235. `Set.nonempty_Ioo_iff`, line 216
236. `Set.egliMilner_Icc_iff`, line 317

## 4. Algebra

A straight chain.

### [Theorems/Operation](../Aim/Algebra/Theorems/Operation.lean) (32)

Not top to bottom: the addition and negation block (lines 651 to 777) comes before the subtraction block (lines 492 to 639).

237. `add_left_comm`, line 651
238. `add_right_comm`, line 660
239. `add_add_add_comm`, line 669
240. `add_left_inj`, line 678
241. `add_right_inj`, line 687
242. `neg_add_cancel_left`, line 696
243. `add_neg_cancel_left`, line 705
244. `neg_add_cancel_right`, line 714
245. `add_neg_cancel_right`, line 723
246. `add_eq_zero_iff_eq_neg`, line 732
247. `add_eq_zero_iff_neg_eq`, line 741
248. `eq_neg_iff_add_eq_zero`, line 750
249. `neg_eq_zero`, line 759
250. `neg_ne_zero`, line 768
251. `neg_inj`, line 777
252. `zero_sub`, line 492
253. `sub_ne_zero`, line 501
254. `sub_neg_eq_add`, line 510
255. `neg_add_eq_sub`, line 519
256. `sub_eq_neg_add`, line 528
257. `sub_sub_cancel`, line 537
258. `sub_sub_cancel_left`, line 546
259. `sub_add_eq_sub_sub`, line 556
260. `sub_add_eq_add_sub`, line 566
261. `add_sub_assoc`, line 575
262. `sub_sub_sub_cancel_right`, line 584
263. `sub_add_sub_cancel`, line 593
264. `sub_right_inj`, line 603
265. `sub_left_inj`, line 612
266. `sub_eq_iff_eq_add`, line 621
267. `eq_sub_of_add_eq`, line 630
268. `sub_eq_of_eq_add`, line 639

### [Theorems/Field](../Aim/Algebra/Theorems/Field.lean) (56)

Not top to bottom: `inv_one` comes after `inv_eq_of_mul_eq_one_right`; `inv_inv`, `mul_inv`, `mul_div_mul_left` and `mul_div_mul_right` come before `div_add_div`.

269. `neg_one_mul`, line 154
270. `mul_neg_one`, line 161
271. `neg_eq_neg_one_mul`, line 168
272. `neg_mul_eq_neg_mul`, line 175
273. `neg_mul_eq_mul_neg`, line 182
274. `neg_mul_comm`, line 189
275. `mul_right_comm`, line 198
276. `mul_mul_mul_comm`, line 205
277. `mul_eq_zero`, line 214
278. `zero_eq_mul`, line 221
279. `mul_ne_zero`, line 228
280. `mul_ne_zero_iff`, line 235
281. `mul_self_eq_zero`, line 242
282. `mul_eq_zero_of_left`, line 249
283. `mul_eq_zero_of_right`, line 256
284. `mul_self_eq_mul_self_iff`, line 263
285. `mul_self_eq_one_iff`, line 270
286. `inv_eq_one_div`, line 290
287. `eq_inv_of_mul_eq_one_left`, line 297
288. `eq_inv_of_mul_eq_one_right`, line 304
289. `inv_eq_of_mul_eq_one_left`, line 311
290. `inv_eq_of_mul_eq_one_right`, line 318
291. `inv_one`, line 283
292. `div_self`, line 327
293. `div_one`, line 334
294. `one_div`, line 341
295. `zero_div`, line 348
296. `mul_one_div`, line 355
297. `div_ne_zero`, line 362
298. `neg_div`, line 369
299. `add_div`, line 376
300. `sub_div`, line 383
301. `div_sub_div_same`, line 390
302. `mul_div_assoc`, line 397
303. `div_mul_eq_mul_div`, line 404
304. `mul_div_right_comm`, line 411
305. `div_eq_iff`, line 420
306. `eq_div_iff`, line 427
307. `eq_div_of_mul_eq`, line 434
308. `div_eq_of_eq_mul`, line 441
309. `div_eq_one_iff_eq`, line 448
310. `div_eq_div_iff`, line 455
311. `inv_inv`, line 498
312. `mul_inv`, line 505
313. `mul_div_mul_left`, line 554
314. `mul_div_mul_right`, line 561
315. `div_add_div`, line 464
316. `div_sub_div`, line 471
317. `same_add_div`, line 478
318. `same_sub_div`, line 485
319. `inv_neg`, line 512
320. `inv_div`, line 519
321. `div_neg`, line 526
322. `div_div`, line 533
323. `div_div_eq_mul_div`, line 540
324. `div_mul_div_comm`, line 547

### [CoordinateSpace/VectorOperations](../Aim/Algebra/CoordinateSpace/VectorOperations.lean) (8)

325. `Vector.add_comm`, line 77
326. `Vector.add_assoc`, line 82
327. `Vector.zero_add`, line 88
328. `Vector.add_neg`, line 93
329. `Vector.smul_add`, line 101
330. `Vector.add_smul`, line 106
331. `Vector.mul_smul`, line 112
332. `Vector.one_smul`, line 118

### [Division/Inverse](../Aim/Algebra/Theorems/OrderedField/Division/Inverse.lean) (26)

333. `inv_pos_of_pos`, line 16
334. `inv_neg_of_neg`, line 21
335. `inv_le_inv₀`, line 28
336. `inv_lt_inv₀`, line 35
337. `inv_anti₀`, line 42
338. `inv_strictAnti₀`, line 49
339. `inv_le_inv_of_neg`, line 56
340. `inv_lt_inv_of_neg`, line 63
341. `inv_le_one₀`, line 72
342. `inv_lt_one₀`, line 79
343. `one_le_inv₀`, line 86
344. `one_lt_inv₀`, line 93
345. `inv_le_one_of_one_le₀`, line 100
346. `inv_lt_one_of_one_lt₀`, line 107
347. `inv_le_comm₀`, line 116
348. `le_inv_comm₀`, line 123
349. `inv_lt_comm₀`, line 130
350. `lt_inv_comm₀`, line 137
351. `inv_mul_le_iff₀`, line 146
352. `le_inv_mul_iff₀`, line 153
353. `mul_inv_le_iff₀`, line 160
354. `le_mul_inv_iff₀`, line 167
355. `inv_mul_lt_iff₀`, line 174
356. `lt_inv_mul_iff₀`, line 181
357. `mul_inv_lt_iff₀`, line 188
358. `lt_mul_inv_iff₀`, line 195

### [Division/Division](../Aim/Algebra/Theorems/OrderedField/Division/Division.lean) (38)

359. `div_pos`, line 19
360. `div_nonneg`, line 24
361. `div_le_div_iff_of_pos_right`, line 29
362. `div_lt_div_iff_of_pos_right`, line 34
363. `div_le_div_right_of_neg`, line 39
364. `div_lt_div_right_of_neg`, line 44
365. `div_le_iff₀`, line 49
366. `div_lt_iff₀`, line 54
367. `le_div_iff₀`, line 59
368. `lt_div_iff₀`, line 64
369. `div_neg_of_neg_of_pos`, line 71
370. `div_neg_of_pos_of_neg`, line 80
371. `div_pos_of_neg_of_neg`, line 87
372. `one_div_le_one_div_of_le`, line 96
373. `one_div_lt_one_div_of_lt`, line 103
374. `div_le_div_of_nonneg_left`, line 110
375. `div_lt_div_of_pos_left`, line 117
376. `div_lt_div_of_pos_right`, line 124
377. `div_le_div_iff_of_pos_left`, line 131
378. `div_lt_div_iff_of_pos_left`, line 138
379. `le_div_iff₀'`, line 150
380. `div_le_iff₀'`, line 157
381. `lt_div_iff₀'`, line 164
382. `div_lt_iff₀'`, line 171
383. `le_div_iff_of_neg`, line 180
384. `div_le_iff_of_neg`, line 187
385. `lt_div_iff_of_neg`, line 194
386. `div_lt_iff_of_neg`, line 201
387. `div_le_one`, line 210
388. `div_lt_one`, line 217
389. `one_le_div`, line 224
390. `one_lt_div`, line 231
391. `div_le_self`, line 238
392. `div_lt_self`, line 245
393. `le_div_self`, line 252
394. `mul_le_of_le_div₀`, line 259
395. `div_le_div_of_pos_right`, line 274
396. `one_div_pos_of_pos`, line 281

### [Division/Halves](../Aim/Algebra/Theorems/OrderedField/Division/Halves.lean) (15)

Not top to bottom: `two_mul` and `mul_two` come before `add_halves`.

397. `two_pos`, line 23
398. `one_lt_two`, line 30
399. `half_pos`, line 37
400. `two_mul`, line 82
401. `mul_two`, line 89
402. `add_halves`, line 44
403. `half_lt_self`, line 51
404. `midpoint_between`, line 58
405. `le_of_forall_pos_le_add`, line 68
406. `half_le_self`, line 96
407. `sub_half`, line 103
408. `left_lt_add_div_two`, line 110
409. `add_div_two_lt_right`, line 117
410. `exists_between`, line 124
411. `le_of_forall_pos_lt_add`, line 133

### [AbsoluteValue/AbsoluteValue](../Aim/Algebra/Theorems/OrderedField/AbsoluteValue/AbsoluteValue.lean) (40)

Not top to bottom: `abs_sub_abs_le_abs_sub` comes before `abs_abs_sub_abs_le_abs_sub`. `lt_abs`, `le_abs` and `abs_le_max_abs_abs` want `lt_max_iff` and `le_max_iff` of `MinMaxComparisons`, which this file does not import.

412. `abs_of_neg`, line 80
413. `abs_pos_of_pos`, line 87
414. `abs_pos_of_neg`, line 94
415. `abs_pos`, line 150
416. `abs_le`, line 189
417. `abs_lt`, line 199
418. `lt_abs`, line 209
419. `abs_sub_lt_iff`, line 217
420. `abs_mul`, line 244
421. `abs_sub_abs_le_abs_sub`, line 414
422. `abs_abs_sub_abs_le_abs_sub`, line 251
423. `eq_of_forall_pos_abs_sub_lt`, line 270
424. `abs_of_pos`, line 282
425. `abs_one`, line 289
426. `abs_ne_zero`, line 296
427. `abs_nonpos_iff`, line 303
428. `abs_eq_self`, line 310
429. `abs_eq_neg_self`, line 317
430. `abs_by_cases`, line 324
431. `neg_abs_le`, line 333
432. `le_abs`, line 340
433. `abs_le_abs`, line 347
434. `abs_le_abs_of_nonneg`, line 354
435. `abs_le_max_abs_abs`, line 361
436. `abs_eq`, line 370
437. `abs_eq_abs`, line 377
438. `eq_of_abs_sub_nonpos`, line 384
439. `eq_of_abs_sub_le_all`, line 391
440. `abs_sub`, line 400
441. `abs_sub_le`, line 407
442. `abs_add_three`, line 421
443. `abs_sub_le_iff`, line 428
444. `abs_sub_lt_of_nonneg_of_lt`, line 435
445. `abs_mul_abs_self`, line 444
446. `abs_mul_self`, line 451
447. `abs_le_iff_mul_self_le`, line 458
448. `abs_lt_iff_mul_self_lt`, line 465
449. `abs_le_one_iff_mul_self_le_one`, line 472
450. `abs_inv`, line 484
451. `abs_div`, line 491

### [Bounds/Bounds](../Aim/Analysis/RealLine/Bounds/Bounds.lean) (2)

452. `isSup_iff_forall_lt_exists_mem_gt`, line 69
453. `isInf_iff_forall_gt_exists_mem_lt`, line 84

### [Bounds/BoundsAlgebra](../Aim/Analysis/RealLine/Bounds/BoundsAlgebra.lean) (4)

454. `IsSup.exists_mem_sub_lt`, line 47
455. `IsInf.exists_mem_lt_add`, line 60
456. `isSup_iff_forall_pos_exists_mem_sub_lt`, line 71
457. `isInf_iff_forall_pos_exists_mem_lt_add`, line 88

## 5. Natural numbers

### [Theorems/Divisibility](../Aim/Algebra/Theorems/Divisibility.lean) (14)

458. `dvd_refl`, line 62
459. `one_dvd`, line 67
460. `dvd_trans`, line 74
461. `dvd_mul_right`, line 81
462. `dvd_mul_left`, line 86
463. `dvd_mul_of_dvd_left`, line 91
464. `dvd_mul_of_dvd_right`, line 96
465. `dvd_add`, line 103
466. `dvd_zero`, line 110
467. `zero_dvd_iff`, line 115
468. `even_iff_exists_two_mul`, line 122
469. `even_iff_two_dvd`, line 128
470. `even_two_mul`, line 133
471. `odd_two_mul_add_one`, line 138

### [Theorems/WellOrdering](../Aim/NumberSystems/NaturalNumbers/Theorems/WellOrdering.lean) (1)

472. `NaturalNumbers.exists_isLeast_of_nonempty`, line 47

### [Theorems/Exponentiation](../Aim/NumberSystems/NaturalNumbers/Theorems/Exponentiation.lean) (7)

473. `NaturalNumbers.pow_one`, line 67
474. `NaturalNumbers.one_pow`, line 72
475. `NaturalNumbers.zero_pow_succ`, line 77
476. `NaturalNumbers.pow_add`, line 85
477. `NaturalNumbers.mul_pow`, line 90
478. `NaturalNumbers.pow_mul`, line 95
479. `NaturalNumbers.pow_two`, line 102

### [Theorems/Divisibility](../Aim/NumberSystems/NaturalNumbers/Theorems/Divisibility.lean) (14)

480. `NaturalNumbers.dvd_add_right`, line 114
481. `NaturalNumbers.le_of_dvd`, line 119
482. `NaturalNumbers.dvd_antisymm`, line 124
483. `NaturalNumbers.dvd_one`, line 129
484. `NaturalNumbers.prime_def`, line 136
485. `NaturalNumbers.Prime.one_lt`, line 142
486. `NaturalNumbers.not_prime_one`, line 147
487. `NaturalNumbers.prime_two`, line 152
488. `NaturalNumbers.prime_dvd_prime_iff_eq`, line 157
489. `NaturalNumbers.exists_isLeast_one_lt_dvd`, line 164
490. `NaturalNumbers.prime_of_isLeast_one_lt_dvd`, line 170
491. `NaturalNumbers.exists_prime_and_dvd`, line 177
492. `NaturalNumbers.exists_infinite_primes`, line 184
493. `NaturalNumbers.exists_eq_partialProd_primes`, line 192

### [Theorems/Division](../Aim/NumberSystems/NaturalNumbers/Theorems/Division.lean) (6)

494. `NaturalNumbers.exists_lt_mul`, line 88
495. `NaturalNumbers.exists_isQuotientRemainder`, line 112
496. `NaturalNumbers.IsQuotientRemainder.unique`, line 119
497. `NaturalNumbers.dvd_iff_isRemainder_zero`, line 126
498. `NaturalNumbers.even_or_odd`, line 134
499. `NaturalNumbers.not_even_iff_odd`, line 139

### [Theorems/LowestTerms](../Aim/NumberSystems/NaturalNumbers/Theorems/LowestTerms.lean) (4)

500. `NaturalNumbers.coprime_comm`, line 92
501. `NaturalNumbers.not_coprime_iff_dvd`, line 99
502. `NaturalNumbers.coprime_of_dvd`, line 105
503. `NaturalNumbers.exists_coprime_mul_eq_mul`, line 112

### [Theorems/GCD](../Aim/NumberSystems/NaturalNumbers/Theorems/GCD.lean) (7)

504. `NaturalNumbers.exists_isGCD`, line 90
505. `NaturalNumbers.IsGCD.unique`, line 95
506. `NaturalNumbers.coprime_iff_isGCD_one`, line 100
507. `NaturalNumbers.coprime_of_isGCD`, line 106
508. `NaturalNumbers.exists_isLCM`, line 116
509. `NaturalNumbers.IsLCM.unique`, line 121
510. `NaturalNumbers.mul_eq_mul_of_isGCD_of_isLCM`, line 126

### [Sequences/Progressions](../Aim/Analysis/Sequences/Progressions.lean) (6)

`Sequence.partialSum_geometric_of_ratio_one` wants `NaturalNumbers.one_pow` of `Exponentiation`, which this file does not import.

511. `Sequence.isArithmetic_iff_succ`, line 92
512. `Sequence.isGeometric_iff_succ`, line 99
513. `Sequence.partialSum_arithmetic`, line 108
514. `Sequence.partialSum_arithmetic_first_last`, line 116
515. `Sequence.partialSum_geometric`, line 125
516. `Sequence.partialSum_geometric_of_ratio_one`, line 132

### [Calculus/Calculus](../Aim/Analysis/Calculus/Calculus.lean) (1)

517. `quadratic_eq_mul_monic`, line 48

## 6. Metalanguage

Independent of everything else.

### [Algorithms/Text](../Aim/MetaLanguage/Algorithms/Text.lean) (7)

518. `MetaList.cutPrefix?_nil`, line 57
519. `MetaList.cutPrefix?_eq_some_iff`, line 63
520. `MetaList.isSome_cutPrefix?_iff`, line 70
521. `MetaList.substitute_nil`, line 86
522. `MetaList.substitute_cons`, line 92
523. `MetaList.substitute_append`, line 99
524. `MetaList.substitute_singleton`, line 105

### [MetaLanguage/Nat](../Aim/MetaLanguage/Nat.lean) (17)

525. `MetaNat.stroke_cons`, line 106
526. `MetaNat.succ_ne_zero`, line 112
527. `MetaNat.succ_injective`, line 118
528. `MetaNat.induction`, line 124
529. `MetaNat.add_zero`, line 133
530. `MetaNat.add_succ`, line 139
531. `MetaNat.add_comm`, line 145
532. `MetaNat.mul_zero`, line 154
533. `MetaNat.mul_succ`, line 160
534. `MetaNat.le_iff_exists_add`, line 168
535. `MetaNat.sub?_eq_some_iff`, line 174
536. `MetaNat.toNat_ofNat`, line 182
537. `MetaNat.ofNat_toNat`, line 188
538. `MetaNat.toNat_succ`, line 194
539. `MetaNat.toNat_add`, line 200
540. `MetaNat.toNat_mul`, line 206
541. `MetaNat.le_iff_toNat_le`, line 212

## 7. Metric and topology

### [TopologicalSpaces/TopologicalSpace](../Aim/Topology/TopologicalSpaces/TopologicalSpace.lean) (1)

542. `TopologicalSpaces.RealLine` (definition), line 46

### [Metric/Metric](../Aim/MetricSpaces/Metric/Metric.lean) (1)

543. `absolute_value_metric` (definition), line 104

### [Spaces/MetricSpaces](../Aim/MetricSpaces/Spaces/MetricSpaces.lean) (1)

544. `TopologicalSpace.ofDist` (definition), line 47

### [Metric/CoordinateDistances](../Aim/MetricSpaces/Metric/CoordinateDistances.lean) (2)

545. `Vector.maxMetric` (definition), line 47
546. `Vector.taxicabMetric` (definition), line 56

### [Metric/FunctionSupremumDistance](../Aim/MetricSpaces/Metric/FunctionSupremumDistance.lean) (2)

547. `function_distance_values_has_lub`, line 43
548. `function_supremum_distance_metric` (definition), line 71

### [Norms/Norm](../Aim/NormedSpaces/Norms/Norm.lean) (1)

549. `Norm.inducedMetric` (definition), line 64

### [Spaces/MetricSubsets](../Aim/MetricSpaces/Spaces/MetricSubsets.lean) (14)

550. `MetricSpace.exists_isDiam`, line 52
551. `MetricSpace.isDiam_mono`, line 57
552. `MetricSpace.isDiam_closure_iff`, line 63
553. `MetricSpace.isBounded_fin_iUnion`, line 68
554. `MetricSpace.isDiam_union_le_add`, line 73
555. `MetricSpace.isBounded_iff_forall_center`, line 79
556. `MetricSpace.isBounded_closedBall`, line 84
557. `MetricSpace.isBounded_openBall`, line 89
558. `MetricSpace.diam_bounds_of_balls`, line 94
559. `MetricSpace.exists_isSetDistance`, line 100
560. `MetricSpace.isPointDistance_zero_iff_mem_closure`, line 105
561. `MetricSpace.mem_interior_iff_pos_pointDistance_compl`, line 110
562. `MetricSpace.abs_sub_pointDistance_le`, line 116
563. `MetricSpace.setDistance_spec`, line 126

### [Euclidean/Euclidean](../Aim/Analysis/Euclidean/Euclidean.lean) (4)

564. `Vector.dot_self_nonneg`, line 16
565. `Vector.euclideanMetric` (definition), line 31
566. `euclideanNorm_three_four`, line 44
567. `realLine_dist_eq_euclidean_one`, line 47

### [Spaces/NormedR2](../Aim/NormedSpaces/Spaces/NormedR2.lean) (1)

568. `NormedSpaces.R2` (instance), line 34

## 8. Borrowed

Stays open: the borrowed statement of BOR-001. `Calculus`, `Euclidean` and `NormedR2` rest on it wherever it is put.

### [Borrowed/SquareRoot](../Aim/Borrowed/SquareRoot.lean) (1)

569. `exists_nonneg_square_root`, line 35
