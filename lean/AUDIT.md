# Kernel axiom audit

Lean reported dependencies for 7 distinct declarations in 7 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 16.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `YauNodal.cor_3_4` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.lemma_3_1_eq_3_3` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.lemma_3_1_nonneg` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.ope26_lemma_5_4` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.sec3_1_tree_admissible` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.thm_1_2_a` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.thm_3_3` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
