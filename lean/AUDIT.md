# Kernel axiom audit

Lean reported dependencies for 19 distinct declarations in 14 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 13.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `YauNodal.Surface.cor_1_5` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.disk_isC11Domain` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.disk_isEigenfunction` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.disk_length` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.disk_nodal_nonempty` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.disk_potential_isEigenfunction` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.disk_potential_length` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.disk_potential_nodal_nonempty` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.thm_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.thm_1_2_b` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.thm_1_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.thm_1_4_a` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.thm_1_4_b` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.Surface.thm_main` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.cor_3_4` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.lemma_3_1_eq_3_3` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.lemma_3_1_nonneg` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.thm_1_2_a` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `YauNodal.thm_3_3` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
