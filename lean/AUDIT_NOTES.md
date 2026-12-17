# Audit notes

Notes for readers of [AUDIT.md](AUDIT.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The map's line numbers refer to the paper's TeX source of version 1.02.

## Status words

- `UNCONDITIONAL`: proved in Lean from the three standard axioms alone, with only the paper's own hypotheses.
- `PROVED-GIVEN`: proved in Lean from the three standard axioms, with the named input `Prop32` (Proposition 3.2) as an explicit hypothesis of the theorem.
- `NOT-FORMALIZED`: outside the formalization, for the reason given in the map.
- `NOT-COUNTED`: text with no claim in scope (open questions).

## Rows that need a remark

- `cor_3_4` has exactly the statement of `thm_1_2_a`; the paper states the inequality twice.
- `ope26_lemma_5_4` is a result the paper cites, not one it proves. It is proved here so that Theorem 3.3 needs no cited input.
- `lemma_3_1_eq_3_3` and `lemma_3_1_nonneg` use Lean's total division and logarithm (`x / 0 = 0`, `log 0 = 0`). For solutions, the paper's Lemma 3.1 gives a positive inner norm, and then the Lean quantities are the paper's. The rows do not use that positivity.
- `thm_1_2_a`: `k_{λ,V}` is written with any bounds `V₀ ≥ sup|V|` and `V₁ ≥ sup|∇V|`. The constant `C` is chosen before `Ω`, `p`, `V`, `λ`, `u` and the square, and depends only on `p₊` and `Λ_p`.

## Route differences

See [WHAT_TO_READ.md](WHAT_TO_READ.md), section "Where Lean takes another route".

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
