# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 26 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 11.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IsingScalingLaws.cor_1_3_a` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.cor_1_3_b` | 11, 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.deep_hypotheses_consistent` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.heat_hypotheses_consistent` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.lemma_3_3_chi` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.lemma_3_3_tail` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.lowT_hypotheses_consistent` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.prop_2_7` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.prop_3_2` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.prop_3_29_bridge` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.prop_3_8_bridge` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.prop_4_5` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.prop_4_9` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.rem_1_4_E_le_three_sub_two_delta` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.rem_4_2` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.rounded_hypotheses_consistent` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.tension_hypotheses_consistent` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.thm_1_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.thm_1_2_deep` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.thm_1_2_rounded` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.thm_2_1_i` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.thm_2_1_ii` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.thm_2_1_iii` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.thm_3_30_xi_upper` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingScalingLaws.thm_4_1` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
