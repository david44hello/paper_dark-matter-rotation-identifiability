# Kernel axiom audit

Lean reported dependencies for 10 distinct declarations in 10 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DarkMatterRotation.lem1_harish_chandra_quaternionic_pencil` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `DarkMatterRotation.prop1_fixed_marginal_fiber_dichotomy` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `DarkMatterRotation.sec2_model_and_moment_representation` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `DarkMatterRotation.thm1_two_cycle_identifiability` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `DarkMatterRotation.thm2_kepler_periodic_identifiability` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `DarkMatterRotation.thm3_algebraic_surface_dichotomy` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `DarkMatterRotation.thm4_positive_threshold_recovery` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `DarkMatterRotation.thm5_almost_coincident_halos` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `DarkMatterRotation.thm6_minimax_separated_masses` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DarkMatterRotation.thm7_minimax_merging_masses` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
