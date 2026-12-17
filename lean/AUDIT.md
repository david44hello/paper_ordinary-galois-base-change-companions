# Kernel axiom audit

Lean reported dependencies for 29 distinct declarations in 29 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 25.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `OrdinaryBaseChange.lemma_8_1_det` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.prop_2_1_derived` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.prop_2_1_normal_contains` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.prop_2_1_perfect_center` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.prop_2_1_sl_invariant` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.prop_4_1_commutator` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.prop_4_1_sym_spectrum` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_2_2_distinct_powers` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_2_2_factor_one` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_2_2_primitive_diagonal` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_2_2_simultaneous_orbit` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_2_3_exponent` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_2_3_scalar_value` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_3_1_legendre_invariants` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_3_1_q_choice` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_3_1_trace_zero` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_3_2_quotient_power` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_3_2_residue_set` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_3_3_odd_degree` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_4_2_cyclic_fixed` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_5_1_nested` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_5_1_strings_determined` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_5_2_angular_recovery` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_5_2_elementary_solvable` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_5_2_gamma_shifts` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_6_3_positivity` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_7_1_odd_unbounded` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_7_2_subfield` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryBaseChange.sec_8_2_euler_factor` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
