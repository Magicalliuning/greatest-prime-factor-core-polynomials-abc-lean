import M11.GPFAndCore

/-!
# Axiom Audit for M11

Verifies that all seven unconditional main theorems depend strictly on Lean's three standard
axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace M11.Audit

/-- info: 'M11.unconditional_polynomial_gpf_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M11.unconditional_polynomial_gpf_lower_bound

/-- info: 'M11.unconditional_n_sq_add_one_gpf_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M11.unconditional_n_sq_add_one_gpf_lower_bound

/-- info: 'M11.unconditional_consecutive_prod_gpf_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M11.unconditional_consecutive_prod_gpf_lower_bound

/-- info: 'M11.unconditional_polynomial_ssmooth_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M11.unconditional_polynomial_ssmooth_finite

/-- info: 'M11.unconditional_polynomial_kFree_core_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M11.unconditional_polynomial_kFree_core_lower_bound

/-- info: 'M11.unconditional_superelliptic_curves_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M11.unconditional_superelliptic_curves_finite

/-- info: 'M11.unconditional_exponential_diff_gpf_and_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M11.unconditional_exponential_diff_gpf_and_core

end M11.Audit
