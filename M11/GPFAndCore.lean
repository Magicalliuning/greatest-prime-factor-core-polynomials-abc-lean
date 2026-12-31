import Mathlib
import Theorems.Abc
import Theorems.Bridge.Radical
import M11.Statement
import M11.VojtaRadical

/-!
# Unconditional Greatest Prime Factor Lower Bounds, `k`-Free Core Growth,
# Mahler `S`-Smooth Finiteness, and Schinzel–Tijdeman Superelliptic Curves (`M11`)

Combines `M11.vojta_radical_lower_bound` (from `Theorems.vojta_truncated`), `Theorems.abc`,
and `Theorems.Bridge.radical_factorial_le` (`lsernau/abc-lean`) to prove all seven main
theorems of `M11.Statement`.
-/

open scoped BigOperators Classical
open Real Polynomial UniqueFactorizationMonoid

noncomputable section

namespace M11

/-! ### 1. Chebyshev primorial bridge: `log (intRad m) ≤ maxPrimeFac m * log 4` -/

private lemma intRad_natCast_le_four_pow_maxPrimeFac (m : ℕ) :
    intRad (m : ℤ) ≤ 4 ^ maxPrimeFac m := by
  unfold intRad
  rw [Int.natAbs_natCast]
  set P : ℕ := maxPrimeFac m
  have hsub : m.primeFactors ⊆ P.factorial.primeFactors := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ P := Finset.le_sup (f := id) hp
    exact Nat.mem_primeFactors.mpr
      ⟨hp_prime, hp_prime.dvd_factorial.mpr hp_le, Nat.factorial_ne_zero P⟩
  have hprod_le : ∏ p ∈ m.primeFactors, p ≤ ∏ p ∈ P.factorial.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_le
  have hrad_eq : ∏ p ∈ P.factorial.primeFactors, p = radical P.factorial :=
    Nat.radical_eq_prod_primeFactors.symm
  exact hprod_le.trans (hrad_eq ▸ Theorems.Bridge.radical_factorial_le P)

private lemma log_intRad_le_maxPrimeFac_mul_log_four (z : ℤ) :
    Real.log (intRad z : ℝ) ≤ (maxPrimeFac z.natAbs : ℝ) * Real.log 4 := by
  have hle : intRad z ≤ 4 ^ maxPrimeFac z.natAbs := by
    have h1 := intRad_natCast_le_four_pow_maxPrimeFac z.natAbs
    simpa only [intRad, Int.natAbs_natCast] using h1
  have hpos : (0 : ℝ) < (intRad z : ℝ) := by exact_mod_cast intRad_pos z
  have hcast : (intRad z : ℝ) ≤ (4 : ℝ) ^ maxPrimeFac z.natAbs := by exact_mod_cast hle
  calc Real.log (intRad z : ℝ)
      ≤ Real.log ((4 : ℝ) ^ maxPrimeFac z.natAbs) := Real.log_le_log hpos hcast
    _ = (maxPrimeFac z.natAbs : ℝ) * Real.log 4 := Real.log_pow 4 (maxPrimeFac z.natAbs)

/-! ### 2. Two-sided Vojta radical bound for all nonzero `n : ℤ` and polynomial size bound -/

private lemma comp_neg_X_comp_neg_X {R : Type*} [CommRing R] (p : Polynomial R) :
    (p.comp (-Polynomial.X)).comp (-Polynomial.X) = p := by
  rw [Polynomial.comp_assoc]
  have hneg : (-Polynomial.X : Polynomial R).comp (-Polynomial.X) = Polynomial.X := by
    simp [Polynomial.neg_comp, Polynomial.X_comp]
  rw [hneg, Polynomial.comp_X]

private lemma squarefree_comp_neg_X {R : Type*} [CommRing R] {p : Polynomial R}
    (hp : Squarefree p) : Squarefree (p.comp (-Polynomial.X)) := by
  intro r hr
  rcases hr with ⟨q, hq⟩
  have h1 : p = (r.comp (-Polynomial.X)) * (r.comp (-Polynomial.X)) * (q.comp (-Polynomial.X)) := by
    have := congrArg (fun f => f.comp (-Polynomial.X)) hq
    simpa only [comp_neg_X_comp_neg_X, Polynomial.mul_comp] using this
  have hu : IsUnit (r.comp (-Polynomial.X)) := hp (r.comp (-Polynomial.X)) ⟨q.comp (-Polynomial.X), h1⟩
  rcases hu with ⟨u, hu_eq⟩
  refine isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹ : Polynomial R).comp (-Polynomial.X), ?_⟩
  have hmul : (r.comp (-Polynomial.X)) * (↑u⁻¹ : Polynomial R) = 1 := by
    rw [← hu_eq]; exact Units.mul_inv u
  have := congrArg (fun f => f.comp (-Polynomial.X)) hmul
  simpa only [Polynomial.mul_comp, comp_neg_X_comp_neg_X, Polynomial.one_comp] using this

private lemma natDegree_comp_neg_X (F : Polynomial ℤ) :
    (F.comp (-Polynomial.X)).natDegree = F.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]

private lemma vojta_radical_lower_bound_int
    (F : Polynomial ℤ) (hsqf : Squarefree (F.map (Int.castRingHom ℚ))) (hdeg2 : 2 ≤ F.natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, n ≠ 0 → F.eval n ≠ 0 →
      ((F.natDegree : ℝ) - 1 - ε) * Real.log (n.natAbs : ℝ) - C ≤
        Real.log (intRad (F.eval n) : ℝ) := by
  obtain ⟨Cpos, hCpos⟩ := vojta_radical_lower_bound F hsqf hdeg2 hε
  let G : Polynomial ℤ := F.comp (-Polynomial.X)
  have hG_deg : G.natDegree = F.natDegree := natDegree_comp_neg_X F
  have hG_sqf : Squarefree (G.map (Int.castRingHom ℚ)) := by
    have hmap : G.map (Int.castRingHom ℚ) = (F.map (Int.castRingHom ℚ)).comp (-Polynomial.X) := by
      dsimp only [G]
      rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [hmap]
    exact squarefree_comp_neg_X hsqf
  obtain ⟨Cneg, hCneg⟩ := vojta_radical_lower_bound G hG_sqf (hG_deg ▸ hdeg2) hε
  refine ⟨max 0 (max Cpos Cneg), le_max_left _ _, fun n hn0 hFn0 => ?_⟩
  have hpos_ge : Cpos ≤ max 0 (max Cpos Cneg) := (le_max_left Cpos Cneg).trans (le_max_right _ _)
  have hneg_ge : Cneg ≤ max 0 (max Cpos Cneg) := (le_max_right Cpos Cneg).trans (le_max_right _ _)
  have ht1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn0
  rcases Int.natAbs_eq n with hn_pos | hn_neg
  · have hFn_eq : F.eval (n.natAbs : ℤ) = F.eval n := congrArg F.eval hn_pos.symm
    have h1 := hCpos n.natAbs ht1 (hFn_eq.symm ▸ hFn0)
    rw [hFn_eq] at h1
    linarith
  · have hGn_eq : G.eval (n.natAbs : ℤ) = F.eval n := by
      dsimp only [G]
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← hn_neg]
    have h1 := hCneg n.natAbs ht1 (hGn_eq.symm ▸ hFn0)
    rw [hGn_eq, hG_deg] at h1
    linarith

private lemma eval_natAbs_le_mul_pow (F : Polynomial ℤ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℤ, n ≠ 0 →
      ((F.eval n).natAbs : ℝ) ≤ M * (n.natAbs : ℝ) ^ F.natDegree := by
  let M : ℝ := max 1 (∑ i ∈ Finset.range (F.natDegree + 1), |(F.coeff i : ℝ)|)
  refine ⟨M, le_max_left _ _, fun n hn0 => ?_⟩
  have hcast : ((F.eval n).natAbs : ℝ) = |((F.eval n : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast]
  have heval_int : F.eval n = ∑ i ∈ Finset.range (F.natDegree + 1), F.coeff i * n ^ i :=
    Polynomial.eval_eq_sum_range n
  have heval : ((F.eval n : ℤ) : ℝ) =
      ∑ i ∈ Finset.range (F.natDegree + 1), (F.coeff i : ℝ) * (n : ℝ) ^ i := by
    rw [heval_int]
    push_cast
    rfl
  rw [heval]
  have hn_ge1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn0
  have hn_abs : |((n : ℤ) : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  calc |∑ i ∈ Finset.range (F.natDegree + 1), (F.coeff i : ℝ) * (n : ℝ) ^ i|
      ≤ ∑ i ∈ Finset.range (F.natDegree + 1), |(F.coeff i : ℝ) * (n : ℝ) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (F.natDegree + 1), |(F.coeff i : ℝ)| * (n.natAbs : ℝ) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_pow, hn_abs]
    _ ≤ ∑ i ∈ Finset.range (F.natDegree + 1), |(F.coeff i : ℝ)| * (n.natAbs : ℝ) ^ F.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn_ge1 hi_le) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (F.natDegree + 1), |(F.coeff i : ℝ)|) *
          (n.natAbs : ℝ) ^ F.natDegree := by rw [← Finset.sum_mul]
    _ ≤ M * (n.natAbs : ℝ) ^ F.natDegree :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### 3. Greatest prime factor bounds & Mahler `S`-smooth finiteness (Theorems 1–4) -/

/-- **Theorem 1**: Sharp greatest prime factor lower bound for every squarefree `F ∈ ℤ[X]`
of degree `d ≥ 2`. -/
theorem unconditional_polynomial_gpf_lower_bound : PolynomialGPFStmt := by
  intro F hsqf hdeg2 ε hε
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨C0, _, hC0⟩ := vojta_radical_lower_bound_int F hsqf hdeg2 (ε := ε * Real.log 4)
    (mul_pos hε hlog4_pos)
  refine ⟨C0 / Real.log 4, fun n hn0 hFn0 => ?_⟩
  have h1 := hC0 n hn0 hFn0
  have h2 := log_intRad_le_maxPrimeFac_mul_log_four (F.eval n)
  have h3 : ((F.natDegree : ℝ) - 1 - ε * Real.log 4) * Real.log (n.natAbs : ℝ) - C0 ≤
      (maxPrimeFac (F.eval n).natAbs : ℝ) * Real.log 4 := h1.trans h2
  have hdiv := (div_le_iff₀ hlog4_pos).mpr h3
  have hlhs : (((F.natDegree : ℝ) - 1 - ε * Real.log 4) * Real.log (n.natAbs : ℝ) - C0) /
      Real.log 4 =
      (((F.natDegree : ℝ) - 1) / Real.log 4 - ε) * Real.log (n.natAbs : ℝ) - C0 / Real.log 4 := by
    field_simp [hlog4_pos.ne']
  linarith

/-- **Theorem 2**: Sharp greatest prime factor lower bound for `n^2 + 1`. -/
theorem unconditional_n_sq_add_one_gpf_lower_bound : NSqAddOneGPFStmt := by
  intro ε hε
  let F : Polynomial ℤ := Polynomial.X ^ 2 + 1
  have hdeg : F.natDegree = 2 := by
    dsimp only [F]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hsqf : Squarefree (F.map (Int.castRingHom ℚ)) := by
    set p : Polynomial ℚ := F.map (Int.castRingHom ℚ)
    have hp_eq : p = Polynomial.X ^ 2 + 1 := by
      dsimp only [p, F]; simp [Polynomial.map_add, Polynomial.map_pow]
    have hdp_eq : Polynomial.derivative p = 2 * Polynomial.X := by
      rw [hp_eq]
      simp [Polynomial.derivative_add, Polynomial.derivative_pow, map_ofNat]
    have hbezout : (1 : Polynomial ℚ) * p + (Polynomial.C (-(1 / 2 : ℚ)) * Polynomial.X) *
        Polynomial.derivative p = 1 := by
      rw [hdp_eq, hp_eq]
      have h2 : Polynomial.C (-(1 / 2 : ℚ)) * (2 : Polynomial ℚ) = -1 := by
        have hq : (-(1 / 2 : ℚ)) * 2 = -1 := by norm_num
        rw [← map_ofNat Polynomial.C 2, ← map_mul, hq, map_neg, map_one]
      calc (1 : Polynomial ℚ) * (Polynomial.X ^ 2 + 1) +
            Polynomial.C (-(1 / 2 : ℚ)) * Polynomial.X * (2 * Polynomial.X)
          = Polynomial.X ^ 2 + 1 +
            (Polynomial.C (-(1 / 2 : ℚ)) * 2) * Polynomial.X ^ 2 := by ring
        _ = Polynomial.X ^ 2 + 1 + (-1) * Polynomial.X ^ 2 := by rw [h2]
        _ = 1 := by ring
    intro r hr
    rcases hr with ⟨q, hq⟩
    have hr_p : r ∣ p := ⟨r * q, by rw [hq]; ring⟩
    have hr_dp : r ∣ Polynomial.derivative p := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_mul]
      exact ⟨Polynomial.derivative r * q + Polynomial.derivative r * q + r * Polynomial.derivative q,
        by ring⟩
    have hr_1 : r ∣ 1 := by
      rw [← hbezout]
      exact dvd_add (dvd_mul_of_dvd_right hr_p _) (dvd_mul_of_dvd_right hr_dp _)
    exact isUnit_of_dvd_one hr_1
  obtain ⟨C, hC⟩ := unconditional_polynomial_gpf_lower_bound F hsqf (hdeg ▸ le_rfl) ε hε
  refine ⟨C, fun n hn => ?_⟩
  have hne : (n : ℤ) ≠ 0 := by omega
  have heval : F.eval (n : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) := by
    dsimp only [F]; simp
  have hFne : F.eval (n : ℤ) ≠ 0 := by rw [heval]; positivity
  have h1 := hC (n : ℤ) hne hFne
  rw [hdeg, heval, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  norm_num at h1 ⊢
  exact h1

private lemma prod_X_add_nat_natDegree (k : ℕ) :
    (∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (j : ℤ))).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hmon1 : (∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (j : ℤ))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C (j : ℤ)
    have hmon2 : (Polynomial.X + Polynomial.C (k : ℤ)).Monic := Polynomial.monic_X_add_C (k : ℤ)
    rw [Polynomial.natDegree_mul hmon1.ne_zero hmon2.ne_zero, ih, Polynomial.natDegree_X_add_C]

private lemma squarefree_X_add_C_rat (a : ℚ) : Squarefree (Polynomial.X + Polynomial.C a) :=
  (Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C a)).squarefree

private lemma isCoprime_X_add_C_rat {a b : ℚ} (hne : a ≠ b) :
    IsCoprime (Polynomial.X + Polynomial.C a) (Polynomial.X + Polynomial.C b) := by
  let c : ℚ := (a - b)⁻¹
  refine ⟨Polynomial.C c, -Polynomial.C c, ?_⟩
  have hcab : c * (a - b) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hne)
  calc Polynomial.C c * (Polynomial.X + Polynomial.C a) +
        -Polynomial.C c * (Polynomial.X + Polynomial.C b)
      = Polynomial.C c * Polynomial.C (a - b) := by
        rw [map_sub]; ring
    _ = Polynomial.C (c * (a - b)) := (map_mul Polynomial.C c (a - b)).symm
    _ = 1 := by rw [hcab, map_one]

private lemma squarefree_prod_X_add_nat_rat (k : ℕ) :
    Squarefree (∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (j : ℚ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hcop : IsCoprime (∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (j : ℚ)))
        (Polynomial.X + Polynomial.C (k : ℚ)) := by
      refine IsCoprime.prod_left fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      exact isCoprime_X_add_C_rat (by exact_mod_cast hjk.ne)
    exact squarefree_mul_of_coprime hcop ih (squarefree_X_add_C_rat (k : ℚ))

private lemma prod_X_add_nat_squarefree_rat (k : ℕ) :
    Squarefree ((∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (j : ℤ))).map
      (Int.castRingHom ℚ)) := by
  rw [Polynomial.map_prod]
  have heq : ∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (j : ℤ)).map (Int.castRingHom ℚ) =
      ∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (j : ℚ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Polynomial.map_add, Polynomial.map_X]
  rw [heq]
  exact squarefree_prod_X_add_nat_rat k

/-- **Theorem 3**: Sharp quantitative Pólya / Erdős #368 greatest prime factor lower bound
for products of `k ≥ 2` consecutive integers. -/
theorem unconditional_consecutive_prod_gpf_lower_bound : ConsecutiveProdGPFStmt := by
  intro k hk ε hε
  let F : Polynomial ℤ := ∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (j : ℤ))
  have hdeg : F.natDegree = k := prod_X_add_nat_natDegree k
  have hsqf : Squarefree (F.map (Int.castRingHom ℚ)) := prod_X_add_nat_squarefree_rat k
  obtain ⟨C, hC⟩ := unconditional_polynomial_gpf_lower_bound F hsqf (hdeg ▸ hk) ε hε
  refine ⟨C, fun n hn => ?_⟩
  have hne : (n : ℤ) ≠ 0 := by omega
  have heval : F.eval (n : ℤ) = ((∏ j ∈ Finset.range k, (n + j) : ℕ) : ℤ) := by
    dsimp only [F]
    rw [Polynomial.eval_prod]
    push_cast
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  have hprod_pos : 0 < ∏ j ∈ Finset.range k, (n + j) :=
    Finset.prod_pos fun j _ => by omega
  have hFne : F.eval (n : ℤ) ≠ 0 := by rw [heval]; exact_mod_cast hprod_pos.ne'
  have h1 := hC (n : ℤ) hne hFne
  rw [hdeg, heval, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  exact h1

/-- **Theorem 4**: Complete Størmer–Pólya–Mahler `S`-smooth polynomial finiteness. -/
theorem unconditional_polynomial_ssmooth_finite : PolynomialSSmoothFiniteStmt := by
  intro F hsqf hdeg2 S
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let ε : ℝ := 1 / (2 * Real.log 4)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := unconditional_polynomial_gpf_lower_bound F hsqf hdeg2 ε hε_pos
  let Pmax : ℕ := S.sup id
  let B : ℕ := Nat.ceil (Real.exp (2 * Real.log 4 * ((Pmax : ℝ) + C)))
  refine (Set.finite_Icc (-(B : ℤ)) (B : ℤ)).subset fun n hn => ?_
  rcases hn with ⟨hFn0, hsmooth⟩
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨by omega, by omega⟩
  have hgpf_le : maxPrimeFac (F.eval n).natAbs ≤ Pmax := by
    unfold maxPrimeFac
    exact Finset.sup_le fun p hp => Finset.le_sup (f := id) (hsmooth p hp)
  have h1 := hC n hn0 hFn0
  have hd_ge2 : (2 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hdeg2
  have hslope : 1 / (2 * Real.log 4) ≤ ((F.natDegree : ℝ) - 1) / Real.log 4 - ε := by
    dsimp only [ε]
    have h12 : (1 : ℝ) / Real.log 4 ≤ ((F.natDegree : ℝ) - 1) / Real.log 4 :=
      div_le_div_of_nonneg_right (by linarith) hlog4_pos.le
    have hhalf : 1 / Real.log 4 - 1 / (2 * Real.log 4) = 1 / (2 * Real.log 4) := by
      field_simp [hlog4_pos.ne']; ring
    linarith
  have hlog_nn : 0 ≤ Real.log (n.natAbs : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr hn0)
  have h2 : 1 / (2 * Real.log 4) * Real.log (n.natAbs : ℝ) - C ≤ (Pmax : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hslope hlog_nn
    have hgpf_r : (maxPrimeFac (F.eval n).natAbs : ℝ) ≤ (Pmax : ℝ) := by exact_mod_cast hgpf_le
    linarith
  have hlog_le : Real.log (n.natAbs : ℝ) ≤ 2 * Real.log 4 * ((Pmax : ℝ) + C) := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      1 / (2 * Real.log 4) * Real.log (n.natAbs : ℝ) ≤ (Pmax : ℝ) + C)
      (by positivity : 0 ≤ 2 * Real.log 4)
    have hcancel : 2 * Real.log 4 * (1 / (2 * Real.log 4) * Real.log (n.natAbs : ℝ)) =
        Real.log (n.natAbs : ℝ) := by field_simp [hlog4_pos.ne']
    rwa [hcancel] at hmul
  have hn_pos : (0 : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn0
  have hn_le_exp : (n.natAbs : ℝ) ≤ Real.exp (2 * Real.log 4 * ((Pmax : ℝ) + C)) := by
    rw [← Real.exp_log hn_pos]
    exact Real.exp_le_exp.mpr hlog_le
  have hn_le_B : n.natAbs ≤ B := by
    have : (n.natAbs : ℝ) ≤ (B : ℝ) := hn_le_exp.trans (Nat.le_ceil _)
    exact_mod_cast this
  exact ⟨by omega, by omega⟩

/-! ### 4. Granville–Vojta `k`-free core growth & Schinzel–Tijdeman superelliptic curves (Theorems 5–6) -/

private lemma intRad_mul_pow_le {s y k : ℕ} (hs : 0 < s) (hy : 0 < y) :
    intRad ((s * y ^ k : ℕ) : ℤ) ≤ s * y := by
  have hrad_le_self : ∀ m : ℕ, 0 < m → intRad (m : ℤ) ≤ m := fun m hm => by
    unfold intRad
    rw [Int.natAbs_natCast]
    exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have hrad_pow : intRad ((y ^ k : ℕ) : ℤ) ≤ y := by
    by_cases hk0 : k = 0
    · subst hk0; simp [intRad]; omega
    · unfold intRad
      rw [Int.natAbs_natCast, Nat.primeFactors_pow y hk0]
      exact Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)
  have hmul : intRad ((s * y ^ k : ℕ) : ℤ) ≤ intRad (s : ℤ) * intRad ((y ^ k : ℕ) : ℤ) := by
    have := intRad_mul_le (s : ℤ) ((y ^ k : ℕ) : ℤ)
    simpa [Nat.cast_mul] using this
  exact hmul.trans (Nat.mul_le_mul (hrad_le_self s hs) hrad_pow)

/-- **Theorem 5**: Granville–Vojta sharp `k`-free core lower bound for squarefree polynomials. -/
theorem unconditional_polynomial_kFree_core_lower_bound : PolynomialKFreeCoreStmt := by
  intro F hsqf hdeg2 k hk ε hε
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let δ : ℝ := ((k : ℝ) - 1) / (k : ℝ) * ε
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨C0, _, hC0⟩ := vojta_radical_lower_bound_int F hsqf hdeg2 hδ_pos
  obtain ⟨M, hM1, hM⟩ := eval_natAbs_le_mul_pow F
  let C1 : ℝ := (k : ℝ) / ((k : ℝ) - 1) * (C0 + Real.log M / (k : ℝ))
  refine ⟨Real.exp (-C1), Real.exp_pos _, fun n s y hn0 hFn0 hfac => ?_⟩
  have hFn_pos : 0 < (F.eval n).natAbs := Int.natAbs_pos.mpr hFn0
  have hs_pos : 0 < s := by
    by_contra h0; push Not at h0; have : s = 0 := by omega
    rw [this, zero_mul] at hfac; omega
  have hy_pos : 0 < y := by
    by_contra h0; push Not at h0; have : y = 0 := by omega
    rw [this, zero_pow (by omega : k ≠ 0), mul_zero] at hfac; omega
  have hvojta := hC0 n hn0 hFn0
  have hrad_le : intRad (F.eval n) ≤ s * y := by
    have h1 := intRad_mul_pow_le (k := k) hs_pos hy_pos
    have h2 : intRad (F.eval n) = intRad ((F.eval n).natAbs : ℤ) := by
      unfold intRad; rw [Int.natAbs_natCast]
    rw [h2, hfac]
    exact h1
  have hrad_pos : (0 : ℝ) < (intRad (F.eval n) : ℝ) := by exact_mod_cast intRad_pos _
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hy_r_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
  have hlog_rad : Real.log (intRad (F.eval n) : ℝ) ≤ Real.log (s : ℝ) + Real.log (y : ℝ) := by
    calc Real.log (intRad (F.eval n) : ℝ)
        ≤ Real.log ((s : ℝ) * (y : ℝ)) := Real.log_le_log hrad_pos (by exact_mod_cast hrad_le)
      _ = Real.log (s : ℝ) + Real.log (y : ℝ) := Real.log_mul hs_r_pos.ne' hy_r_pos.ne'
  have hlog_fac : Real.log (s : ℝ) + (k : ℝ) * Real.log (y : ℝ) ≤
      Real.log M + (F.natDegree : ℝ) * Real.log (n.natAbs : ℝ) := by
    have hFn_r : ((F.eval n).natAbs : ℝ) = (s : ℝ) * (y : ℝ) ^ k := by exact_mod_cast hfac
    have hFn_ub := hM n hn0
    rw [hFn_r] at hFn_ub
    have hM_pos : 0 < M := by linarith
    have hn_pos : (0 : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn0
    have hlog := Real.log_le_log (by positivity) hFn_ub
    rw [Real.log_mul hs_r_pos.ne' (pow_pos hy_r_pos k).ne', Real.log_pow,
      Real.log_mul hM_pos.ne' (pow_pos hn_pos F.natDegree).ne', Real.log_pow] at hlog
    exact hlog
  have hlog_y : Real.log (y : ℝ) ≤
      (Real.log M + (F.natDegree : ℝ) * Real.log (n.natAbs : ℝ) - Real.log (s : ℝ)) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    linarith
  have hcomb : (((F.natDegree : ℝ) - 1 - (F.natDegree : ℝ) / (k : ℝ) - δ) *
      Real.log (n.natAbs : ℝ) - (C0 + Real.log M / (k : ℝ))) ≤
      (((k : ℝ) - 1) / (k : ℝ)) * Real.log (s : ℝ) := by
    have hsub1 : (Real.log M + (F.natDegree : ℝ) * Real.log (n.natAbs : ℝ) - Real.log (s : ℝ)) /
        (k : ℝ) =
        Real.log M / (k : ℝ) + (F.natDegree : ℝ) / (k : ℝ) * Real.log (n.natAbs : ℝ) -
        Real.log (s : ℝ) / (k : ℝ) := by ring
    have hsub2 : Real.log (s : ℝ) - Real.log (s : ℝ) / (k : ℝ) =
        (((k : ℝ) - 1) / (k : ℝ)) * Real.log (s : ℝ) := by field_simp [hk_pos.ne']
    linarith
  have hfrac_pos : (0 : ℝ) < (k : ℝ) / ((k : ℝ) - 1) := div_pos hk_pos hk1_pos
  have hmul := mul_le_mul_of_nonneg_left hcomb hfrac_pos.le
  have hR_eq : (k : ℝ) / ((k : ℝ) - 1) * ((((k : ℝ) - 1) / (k : ℝ)) * Real.log (s : ℝ)) =
      Real.log (s : ℝ) := by field_simp [hk_pos.ne', hk1_pos.ne']
  have hL_eq : (k : ℝ) / ((k : ℝ) - 1) *
      ((((F.natDegree : ℝ) - 1 - (F.natDegree : ℝ) / (k : ℝ) - δ) * Real.log (n.natAbs : ℝ) -
        (C0 + Real.log M / (k : ℝ)))) =
      ((F.natDegree : ℝ) - 1 - 1 / ((k : ℝ) - 1) - ε) * Real.log (n.natAbs : ℝ) - C1 := by
    dsimp only [δ, C1]
    field_simp [hk_pos.ne', hk1_pos.ne']
    ring
  rw [hR_eq, hL_eq] at hmul
  have hn_pos : (0 : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn0
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log hs_r_pos, sub_eq_add_neg, add_comm, Real.exp_add,
    mul_comm ((F.natDegree : ℝ) - 1 - 1 / ((k : ℝ) - 1) - ε) (Real.log (n.natAbs : ℝ)),
    ← Real.rpow_def_of_pos hn_pos] at hexp
  exact hexp

/-- **Theorem 6**: Schinzel–Tijdeman superelliptic curve finiteness (both fixed `k` and
simultaneous `(x, y, k)` with `|y| ≥ 2`). -/
theorem unconditional_superelliptic_curves_finite : SuperellipticSimultaneousFiniteStmt := by
  intro F hsqf hdeg2 A hA
  constructor
  · -- Part (a): fixed `k ≥ 2` with `(d - 1) * (k - 1) > 1`
    intro k hk hdk
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hexp_pos : (0 : ℝ) < (F.natDegree : ℝ) - 1 - 1 / ((k : ℝ) - 1) := by
      have hdk_r : (1 : ℝ) < ((F.natDegree : ℝ) - 1) * ((k : ℝ) - 1) := by
        have h1 : (2 : ℕ) ≤ (F.natDegree - 1) * (k - 1) := by omega
        have h2 : (2 : ℝ) ≤ ((F.natDegree - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_sub (by omega : 1 ≤ F.natDegree), Nat.cast_sub (by omega : 1 ≤ k),
          Nat.cast_one] at h2
        linarith
      have hlt : 1 / ((k : ℝ) - 1) < (F.natDegree : ℝ) - 1 := by
        rw [div_lt_iff₀ hk1_pos]
        linarith
      linarith
    let α : ℝ := ((F.natDegree : ℝ) - 1 - 1 / ((k : ℝ) - 1)) / 2
    have hα_pos : 0 < α := half_pos hexp_pos
    obtain ⟨c, hc_pos, hc⟩ := unconditional_polynomial_kFree_core_lower_bound F hsqf hdeg2 k hk α hα_pos
    have hF_ne : F ≠ 0 := fun h0 => hsqf.ne_zero (by rw [h0, Polynomial.map_zero])
    let BX : ℕ := max (Nat.ceil (((A.natAbs : ℝ) / c) ^ (1 / α))) (F.roots.toFinset.sup Int.natAbs)
    obtain ⟨M, hM1, hM⟩ := eval_natAbs_le_mul_pow F
    let BY : ℕ := Nat.ceil (M * ((max BX 1 : ℕ) : ℝ) ^ F.natDegree) + (F.eval 0).natAbs
    refine ((Set.finite_Icc (-(BX : ℤ)) (BX : ℤ)).prod
      (Set.finite_Icc (-(BY : ℤ)) (BY : ℤ))).subset ?_
    rintro ⟨x, y⟩ heq
    change F.eval x = A * y ^ k at heq
    have hx_le : x.natAbs ≤ BX := by
      by_cases hx0 : x = 0
      · subst hx0; simp
      by_cases hFx0 : F.eval x = 0
      · have hmem : x ∈ F.roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF_ne).mpr hFx0)
        exact (Finset.le_sup (f := Int.natAbs) hmem).trans (le_max_right _ _)
      · have hfac : (F.eval x).natAbs = A.natAbs * y.natAbs ^ k := by
          rw [heq, Int.natAbs_mul, Int.natAbs_pow]
        have h1 := hc x A.natAbs y.natAbs hx0 hFx0 hfac
        have hsub : (F.natDegree : ℝ) - 1 - 1 / ((k : ℝ) - 1) - α = α := by dsimp only [α]; ring
        rw [hsub] at h1
        have h2 : (x.natAbs : ℝ) ^ α ≤ (A.natAbs : ℝ) / c := by
          rw [le_div_iff₀ hc_pos]; linarith
        have h3 : ((x.natAbs : ℝ) ^ α) ^ (1 / α) ≤ ((A.natAbs : ℝ) / c) ^ (1 / α) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) α) h2 (by positivity)
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hα_pos.ne',
          Real.rpow_one] at h3
        have h4 : (x.natAbs : ℝ) ≤ (Nat.ceil (((A.natAbs : ℝ) / c) ^ (1 / α)) : ℝ) :=
          h3.trans (Nat.le_ceil _)
        exact (by exact_mod_cast h4 : x.natAbs ≤ Nat.ceil (((A.natAbs : ℝ) / c) ^ (1 / α))).trans
          (le_max_left _ _)
    have hy_le : y.natAbs ≤ BY := by
      by_cases hy0 : y = 0
      · subst hy0; simp
      have h1 : y.natAbs ≤ (F.eval x).natAbs := by
        have hA1 : 1 ≤ A.natAbs := Int.natAbs_pos.mpr hA
        have hyk : y.natAbs ≤ y.natAbs ^ k := Nat.le_self_pow (by omega) y.natAbs
        have hfac : (F.eval x).natAbs = A.natAbs * y.natAbs ^ k := by
          rw [heq, Int.natAbs_mul, Int.natAbs_pow]
        exact hyk.trans (hfac ▸ Nat.le_mul_of_pos_left _ hA1)
      by_cases hx0 : x = 0
      · subst hx0; dsimp only [BY]; omega
      · have h2 := hM x hx0
        have h3 : ((F.eval x).natAbs : ℝ) ≤ M * ((max BX 1 : ℕ) : ℝ) ^ F.natDegree := by
          refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hx_le.trans (le_max_left BX 1)) _
        have h4 : (F.eval x).natAbs ≤ Nat.ceil (M * ((max BX 1 : ℕ) : ℝ) ^ F.natDegree) := by
          exact_mod_cast h3.trans (Nat.le_ceil _)
        dsimp only [BY]
        omega
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · -- Part (b): simultaneous `(x, y, k)` with `|y| ≥ 2`
    obtain ⟨M, hM1, hM⟩ := eval_natAbs_le_mul_pow F
    -- Unified bound via `vojta_radical_lower_bound_int` with `ε = 1 / 12`
    obtain ⟨C0, _, hC0⟩ := vojta_radical_lower_bound_int F hsqf hdeg2 (ε := 1 / 12) (by norm_num)
    let C_top : ℝ := 12 * (C0 + Real.log (A.natAbs : ℝ) + Real.log M / 2)
    let BX : ℕ := Nat.ceil (Real.exp C_top)
    let BY : ℕ := Nat.ceil (M * ((max BX 1 : ℕ) : ℝ) ^ F.natDegree) + (F.eval 0).natAbs
    refine ((Set.finite_Icc (-(BX : ℤ)) (BX : ℤ)).prod
      ((Set.finite_Icc (-(BY : ℤ)) (BY : ℤ)).prod (Set.finite_Iic BY))).subset ?_
    rintro ⟨x, y, k⟩ ⟨hy2, hdk, heq⟩
    have hA_pos : 0 < A.natAbs := Int.natAbs_pos.mpr hA
    have hy_pos : 0 < y.natAbs := by omega
    have hk2 : 2 ≤ k := by rcases hdk with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hFx_ne : F.eval x ≠ 0 := by
      rw [heq]
      exact mul_ne_zero hA (pow_ne_zero k (Int.natAbs_pos.mp hy_pos))
    have hx_le : x.natAbs ≤ BX := by
      by_cases hx0 : x = 0
      · subst hx0; simp
      have hfac : (F.eval x).natAbs = A.natAbs * y.natAbs ^ k := by
        rw [heq, Int.natAbs_mul, Int.natAbs_pow]
      have hvojta := hC0 x hx0 hFx_ne
      have hrad_le : intRad (F.eval x) ≤ A.natAbs * y.natAbs := by
        have h1 := intRad_mul_pow_le (k := k) hA_pos hy_pos
        have h2 : intRad (F.eval x) = intRad ((F.eval x).natAbs : ℤ) := by
          unfold intRad; rw [Int.natAbs_natCast]
        rw [h2, hfac]; exact h1
      have hrad_pos : (0 : ℝ) < (intRad (F.eval x) : ℝ) := by exact_mod_cast intRad_pos _
      have hA_r_pos : (0 : ℝ) < (A.natAbs : ℝ) := by exact_mod_cast hA_pos
      have hy_r_pos : (0 : ℝ) < (y.natAbs : ℝ) := by exact_mod_cast hy_pos
      have hlog_rad : Real.log (intRad (F.eval x) : ℝ) ≤
          Real.log (A.natAbs : ℝ) + Real.log (y.natAbs : ℝ) := by
        calc Real.log (intRad (F.eval x) : ℝ)
            ≤ Real.log ((A.natAbs : ℝ) * (y.natAbs : ℝ)) :=
              Real.log_le_log hrad_pos (by exact_mod_cast hrad_le)
          _ = Real.log (A.natAbs : ℝ) + Real.log (y.natAbs : ℝ) :=
              Real.log_mul hA_r_pos.ne' hy_r_pos.ne'
      have hlog_y : (k : ℝ) * Real.log (y.natAbs : ℝ) ≤
          Real.log M + (F.natDegree : ℝ) * Real.log (x.natAbs : ℝ) := by
        have hFn_ub := hM x hx0
        have hyk_le : (y.natAbs : ℝ) ^ k ≤ ((F.eval x).natAbs : ℝ) := by
          have : y.natAbs ^ k ≤ A.natAbs * y.natAbs ^ k := Nat.le_mul_of_pos_left _ hA_pos
          rw [← hfac] at this; exact_mod_cast this
        have hM_pos : 0 < M := by linarith
        have hx_r_pos : (0 : ℝ) < (x.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hx0
        have hlog := Real.log_le_log (pow_pos hy_r_pos k) (hyk_le.trans hFn_ub)
        rw [Real.log_pow, Real.log_mul hM_pos.ne' (pow_pos hx_r_pos F.natDegree).ne',
          Real.log_pow] at hlog
        exact hlog
      have hlogx_nn : 0 ≤ Real.log (x.natAbs : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr hx0)
      have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
      have hlogx_le : Real.log (x.natAbs : ℝ) ≤ C_top := by
        rcases hdk with ⟨hd3, hk2'⟩ | ⟨hd2, hk3⟩
        · -- `d ≥ 3, k ≥ 2`: `d - 1 - 1/12 - d/2 ≥ 5/12 ≥ 1/12`
          have hd_r : (3 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hd3
          have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2'
          have hlogy_nn : 0 ≤ Real.log (y.natAbs : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hy_pos)
          have hy_half : Real.log (y.natAbs : ℝ) ≤
              Real.log M / 2 + (F.natDegree : ℝ) / 2 * Real.log (x.natAbs : ℝ) := by nlinarith
          dsimp only [C_top]; nlinarith
        · -- `d ≥ 2, k ≥ 3`: `d - 1 - 1/12 - d/3 = (2d/3 - 13/12) ≥ 4/3 - 13/12 = 3/12 ≥ 1/12`
          have hd_r : (2 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hd2
          have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
          have hlogy_nn : 0 ≤ Real.log (y.natAbs : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hy_pos)
          have hy_third : Real.log (y.natAbs : ℝ) ≤
              Real.log M / 3 + (F.natDegree : ℝ) / 3 * Real.log (x.natAbs : ℝ) := by nlinarith
          dsimp only [C_top]; nlinarith
      have hx_r_pos : (0 : ℝ) < (x.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hx0
      have hx_exp : (x.natAbs : ℝ) ≤ Real.exp C_top := by
        rw [← Real.exp_log hx_r_pos]
        exact Real.exp_le_exp.mpr hlogx_le
      have hx_ceil : (x.natAbs : ℝ) ≤ (BX : ℝ) := hx_exp.trans (Nat.le_ceil _)
      exact_mod_cast hx_ceil
    have hFn_le_BY : (F.eval x).natAbs ≤ BY := by
      by_cases hx0 : x = 0
      · subst hx0; dsimp only [BY]; omega
      · have h2 := hM x hx0
        have h3 : ((F.eval x).natAbs : ℝ) ≤ M * ((max BX 1 : ℕ) : ℝ) ^ F.natDegree := by
          refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
          exact pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast hx_le.trans (le_max_left BX 1)) _
        have h4 : (F.eval x).natAbs ≤ Nat.ceil (M * ((max BX 1 : ℕ) : ℝ) ^ F.natDegree) := by
          exact_mod_cast h3.trans (Nat.le_ceil _)
        dsimp only [BY]; omega
    have hfac : (F.eval x).natAbs = A.natAbs * y.natAbs ^ k := by
      rw [heq, Int.natAbs_mul, Int.natAbs_pow]
    have hy_le : y.natAbs ≤ BY := by
      have h1 : y.natAbs ≤ y.natAbs ^ k := Nat.le_self_pow (by omega) y.natAbs
      have h2 : y.natAbs ^ k ≤ A.natAbs * y.natAbs ^ k := Nat.le_mul_of_pos_left _ hA_pos
      omega
    have hk_le : k ≤ BY := by
      have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      have h2 : 2 ^ k ≤ y.natAbs ^ k := Nat.pow_le_pow_left hy2 k
      have h3 : y.natAbs ^ k ≤ A.natAbs * y.natAbs ^ k := Nat.le_mul_of_pos_left _ hA_pos
      omega
    have hx_mem : x ∈ Set.Icc (-(BX : ℤ)) (BX : ℤ) := ⟨by omega, by omega⟩
    have hy_mem : y ∈ Set.Icc (-(BY : ℤ)) (BY : ℤ) := ⟨by omega, by omega⟩
    exact ⟨hx_mem, hy_mem, hk_le⟩

/-! ### 5. Stewart linear GPF & uniform exponential `k`-free core for `a^n ± b^n` (Theorem 7) -/

private lemma exp_diff_abc_radical_bound {a b : ℕ} (hb : 1 ≤ b) (hba : b < a) (hcop : a.Coprime b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      (a : ℝ) ^ n ≤ K * ((a * b : ℝ) * (intRad ((a ^ n - b ^ n : ℕ) : ℤ) : ℝ)) ^ (1 + δ) ∧
      (a : ℝ) ^ n ≤ K * ((a * b : ℝ) * (intRad ((a ^ n + b ^ n : ℕ) : ℤ) : ℝ)) ^ (1 + δ) := by
  obtain ⟨K0, hK0⟩ := Theorems.abc hδ
  let K : ℝ := max K0 1
  refine ⟨K, le_max_right K0 1, fun n hn => ?_⟩
  have ha_pos : 0 < a := by omega
  have hbn_lt_an : b ^ n < a ^ n := Nat.pow_lt_pow_left hba (by omega)
  have hcop_pow : (a ^ n).Coprime (b ^ n) := hcop.pow n n
  have hrad_helper : ∀ D : ℕ, 0 < D → radical (a ^ n * b ^ n * D) ≤ a * b * intRad (D : ℤ) := by
    intro D hD
    let rD : ℕ := intRad (D : ℤ)
    have hrD_pos : 0 < rD := intRad_pos (D : ℤ)
    let M : ℕ := a * b * rD
    have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos ha_pos (by omega)) hrD_pos
    let e : ℕ := n + D + 1
    have he_ne : e ≠ 0 := by omega
    have h1 : a ^ n ∣ a ^ e := pow_dvd_pow a (by omega)
    have h2 : b ^ n ∣ b ^ e := pow_dvd_pow b (by omega)
    have h3 : D ∣ rD ^ e := by
      have hd := natAbs_dvd_intRad_pow (z := (D : ℤ)) (by omega)
      rw [Int.natAbs_natCast] at hd
      exact hd.trans (pow_dvd_pow rD (by omega))
    have hmul := mul_dvd_mul (mul_dvd_mul h1 h2) h3
    have hMe : a ^ e * b ^ e * rD ^ e = M ^ e := by
      dsimp only [M]; rw [← mul_pow, ← mul_pow]
    rw [hMe] at hmul
    have hr := radical_dvd_radical hmul (pow_ne_zero e hM_pos.ne')
    rw [radical_pow M he_ne] at hr
    exact Nat.le_of_dvd hM_pos (hr.trans radical_dvd_self)
  have hK0_le : K0 ≤ K := le_max_left K0 1
  have hK_nn : 0 ≤ K := by linarith [le_max_right K0 1]
  have h1δ_nn : 0 ≤ 1 + δ := by linarith
  constructor
  · -- Difference: `b^n + (a^n - b^n) = a^n`
    let D : ℕ := a ^ n - b ^ n
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have hsum : b ^ n + D = a ^ n := Nat.add_sub_of_le hbn_lt_an.le
    have hcop_sub : (b ^ n).Coprime D := by
      have h1 : (b ^ n).Coprime (b ^ n + D) := hsum ▸ hcop_pow.symm
      exact Nat.coprime_self_add_right.mp h1
    have habc := hK0 (b ^ n) D (a ^ n) (pow_pos (by omega) n) hD_pos hcop_sub hsum
    have hprod_eq : b ^ n * D * a ^ n = a ^ n * b ^ n * D := by ring
    rw [hprod_eq] at habc
    let radN : ℕ := radical (a ^ n * b ^ n * D)
    have hrad_le : (radN : ℝ) ≤ (a * b : ℝ) * (intRad (D : ℤ) : ℝ) := by
      exact_mod_cast hrad_helper D hD_pos
    calc (a : ℝ) ^ n = ((a ^ n : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ K0 * (radN : ℝ) ^ (1 + δ) := habc
      _ ≤ K * (radN : ℝ) ^ (1 + δ) :=
          mul_le_mul_of_nonneg_right hK0_le (Real.rpow_nonneg (Nat.cast_nonneg radN) _)
      _ ≤ K * ((a * b : ℝ) * (intRad (D : ℤ) : ℝ)) ^ (1 + δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg radN) hrad_le h1δ_nn) hK_nn
  · -- Sum: `a^n + b^n = a^n + b^n`
    let D : ℕ := a ^ n + b ^ n
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have habc := hK0 (a ^ n) (b ^ n) D (pow_pos ha_pos n) (pow_pos (by omega) n) hcop_pow rfl
    let radN : ℕ := radical (a ^ n * b ^ n * D)
    have hrad_le : (radN : ℝ) ≤ (a * b : ℝ) * (intRad (D : ℤ) : ℝ) := by
      exact_mod_cast hrad_helper D hD_pos
    have han_le : ((a ^ n : ℕ) : ℝ) ≤ (D : ℝ) := by
      have : a ^ n ≤ D := by dsimp only [D]; omega
      exact_mod_cast this
    calc (a : ℝ) ^ n = ((a ^ n : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (D : ℝ) := han_le
      _ ≤ K0 * (radN : ℝ) ^ (1 + δ) := habc
      _ ≤ K * (radN : ℝ) ^ (1 + δ) :=
          mul_le_mul_of_nonneg_right hK0_le (Real.rpow_nonneg (Nat.cast_nonneg radN) _)
      _ ≤ K * ((a * b : ℝ) * (intRad (D : ℤ) : ℝ)) ^ (1 + δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg radN) hrad_le h1δ_nn) hK_nn

private lemma exp_diff_gpf_part {a b : ℕ} (hb : 1 ≤ b) (hba : b < a) (hcop : a.Coprime b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (Real.log (a : ℝ) / Real.log 4 - ε) * (n : ℝ) - C ≤ (maxPrimeFac (a ^ n - b ^ n) : ℝ) ∧
      (Real.log (a : ℝ) / Real.log 4 - ε) * (n : ℝ) - C ≤ (maxPrimeFac (a ^ n + b ^ n) : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let δ : ℝ := min 1 (ε * Real.log 4 / Real.log (a : ℝ))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨K, hK1, hK⟩ := exp_diff_abc_radical_bound hb hba hcop hδ_pos
  let C : ℝ := (Real.log K + (1 + δ) * Real.log (a * b : ℝ)) / ((1 + δ) * Real.log 4)
  refine ⟨C, fun n hn => ?_⟩
  have hstep : ∀ D : ℕ,
      (a : ℝ) ^ n ≤ K * ((a * b : ℝ) * (intRad (D : ℤ) : ℝ)) ^ (1 + δ) →
      (Real.log (a : ℝ) / Real.log 4 - ε) * (n : ℝ) - C ≤ (maxPrimeFac D : ℝ) := by
    intro D hD
    have hrD_pos : (0 : ℝ) < (intRad (D : ℤ) : ℝ) := by exact_mod_cast intRad_pos (D : ℤ)
    have hlog := Real.log_le_log (pow_pos ha_pos n) hD
    rw [Real.log_pow, Real.log_mul (by linarith) (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity), Real.log_mul (mul_pos ha_pos hb_pos).ne' hrD_pos.ne'] at hlog
    have hgpf := log_intRad_le_maxPrimeFac_mul_log_four (D : ℤ)
    rw [Int.natAbs_natCast] at hgpf
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hcomb : (n : ℝ) * Real.log (a : ℝ) - (Real.log K + (1 + δ) * Real.log (a * b : ℝ)) ≤
        (1 + δ) * Real.log 4 * (maxPrimeFac D : ℝ) := by
      have := mul_le_mul_of_nonneg_left hgpf h1δ_pos.le
      linarith
    have hdiv := (div_le_iff₀ (mul_pos h1δ_pos hlog4_pos)).mpr (by linarith :
      (n : ℝ) * Real.log (a : ℝ) - (Real.log K + (1 + δ) * Real.log (a * b : ℝ)) ≤
      (maxPrimeFac D : ℝ) * ((1 + δ) * Real.log 4))
    have hslope : Real.log (a : ℝ) / Real.log 4 - ε ≤
        Real.log (a : ℝ) / ((1 + δ) * Real.log 4) := by
      have hδ_le : δ ≤ ε * Real.log 4 / Real.log (a : ℝ) := min_le_right _ _
      have h1 : δ * Real.log (a : ℝ) ≤ ε * Real.log 4 := (le_div_iff₀ hloga_pos).mp hδ_le
      have h2 : (Real.log (a : ℝ) / Real.log 4 - ε) * ((1 + δ) * Real.log 4) ≤
          Real.log (a : ℝ) := by
        have hexp : (Real.log (a : ℝ) / Real.log 4 - ε) * ((1 + δ) * Real.log 4) =
            Real.log (a : ℝ) + δ * Real.log (a : ℝ) - ε * Real.log 4 - δ * ε * Real.log 4 := by
          field_simp [hlog4_pos.ne']; ring
        rw [hexp]
        have hnn : 0 ≤ δ * ε * Real.log 4 := by positivity
        linarith
      exact (le_div_iff₀ (mul_pos h1δ_pos hlog4_pos)).mpr h2
    have hL_split : ((n : ℝ) * Real.log (a : ℝ) -
        (Real.log K + (1 + δ) * Real.log (a * b : ℝ))) / ((1 + δ) * Real.log 4) =
        Real.log (a : ℝ) / ((1 + δ) * Real.log 4) * (n : ℝ) - C := by
      dsimp only [C]; field_simp [h1δ_pos.ne', hlog4_pos.ne']
    rw [hL_split] at hdiv
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmul := mul_le_mul_of_nonneg_right hslope hn_nn
    linarith
  exact ⟨hstep _ (hK n hn).1, hstep _ (hK n hn).2⟩

private lemma exp_diff_core_part {a b : ℕ} (hb : 1 ≤ b) (hba : b < a) (hcop : a.Coprime b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n k s y : ℕ), 1 ≤ n → 2 ≤ k →
      (a ^ n - b ^ n = s * y ^ k ∨ a ^ n + b ^ n = s * y ^ k) →
        c * (a : ℝ) ^ ((1 - ε) * (n : ℝ)) ≤ (s : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ_le_eps : 2 * δ ≤ ε := by linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
  obtain ⟨K, hK1, hK⟩ := exp_diff_abc_radical_bound hb hba hcop hδ_pos
  let C0 : ℝ := Real.log K + (1 + δ) * Real.log (a * b : ℝ) + (1 + δ) * Real.log 2
  have hC0_nn : 0 ≤ C0 := by
    have h1 : 0 ≤ Real.log K := Real.log_nonneg hK1
    have h2 : 0 ≤ Real.log (a * b : ℝ) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (a * b : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ a * b)
      exact this)
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [C0]; nlinarith
  refine ⟨Real.exp (-(2 * C0)), Real.exp_pos _, fun n k s y hn hk hcase => ?_⟩
  have hbn_lt_an : b ^ n < a ^ n := Nat.pow_lt_pow_left hba (by omega)
  have hcore_step : ∀ D : ℕ, 0 < D → D ≤ 2 * a ^ n → D = s * y ^ k →
      (a : ℝ) ^ n ≤ K * ((a * b : ℝ) * (intRad (D : ℤ) : ℝ)) ^ (1 + δ) →
      Real.exp (-(2 * C0)) * (a : ℝ) ^ ((1 - ε) * (n : ℝ)) ≤ (s : ℝ) := by
    intro D hD_pos hD_le hfac hD_abc
    have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hfac; omega
    have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_pow (by omega : k ≠ 0), mul_zero] at hfac; omega
    have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hy_r_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
    have hrD_pos : (0 : ℝ) < (intRad (D : ℤ) : ℝ) := by exact_mod_cast intRad_pos (D : ℤ)
    have hlog_abc := Real.log_le_log (pow_pos ha_pos n) hD_abc
    rw [Real.log_pow, Real.log_mul (by linarith) (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity), Real.log_mul (mul_pos ha_pos hb_pos).ne' hrD_pos.ne']
      at hlog_abc
    have hrad_le : intRad (D : ℤ) ≤ s * y := hfac ▸ intRad_mul_pow_le (k := k) hs_pos hy_pos
    have hlog_rad : Real.log (intRad (D : ℤ) : ℝ) ≤ Real.log (s : ℝ) + Real.log (y : ℝ) := by
      calc Real.log (intRad (D : ℤ) : ℝ)
          ≤ Real.log ((s : ℝ) * (y : ℝ)) := Real.log_le_log hrD_pos (by exact_mod_cast hrad_le)
        _ = Real.log (s : ℝ) + Real.log (y : ℝ) := Real.log_mul hs_r_pos.ne' hy_r_pos.ne'
    have hlog_fac : Real.log (s : ℝ) + (k : ℝ) * Real.log (y : ℝ) ≤
        Real.log 2 + (n : ℝ) * Real.log (a : ℝ) := by
      have h1 : (s : ℝ) * (y : ℝ) ^ k ≤ 2 * (a : ℝ) ^ n := by
        have : s * y ^ k ≤ 2 * a ^ n := hfac ▸ hD_le
        exact_mod_cast this
      have hlog := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hs_r_pos.ne' (pow_pos hy_r_pos k).ne', Real.log_pow,
        Real.log_mul (by norm_num) (pow_pos ha_pos n).ne', Real.log_pow] at hlog
      exact hlog
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hlog_y : Real.log (y : ℝ) ≤
        (Real.log 2 + (n : ℝ) * Real.log (a : ℝ) - Real.log (s : ℝ)) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; linarith
    have hcomb : (1 - (1 + δ) / (k : ℝ)) * ((n : ℝ) * Real.log (a : ℝ)) - C0 ≤
        (1 + δ) * (((k : ℝ) - 1) / (k : ℝ)) * Real.log (s : ℝ) := by
      have hrad_sub : Real.log (intRad (D : ℤ) : ℝ) ≤
          (((k : ℝ) - 1) / (k : ℝ)) * Real.log (s : ℝ) +
          Real.log 2 / (k : ℝ) + (n : ℝ) * Real.log (a : ℝ) / (k : ℝ) := by
        have hEq : Real.log (s : ℝ) +
            (Real.log 2 + (n : ℝ) * Real.log (a : ℝ) - Real.log (s : ℝ)) / (k : ℝ) =
            (((k : ℝ) - 1) / (k : ℝ)) * Real.log (s : ℝ) +
            Real.log 2 / (k : ℝ) + (n : ℝ) * Real.log (a : ℝ) / (k : ℝ) := by
          field_simp [hk_pos.ne']; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hrad_sub h1δ_pos.le
      have hexp1 : (1 + δ) * ((((k : ℝ) - 1) / (k : ℝ)) * Real.log (s : ℝ) +
          Real.log 2 / (k : ℝ) + (n : ℝ) * Real.log (a : ℝ) / (k : ℝ)) =
          (1 + δ) * (((k : ℝ) - 1) / (k : ℝ)) * Real.log (s : ℝ) +
          (1 + δ) * (Real.log 2 / (k : ℝ)) +
          (1 + δ) / (k : ℝ) * ((n : ℝ) * Real.log (a : ℝ)) := by ring
      rw [hexp1] at hmul
      have hlog2_k : Real.log 2 / (k : ℝ) ≤ Real.log 2 :=
        div_le_self (Real.log_nonneg (by norm_num)) (by linarith)
      have hmul2 : (1 + δ) * (Real.log 2 / (k : ℝ)) ≤ (1 + δ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_k h1δ_pos.le
      have hsub_na : (1 - (1 + δ) / (k : ℝ)) * ((n : ℝ) * Real.log (a : ℝ)) =
          (n : ℝ) * Real.log (a : ℝ) - (1 + δ) / (k : ℝ) * ((n : ℝ) * Real.log (a : ℝ)) := by ring
      dsimp only [C0]
      linarith
    let denom : ℝ := (1 + δ) * (((k : ℝ) - 1) / (k : ℝ))
    have hdenom_ge : (1 : ℝ) / 2 ≤ denom := by
      have h1 : (1 : ℝ) / 2 ≤ ((k : ℝ) - 1) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hk_pos]; linarith
      dsimp only [denom]; nlinarith
    have hdenom_pos : 0 < denom := by linarith
    have hslope : (1 - ε) * denom ≤ 1 - (1 + δ) / (k : ℝ) := by
      have hnum : (1 - 2 * δ) * (1 + δ) ≤ 1 - δ := by nlinarith
      have h1 : (1 - ε) * (1 + δ) ≤ 1 - δ := by nlinarith
      have h2 : (1 - ε) * denom ≤ (1 - δ) * (((k : ℝ) - 1) / (k : ℝ)) := by
        dsimp only [denom]
        have hkk : 0 ≤ ((k : ℝ) - 1) / (k : ℝ) := by
          have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
          positivity
        have := mul_le_mul_of_nonneg_right h1 hkk
        linarith
      have h3 : (1 - δ) * (((k : ℝ) - 1) / (k : ℝ)) ≤ 1 - (1 + δ) / (k : ℝ) := by
        have hdiff : 1 - (1 + δ) / (k : ℝ) - (1 - δ) * (((k : ℝ) - 1) / (k : ℝ)) =
            δ * ((k : ℝ) - 2) / (k : ℝ) := by field_simp [hk_pos.ne']; ring
        have hnn : 0 ≤ δ * ((k : ℝ) - 2) / (k : ℝ) := by
          have : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
          positivity
        linarith
      exact h2.trans h3
    have hlog_s : (1 - ε) * ((n : ℝ) * Real.log (a : ℝ)) - 2 * C0 ≤ Real.log (s : ℝ) := by
      have hdiv := (div_le_iff₀ hdenom_pos).mpr (by linarith :
        (1 - (1 + δ) / (k : ℝ)) * ((n : ℝ) * Real.log (a : ℝ)) - C0 ≤ Real.log (s : ℝ) * denom)
      have hC_le : C0 / denom ≤ 2 * C0 := by
        rw [div_le_iff₀ hdenom_pos]; nlinarith
      have hslope_div : 1 - ε ≤ (1 - (1 + δ) / (k : ℝ)) / denom :=
        (le_div_iff₀ hdenom_pos).mpr hslope
      have hna_nn : 0 ≤ (n : ℝ) * Real.log (a : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hslope_div hna_nn
      have hsplit : ((1 - (1 + δ) / (k : ℝ)) * ((n : ℝ) * Real.log (a : ℝ)) - C0) / denom =
          (1 - (1 + δ) / (k : ℝ)) / denom * ((n : ℝ) * Real.log (a : ℝ)) - C0 / denom := by
        field_simp [hdenom_pos.ne']
      rw [hsplit] at hdiv
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_s
    have hrhs_eq : Real.exp ((1 - ε) * ((n : ℝ) * Real.log (a : ℝ)) - 2 * C0) =
        Real.exp (-(2 * C0)) * (a : ℝ) ^ ((1 - ε) * (n : ℝ)) := by
      rw [sub_eq_add_neg, add_comm, Real.exp_add, Real.rpow_def_of_pos ha_pos]
      congr 2; ring
    rw [hrhs_eq, Real.exp_log hs_r_pos] at hexp
    exact hexp
  rcases hcase with hsub | hadd
  · exact hcore_step (a ^ n - b ^ n) (by omega) (by omega) hsub (hK n hn).1
  · exact hcore_step (a ^ n + b ^ n) (by positivity) (by omega) hadd (hK n hn).2

/-- **Theorem 7**: Stewart sharp linear greatest prime factor lower bound AND uniform
exponential `k`-free core growth for `a ^ n ± b ^ n`. -/
theorem unconditional_exponential_diff_gpf_and_core : ExponentialDiffGPFAndCoreStmt :=
  fun _ _ hb hba hcop _ hε =>
    ⟨exp_diff_gpf_part hb hba hcop hε, exp_diff_core_part hb hba hcop hε⟩

end M11
