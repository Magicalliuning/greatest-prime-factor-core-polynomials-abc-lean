import Mathlib
import Theorems.Vojta
import Theorems.Bridge.ProjectiveLine
import Theorems.Bridge.ProjectiveLineHeights
import Lib.NumberField.Place.LogBound

/-!
# Unconditional Radical Lower Bound for Integer Polynomial Values via `Theorems.vojta_truncated`

Applies `Theorems.vojta_truncated` (`lsernau/abc-lean`) on `ℙ¹_ℚ` to the reduced divisor
`D = [F = 0] + [∞]` (of degree `deg F + 1`) to prove `M11.vojta_radical_lower_bound`:
for any `F ∈ ℤ[X]` squarefree over `ℚ` of degree `m ≥ 2` and any `ε > 0`, there exists `C : ℝ`
such that for every `t : ℕ` with `1 ≤ t` and `F.eval (t : ℤ) ≠ 0`,
```
  (m - 1 - ε) * log t - C ≤ log (intRad (F.eval t)).
```
-/

open scoped BigOperators
open AlgebraicGeometry Filter Height IsDedekindDomain IsLocalRing Module NumberField
open Polynomial Real SmoothProperVariety TopologicalSpace Theorems Theorems.Bridge
open FunctionField (partials)

noncomputable section

namespace M11

/-- Coprime squarefree polynomials in `ℚ[X]` have squarefree product. -/
lemma squarefree_mul_of_coprime {p q : Polynomial ℚ}
    (hcop : IsCoprime p q) (hp : Squarefree p) (hq : Squarefree q) : Squarefree (p * q) := by
  intro r hr
  by_contra hnu
  have hr0 : r ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_dvd_iff] at hr
    rcases mul_eq_zero.mp hr with h | h
    · exact hp.ne_zero h
    · exact hq.ne_zero h
  obtain ⟨p₀, hp₀_irr, hp₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr0
  have hp₀_prime : Prime p₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp₀_irr
  have hp₀2_dvd : p₀ * p₀ ∣ p * q := (mul_dvd_mul hp₀_dvd hp₀_dvd).trans hr
  have hp₀_dvd_pq : p₀ ∣ p * q := dvd_trans (dvd_mul_right p₀ p₀) hp₀2_dvd
  rcases hp₀_prime.dvd_or_dvd hp₀_dvd_pq with hp₀p | hp₀q
  · have hp₀_ndvd_q : ¬ p₀ ∣ q := fun hp₀q => by
      obtain ⟨u, v, huv⟩ := hcop
      have h1 : p₀ ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right hp₀p u) (dvd_mul_of_dvd_right hp₀q v)
      exact hp₀_irr.not_isUnit (isUnit_of_dvd_one h1)
    have hcop_p₀q : IsCoprime (p₀ * p₀) q := by
      have h1 : IsCoprime p₀ q := hp₀_irr.coprime_iff_not_dvd.mpr hp₀_ndvd_q
      exact h1.mul_left h1
    exact hp₀_irr.not_isUnit (hp p₀ (hcop_p₀q.dvd_of_dvd_mul_right hp₀2_dvd))
  · have hp₀_ndvd_p : ¬ p₀ ∣ p := fun hp₀p => by
      obtain ⟨u, v, huv⟩ := hcop
      have h1 : p₀ ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right hp₀p u) (dvd_mul_of_dvd_right hp₀q v)
      exact hp₀_irr.not_isUnit (isUnit_of_dvd_one h1)
    have hcop_p₀p : IsCoprime (p₀ * p₀) p := by
      have h1 : IsCoprime p₀ p := hp₀_irr.coprime_iff_not_dvd.mpr hp₀_ndvd_p
      exact h1.mul_left h1
    exact hp₀_irr.not_isUnit (hq p₀ (hcop_p₀p.dvd_of_dvd_mul_left hp₀2_dvd))

/-- Radical of an integer `z`: the product of all distinct prime divisors of `|z|`. -/
def intRad (z : ℤ) : ℕ := ∏ p ∈ z.natAbs.primeFactors, p

lemma intRad_pos (z : ℤ) : 0 < intRad z :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma natAbs_dvd_intRad_pow {z : ℤ} (hz : z ≠ 0) : z.natAbs ∣ (intRad z) ^ z.natAbs := by
  have hne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hlist : ∀ l : List ℕ, (∀ p ∈ l, p ∈ z.natAbs.primeFactors) →
      l.prod ∣ (intRad z) ^ l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.prod_cons, List.length_cons, pow_succ']
      exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (hl a List.mem_cons_self))
        (ih fun p hp => hl p (List.mem_cons_of_mem a hp))
  have hlen : z.natAbs.primeFactorsList.length ≤ z.natAbs := by
    have hpow : 2 ^ z.natAbs.primeFactorsList.length ≤ z.natAbs := by
      have h1 : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (hl a List.mem_cons_self)
            (ih fun p hp => hl p (List.mem_cons_of_mem a hp))
      calc 2 ^ z.natAbs.primeFactorsList.length
          ≤ z.natAbs.primeFactorsList.prod :=
            h1 _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
        _ = z.natAbs := Nat.prod_primeFactorsList hne
    exact le_trans (Nat.lt_two_pow_self.le) hpow
  have hstep1 : z.natAbs.primeFactorsList.prod ∣ (intRad z) ^ z.natAbs.primeFactorsList.length :=
    hlist z.natAbs.primeFactorsList fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,
        Nat.dvd_of_mem_primeFactorsList hp, hne⟩
  rw [Nat.prod_primeFactorsList hne] at hstep1
  exact hstep1.trans (pow_dvd_pow (intRad z) hlen)

lemma intRad_mul_le (a b : ℤ) : intRad (a * b) ≤ intRad a * intRad b := by
  have h0 : intRad 0 = 1 := by simp [intRad]
  by_cases ha : a = 0
  · subst ha; rw [zero_mul, h0, one_mul]; exact Nat.succ_le_of_lt (intRad_pos b)
  by_cases hb : b = 0
  · subst hb; rw [mul_zero, h0, mul_one]; exact Nat.succ_le_of_lt (intRad_pos a)
  unfold intRad
  rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)]
  calc ∏ p ∈ a.natAbs.primeFactors ∪ b.natAbs.primeFactors, p
      ≤ (∏ p ∈ a.natAbs.primeFactors, p) * (∏ p ∈ b.natAbs.primeFactors, p) := by
        rw [← Finset.prod_union_inter]
        exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

private lemma aeval_t_ne_zero {k : Type} [Field k] {V : SmoothProperVariety k} (L : LineCharts V)
    {p : Polynomial k} (hp : p ≠ 0) : Polynomial.aeval L.t p ≠ 0 :=
  fun h => L.transcendental ⟨p, hp, h⟩

/-- The divisor `D_p = div(p(t)) + (deg p + 1) ∞` on `ℙ¹_k`, always including `[∞]` with multiplicity `1`. -/
private def polyInfDivisor {k : Type} [Field k] {V : SmoothProperVariety k} (L : LineCharts V)
    (p : Polynomial k) (hp : p ≠ 0) : V.Divisor :=
  L.divisor (Polynomial.aeval L.t p) (aeval_t_ne_zero L hp) ((p.natDegree + 1 : ℕ) : ℤ)

private lemma derivation_aeval_eq_derivative {k : Type*} [CommRing k] {A : Type*} [CommRing A]
    [Algebra k A] (δ : Derivation k A A) {a : A} (ha : δ a = 1) (q : Polynomial k) :
    δ (Polynomial.aeval a q) = Polynomial.aeval a q.derivative := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, Polynomial.derivative_add, map_add, ihp, ihq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    rw [← Algebra.smul_def, δ.map_smul, δ.leibniz_pow, ha, smul_eq_mul, mul_one, Algebra.smul_def]
    simp [Algebra.smul_def, mul_comm, mul_left_comm, mul_assoc]

private lemma aeval_div_pow_eq_aeval_reverse {k : Type*} [Field k] {K : Type*} [Field K]
    [Algebra k K] (p : Polynomial k) {t : K} (ht : t ≠ 0) :
    Polynomial.aeval t p / t ^ p.natDegree = Polynomial.aeval t⁻¹ p.reverse := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range' (n := p.natDegree + 1)
    (Nat.lt_succ_of_le (by rw [Polynomial.reverse]; simpa using Polynomial.natDegree_reflect_le (N := p.natDegree) (p := p)))]
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun i _ => p.natDegree - i)
    (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h => by
      have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
    (fun j hj => ⟨p.natDegree - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun i hi => ?_)
  have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hrev : p.reverse.coeff (p.natDegree - i) = p.coeff i := by
    have h := Polynomial.coeff_reverse p (p.natDegree - i)
    rw [revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hi_le] at h
    exact h
  rw [hrev, Algebra.smul_def, Algebra.smul_def, inv_pow, mul_div_assoc]
  congr 1
  rw [div_eq_mul_inv, ← zpow_natCast t i, ← zpow_natCast t p.natDegree, ← zpow_neg,
    ← zpow_add₀ ht, ← zpow_natCast t (p.natDegree - i), ← zpow_neg]
  congr 1; omega

private theorem isNormalCrossings_polyInfDivisor {k : Type} [Field k] [CharZero k]
    {V : SmoothProperVariety k} (L : LineCharts V)
    {p : Polynomial k} (hsqf : Squarefree p) :
    (polyInfDivisor L p hsqf.ne_zero).IsNormalCrossings := by
  have hp : p ≠ 0 := hsqf.ne_zero
  intro x _
  let i : Fin V.dim := ⟨0, L.dim_eq ▸ one_pos⟩
  let ι : V.X.presheaf.stalk x ≃+* localRing x := stalkEquivLocalRing x
  have hnoeth := isNoetherianRing_of_ringEquiv _ ι
  let 𝔪 := maximalIdeal (localRing x)
  by_cases hx : x ∈ L.U.1
  · rw [polyInfDivisor, L.eqn_of_mem hx]
    have hz := isLocalCoordinates_localRing_const L.coordinates hx
    let a : localRing x := ⟨L.t, L.mem_iff.1 hx⟩
    let h : localRing x := Polynomial.aeval a p
    have hval : algebraMap (V.X.presheaf.stalk x) V.K (ι.symm h) = Polynomial.aeval L.t p := by
      have h1 : (h : V.K) = Polynomial.aeval L.t p := by
        change (localRing x).val (Polynomial.aeval a p) = _
        rw [← Polynomial.aeval_algHom_apply]
        rfl
      exact (congrArg Subtype.val (ι.apply_symm_apply h)).trans h1
    refine ⟨ι.symm h, hval, ?_⟩
    suffices HasNormalCrossings h from this.map ι.symm Associated.rfl
    refine hasNormalCrossings_of_notMem_sq fun mem_sq => ?_
    let δ : Derivation k (localRing x) (localRing x) :=
      (partials k (fun _ : Fin V.dim => L.t) i).restrictSubalgebra (localRing x) fun _ => hz.partials_mem i
    have hδa : δ a = 1 := Subtype.ext ((hz.basis.1.partials_apply i i).trans (ite_eq_left rfl))
    have hδh : δ h = Polynomial.aeval a p.derivative := derivation_aeval_eq_derivative δ hδa p
    have hder_mem : Polynomial.aeval a p.derivative ∈ 𝔪 := by
      simpa only [hδh, pow_one] using δ.apply_mem_pow 𝔪 1 mem_sq
    have hsep : p.Separable := (PerfectField.separable_iff_squarefree (g := p)).2 hsqf
    obtain ⟨u, v, huv⟩ := hsep
    have h1 : (1 : localRing x) =
        Polynomial.aeval a u * h + Polynomial.aeval a v * Polynomial.aeval a p.derivative := by
      have := congrArg (Polynomial.aeval a) huv
      simpa [h, map_add, map_mul, map_one] using this.symm
    exact 𝔪.one_notMem <| h1 ▸
      add_mem (𝔪.mul_mem_left _ (Ideal.pow_le_self two_ne_zero mem_sq))
        (𝔪.mul_mem_left _ hder_mem)
  · rw [polyInfDivisor, L.eqn_of_notMem hx]
    have hx' : x ∈ L.U'.1 := L.covers hx
    have hz' := isLocalCoordinates_localRing_const L.coordinates' hx'
    let s : localRing x := ⟨L.t⁻¹, L.mem_iff'.1 hx'⟩
    have hs_mem : s ∈ 𝔪 := by
      rw [mem_maximalIdeal]
      intro hunit
      apply hx
      rw [L.mem_iff]
      have hinv : IsUnitIn (localRing x) L.t⁻¹ := isUnitIn_iff_isUnit.2 hunit
      simpa using hinv.inv_mem
    let rev : localRing x := Polynomial.aeval s p.reverse
    have hrev_unit : IsUnit rev := by
      by_contra hnu
      have hrev_mem : rev ∈ 𝔪 := (mem_maximalIdeal rev).2 hnu
      have hsplit : p.reverse = Polynomial.C p.leadingCoeff + Polynomial.X * p.reverse.divX := by
        have h := Polynomial.divX_mul_X_add p.reverse
        rw [Polynomial.coeff_zero_reverse] at h
        rw [mul_comm]; linear_combination -h
      have hrev_eq : rev = algebraMap k (localRing x) p.leadingCoeff + s * Polynomial.aeval s p.reverse.divX := by
        dsimp only [rev]
        conv_lhs => rw [hsplit]
        simp [map_add, map_mul]
      have hlc_mem : algebraMap k (localRing x) p.leadingCoeff ∈ 𝔪 := by
        have h1 : algebraMap k (localRing x) p.leadingCoeff = rev - s * Polynomial.aeval s p.reverse.divX := by
          linear_combination -hrev_eq
        rw [h1]
        exact sub_mem hrev_mem (𝔪.mul_mem_right _ hs_mem)
      have hlc_unit : IsUnit (algebraMap k (localRing x) p.leadingCoeff) :=
        (Polynomial.leadingCoeff_ne_zero.mpr hp).isUnit.map (algebraMap k (localRing x))
      exact (mem_maximalIdeal _).1 hlc_mem hlc_unit
    let h : localRing x := s * rev
    have hval : algebraMap (V.X.presheaf.stalk x) V.K (ι.symm h) =
        Polynomial.aeval L.t p / L.t ^ ((p.natDegree + 1 : ℕ) : ℤ) := by
      rw [zpow_natCast, pow_succ, ← div_div, aeval_div_pow_eq_aeval_reverse p L.t_ne_zero,
        div_eq_inv_mul]
      have h1 : (h : V.K) = L.t⁻¹ * Polynomial.aeval L.t⁻¹ p.reverse := by
        change (localRing x).val (s * Polynomial.aeval s p.reverse) = _
        rw [map_mul, ← Polynomial.aeval_algHom_apply]; rfl
      exact (congrArg Subtype.val (ι.apply_symm_apply h)).trans h1
    refine ⟨ι.symm h, hval, ?_⟩
    suffices HasNormalCrossings h from this.map ι.symm Associated.rfl
    refine hasNormalCrossings_of_notMem_sq fun mem_sq => ?_
    have hs_sq : s ∈ 𝔪 ^ 2 := by
      obtain ⟨u, hu⟩ := hrev_unit
      have h1 : s = h * (u⁻¹ : (localRing x)ˣ) := by
        dsimp only [h]; rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [h1]
      exact (𝔪 ^ 2).mul_mem_right _ mem_sq
    let δ : Derivation k (localRing x) (localRing x) :=
      (partials k (fun _ : Fin V.dim => L.t⁻¹) i).restrictSubalgebra (localRing x) fun _ => hz'.partials_mem i
    have hδs : δ s = 1 := Subtype.ext ((hz'.basis.1.partials_apply i i).trans (ite_eq_left rfl))
    have h1_mem : (1 : localRing x) ∈ 𝔪 := by
      simpa only [hδs, pow_one] using δ.apply_mem_pow 𝔪 1 hs_sq
    exact 𝔪.one_notMem h1_mem

private lemma abs_finite_natCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    (Place.finite v).abs (n : ℚ) ≤ 1 := by
  have hna := Place.isNonarchimedean_abs_finite v
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (hna _ _).trans (max_le ih (by simp))

/-- **Vojta radical lower bound for integer polynomial values**:
for any `F ∈ ℤ[X]` squarefree over `ℚ` of degree `m ≥ 2` and any `ε > 0`, there exists `C : ℝ`
such that for every `t : ℕ` with `1 ≤ t` and `F.eval (t : ℤ) ≠ 0`,
```
  (m - 1 - ε) * log t - C ≤ log (intRad (F.eval t)).
``` -/
theorem vojta_radical_lower_bound
    (F : Polynomial ℤ) (hsqf : Squarefree (F.map (Int.castRingHom ℚ))) (_hdeg2 : 2 ≤ F.natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → F.eval (t : ℤ) ≠ 0 →
      ((F.natDegree : ℝ) - 1 - ε) * Real.log (t : ℝ) - C ≤
        Real.log (intRad (F.eval (t : ℤ)) : ℝ) := by
  let p : Polynomial ℚ := F.map (Int.castRingHom ℚ)
  have hp_ne : p ≠ 0 := hsqf.ne_zero
  have hp_deg : p.natDegree = F.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int F
  let n : ℕ := p.natDegree + 1
  obtain ⟨V, ⟨L⟩⟩ := exists_lineCharts ℚ
  let Kdiv : V.Divisor := L.infinity (-2)
  let Ddiv : V.Divisor := polyInfDivisor L p hp_ne
  let Adiv : V.Divisor := L.infinity 1
  have hK_can : Kdiv.IsCanonical := ⟨_, L.isDivisorOf_wedge⟩
  have hD_nc : Ddiv.IsNormalCrossings := isNormalCrossings_polyInfDivisor L hsqf
  have hA_big : Adiv.IsBig := L.isBig_infinity
  obtain ⟨Z, hZ_ne, hZ_sup, hVojta⟩ :=
    Theorems.vojta_truncated V hK_can hD_nc hA_big hε 1
  obtain ⟨lK, hlK⟩ := exists_isWeilFunction Kdiv
  obtain ⟨lD, hlD⟩ := exists_isWeilFunction Ddiv
  obtain ⟨lA, hlA⟩ := exists_isWeilFunction Adiv
  obtain ⟨C_V, hCV⟩ := hVojta ∅ lK lD lA hlK hlD hlA
  obtain ⟨CK, hCK⟩ := L.exists_abs_height_sub_le hlK
  obtain ⟨CD, hCD⟩ := L.exists_abs_height_sub_le hlD
  obtain ⟨CA, hCA⟩ := L.exists_abs_height_sub_le hlA
  obtain ⟨ND, hND⟩ := L.exists_abs_normalised_sub_le hlD
  have hZ_bound : ∃ HZ : ℝ, ∀ P : V.Point ℚ,
      P.pt ∈ L.U.1 → P.pt ∈ (Z : Set V.X) → absLogHeight₁ (P.value L.t) ≤ HZ := by
    have hη_not : genericPoint V.X ∉ (Z : Set V.X) := by
      intro hmem
      apply hZ_ne
      ext x
      simp only [Closeds.coe_top, Set.mem_univ, iff_true]
      have hcl : closure {genericPoint V.X} ⊆ (Z : Set V.X) :=
        Z.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmem)
      rw [genericPoint_spec V.X] at hcl
      exact hcl (Set.mem_univ x)
    have hopen : IsOpen ((Z : Set V.X)ᶜ ∩ L.U.1) := Z.isClosed.isOpen_compl.inter L.U.1.isOpen
    have hη_mem : genericPoint V.X ∈ (Z : Set V.X)ᶜ ∩ L.U.1 := ⟨hη_not, L.genericPoint_mem⟩
    obtain ⟨f_sec, hf_sub, hf_mem⟩ := L.U.2.exists_basicOpen_le
      (V := ⟨(Z : Set V.X)ᶜ ∩ L.U.1, hopen⟩) ⟨genericPoint V.X, hη_mem⟩ L.genericPoint_mem
    let fK : V.K := V.X.presheaf.germ L.U.1 (genericPoint V.X) L.genericPoint_mem f_sec
    have hfK_mem : ∀ x ∈ L.U.1, fK ∈ localRing x := fun x hx => germ_mem_localRing hx f_sec
    obtain ⟨g, hg_eq⟩ : ∃ g : Polynomial ℚ, @Polynomial.aeval ℚ V.K _ _ V.algebra L.t g = fK := by
      simpa [Algebra.adjoin_singleton_eq_range_aeval] using (L.coordinates fK).1 hfK_mem
    have hfK_ne : fK ≠ 0 := ((isUnitIn_germ_iff L.genericPoint_mem f_sec).2 hf_mem).ne_zero
    have hg_ne : g ≠ 0 := fun h0 => hfK_ne (by rw [h0, map_zero] at hg_eq; exact hg_eq.symm)
    let S : Finset ℚ := g.roots.toFinset
    refine ⟨if hne : S.Nonempty then S.sup' hne (fun r => absLogHeight₁ r) else 0, fun P hPU hPZ => ?_⟩
    have hnot_basic : P.pt ∉ V.X.basicOpen f_sec := fun hb => (hf_sub hb).1 hPZ
    have hnot_unit : ¬ IsUnitIn (localRing P.pt) fK := fun hu =>
      hnot_basic ((isUnitIn_germ_iff hPU f_sec).1 hu)
    have hval0 : P.value fK = 0 := by
      by_contra hne
      exact hnot_unit ((isUnitIn_iff_value_ne_zero (hfK_mem P.pt hPU)).2 hne)
    rw [← hg_eq, value_aeval (L.mem_iff.1 hPU) g] at hval0
    have hmem : P.value L.t ∈ S := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
      simpa [Polynomial.aeval_def] using hval0
    split_ifs with hne
    · exact Finset.le_sup' (fun r => absLogHeight₁ r) hmem
    · exact absurd ⟨P.value L.t, hmem⟩ hne
  obtain ⟨HZ, hHZ⟩ := hZ_bound
  let C_exc : ℝ := max 0 (((F.natDegree : ℝ) - 1 - ε) * max 0 HZ)
  let C_main : ℝ := CK + CD + ε * CA + C_V + 2 * Real.log ((ND : ℕ) : ℝ)
  refine ⟨max C_exc C_main, fun t ht1 hFt_ne => ?_⟩
  let x : ℚ := (t : ℚ)
  obtain ⟨P, hPU, hPx⟩ := L.exists_value_eq (F := ℚ) x
  have hlogt_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht1)
  have hrad_nn : 0 ≤ Real.log (intRad (F.eval (t : ℤ)) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast intRad_pos (F.eval (t : ℤ)))
  have hheight_x : absLogHeight₁ x = Real.log (t : ℝ) := by
    have h1 := absLogHeight₁_ratCast (K := ℚ) x
    simp only [Rat.cast_id] at h1
    rw [h1]
    have hx_num : x.num = (t : ℤ) := by dsimp only [x]; exact Rat.num_natCast t
    have hx_den : x.den = 1 := by dsimp only [x]; exact Rat.den_natCast t
    rw [hx_num, hx_den, Int.natAbs_natCast, Nat.cast_one,
      max_eq_left (by exact_mod_cast ht1 : (1 : ℝ) ≤ (t : ℝ))]
  by_cases hPZ : P.pt ∈ (Z : Set V.X)
  · have hx_le := hHZ P hPU hPZ
    rw [hPx, hheight_x] at hx_le
    have h1 : ((F.natDegree : ℝ) - 1 - ε) * Real.log (t : ℝ) ≤ C_exc := by
      by_cases hc : 0 ≤ (F.natDegree : ℝ) - 1 - ε
      · exact (mul_le_mul_of_nonneg_left (hx_le.trans (le_max_right 0 HZ)) hc).trans (le_max_right _ _)
      · push Not at hc
        exact (mul_nonpos_of_nonpos_of_nonneg hc.le hlogt_nn).trans (le_max_left _ _)
    have hle : C_exc ≤ max C_exc C_main := le_max_left _ _
    linarith
  have hP_offD : P.pt ∉ Ddiv.support := fun h => hPZ (hZ_sup (.inl (.inr h)))
  have hP_offK : P.pt ∉ Kdiv.support := fun h => hPZ (hZ_sup (.inl (.inl h)))
  have hP_offA : P.pt ∉ Adiv.support := fun h => hPZ (hZ_sup (.inr h))
  have hV := hCV ℚ (by simp) P hPZ
  have hHK := hCK ℚ P hPU hP_offK
  have hHD := hCD ℚ P hPU hP_offD
  have hHA := hCA ℚ P hPU hP_offA
  rw [hPx, hheight_x] at hHK hHD hHA
  have hval_p : P.value (@Polynomial.aeval ℚ V.K _ _ V.algebra L.t p) = ((F.eval (t : ℤ) : ℤ) : ℚ) := by
    rw [value_aeval (L.mem_iff.1 hPU) p, hPx]
    dsimp only [p, x]
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap,
      Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    simp
  let N : ℤ := F.eval (t : ℤ)
  let R : ℕ := intRad N
  have hR_pos : 0 < R := intRad_pos N
  have htrunc_le : lD.truncatedCount P ∅ ≤ Real.log (R : ℝ) + 2 * Real.log ((ND : ℕ) : ℝ) := by
    have hclose := hND ℚ P hPU hP_offD
    simp only [hPx, hval_p] at hclose
    have hpt : ∀ w : Place ℚ,
        min (lD.normalised P w) w.valueGroupStep ≤
          max 0 (-Real.log (w.abs (R : ℚ))) + |Real.log (w.abs ((ND : ℕ) : ℚ))| := by
      intro w
      have hcw := hclose w
      cases w with
      | infinite v =>
        have hstep0 : (Place.infinite v).valueGroupStep = 0 := Place.valueGroupStep_infinite v
        have hLHS : min (lD.normalised P (.infinite v)) (Place.infinite v).valueGroupStep ≤ 0 := by
          rw [hstep0]; exact min_le_right _ _
        have h1 : 0 ≤ max 0 (-Real.log ((Place.infinite v).abs (R : ℚ))) := le_max_left _ _
        have h2 : 0 ≤ |Real.log ((Place.infinite v).abs ((ND : ℕ) : ℚ))| := abs_nonneg _
        linarith
      | finite v =>
        set w := Place.finite v
        have hstep_pos : 0 < w.valueGroupStep := Place.valueGroupStep_finite_pos v
        have hND_le1 : w.abs ((ND : ℕ) : ℚ) ≤ 1 := abs_finite_natCast_le_one v _
        have hND_pos : 0 < w.abs ((ND : ℕ) : ℚ) := w.abs.pos (Nat.cast_ne_zero.mpr ND.ne_zero)
        by_cases hND1 : w.abs ((ND : ℕ) : ℚ) = 1
        · have hexact : lD.normalised P w =
              ((n : ℤ) : ℝ) * log⁺ (w.abs x) - Real.log (w.abs (N : ℚ)) := by
            rw [hND1, Real.log_one, abs_zero] at hcw
            exact sub_eq_zero.mp (abs_nonpos_iff.mp hcw)
          have hx_le1 : w.abs x ≤ 1 := abs_finite_natCast_le_one v t
          have hposlog0 : log⁺ (w.abs x) = 0 :=
            (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (w.abs.nonneg x)]; exact hx_le1)
          rw [hexact, hposlog0, mul_zero, zero_sub]
          have hR_le1 : w.abs (R : ℚ) ≤ 1 := abs_finite_natCast_le_one v R
          have hR_pos_w : 0 < w.abs (R : ℚ) := w.abs.pos (Nat.cast_ne_zero.mpr hR_pos.ne')
          by_cases hR1 : w.abs (R : ℚ) < 1
          · have hstep_le : w.valueGroupStep ≤ -Real.log (w.abs (R : ℚ)) :=
              w.valueGroupStep_le (neg_mem (w.log_abs_mem _)) (neg_pos.mpr (Real.log_neg hR_pos_w hR1))
            have h1 : min (-Real.log (w.abs (N : ℚ))) w.valueGroupStep ≤ w.valueGroupStep := min_le_right _ _
            have h2 : -Real.log (w.abs (R : ℚ)) ≤ max 0 (-Real.log (w.abs (R : ℚ))) := le_max_right _ _
            have h3 : 0 ≤ |Real.log (w.abs ((ND : ℕ) : ℚ))| := abs_nonneg _
            linarith
          · have hR_eq1 : w.abs (R : ℚ) = 1 := le_antisymm hR_le1 (not_lt.mp hR1)
            obtain ⟨c, hc⟩ := natAbs_dvd_intRad_pow hFt_ne
            have hmul : w.abs (N.natAbs : ℚ) * w.abs (c : ℚ) = 1 := by
              have hq : (N.natAbs : ℚ) * (c : ℚ) = (R : ℚ) ^ N.natAbs := by exact_mod_cast hc.symm
              rw [← map_mul, hq, map_pow, hR_eq1, one_pow]
            have hN_nat_le : w.abs (N.natAbs : ℚ) ≤ 1 := abs_finite_natCast_le_one v _
            have hN_nat_nn : 0 ≤ w.abs (N.natAbs : ℚ) := w.abs.nonneg _
            have hc_le : w.abs (c : ℚ) ≤ 1 := abs_finite_natCast_le_one v _
            have hc_nn : 0 ≤ w.abs (c : ℚ) := w.abs.nonneg _
            have hN_nat_eq1 : w.abs (N.natAbs : ℚ) = 1 := by nlinarith
            have hN_eq1 : w.abs (N : ℚ) = 1 := by
              cases Int.natAbs_eq N with
              | inl h =>
                have h1 : (N : ℚ) = (N.natAbs : ℚ) := by
                  rw [← Int.cast_natCast]; exact congrArg (Int.cast (R := ℚ)) h
                rwa [h1]
              | inr h =>
                have h1 : (N : ℚ) = -(N.natAbs : ℚ) := by
                  rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg (Int.cast (R := ℚ)) h
                rw [h1, w.abs.map_neg]; exact hN_nat_eq1
            rw [hN_eq1, Real.log_one, neg_zero, min_eq_left hstep_pos.le]
            have h1 : 0 ≤ max 0 (-Real.log (w.abs (R : ℚ))) := le_max_left _ _
            have h2 : 0 ≤ |Real.log (w.abs ((ND : ℕ) : ℚ))| := abs_nonneg _
            linarith
        · have hND_lt1 : w.abs ((ND : ℕ) : ℚ) < 1 := lt_of_le_of_ne hND_le1 hND1
          have hstep_le : w.valueGroupStep ≤ |Real.log (w.abs ((ND : ℕ) : ℚ))| := by
            have hpos := neg_pos.mpr (Real.log_neg hND_pos hND_lt1)
            have h1 := w.valueGroupStep_le (neg_mem (w.log_abs_mem _)) hpos
            rwa [abs_of_neg (Real.log_neg hND_pos hND_lt1)]
          have h1 : min (lD.normalised P w) w.valueGroupStep ≤ w.valueGroupStep := min_le_right _ _
          have h2 : 0 ≤ max 0 (-Real.log (w.abs (R : ℚ))) := le_max_left _ _
          linarith
    rw [lD.truncatedCount_eq_placeAverage]
    simp only [Finset.notMem_empty, not_false_eq_true, Set.ofPred_true, Set.indicator_univ]
    have hfun : (fun w : Place ℚ => max 0 (-Real.log (w.abs (R : ℚ)))) =
        fun w : Place ℚ => log⁺ (w.abs ((R : ℚ)⁻¹)) := by
      ext w; rw [map_inv₀, posLog_apply, Real.log_inv]
    have havg_R : placeAverage (fun w : Place ℚ => max 0 (-Real.log (w.abs (R : ℚ)))) = Real.log (R : ℝ) := by
      rw [hfun, ← absLogHeight₁_eq_placeAverage, absLogHeight₁_inv]
      have h1 := absLogHeight₁_ratCast (K := ℚ) (R : ℚ)
      simp only [Rat.cast_id] at h1
      rw [h1, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.cast_one,
        max_eq_left (by exact_mod_cast hR_pos : (1 : ℝ) ≤ (R : ℝ))]
    have havg_ND : placeAverage (fun w : Place ℚ => |Real.log (w.abs ((ND : ℕ) : ℚ))|) =
        2 * Real.log ((ND : ℕ) : ℝ) := NumberField.Place.placeAverage_abs_log_abs_natCast ND
    have hfin_norm : Function.HasFiniteSupport (lD.normalised P) :=
      hasFiniteSupport_normalised hlD hP_offD
    have hfin_min : Function.HasFiniteSupport (fun w : Place ℚ => min (lD.normalised P w) w.valueGroupStep) :=
      hfin_norm.subset fun w hw => by intro h0; exact hw (by simp [h0, w.valueGroupStep_nonneg])
    have hfin_R : Function.HasFiniteSupport (fun w : Place ℚ => max 0 (-Real.log (w.abs (R : ℚ)))) :=
      hfun ▸ by fun_prop
    have hfin_ND : Function.HasFiniteSupport (fun w : Place ℚ => |Real.log (w.abs ((ND : ℕ) : ℚ))|) := by
      fun_prop
    have hfin_sum : Function.HasFiniteSupport
        (fun w : Place ℚ => max 0 (-Real.log (w.abs (R : ℚ))) + |Real.log (w.abs ((ND : ℕ) : ℚ))|) :=
      (hfin_R.union hfin_ND).subset fun w hw => by
        by_contra h; rw [Set.mem_union, not_or] at h
        exact hw (by simp [Function.notMem_support.mp h.1, Function.notMem_support.mp h.2])
    calc placeAverage (fun w : Place ℚ => min (lD.normalised P w) w.valueGroupStep)
        ≤ placeAverage (fun w : Place ℚ =>
            max 0 (-Real.log (w.abs (R : ℚ))) + |Real.log (w.abs ((ND : ℕ) : ℚ))|) :=
          placeAverage_mono hpt hfin_min hfin_sum
      _ = Real.log (R : ℝ) + 2 * Real.log ((ND : ℕ) : ℝ) := by
          rw [placeAverage_add hfin_R hfin_ND, havg_R, havg_ND]
  have hrootQ : Real.log (rootDiscr ℚ) = 0 := by
    simp [rootDiscr]
  rw [hrootQ, add_zero] at hV
  have hHK_lb : -2 * Real.log (t : ℝ) - CK ≤ lK.height P := by
    have := (abs_le.mp hHK).1; push_cast at this; linarith
  have hHD_lb : ((F.natDegree : ℝ) + 1) * Real.log (t : ℝ) - CD ≤ lD.height P := by
    have := (abs_le.mp hHD).1
    have hn_r : ((n : ℤ) : ℝ) = (F.natDegree : ℝ) + 1 := by
      dsimp only [n]; rw [hp_deg]; push_cast; rfl
    rw [hn_r] at this; linarith
  have hHA_ub : lA.height P ≤ Real.log (t : ℝ) + CA := by
    have := (abs_le.mp hHA).2; push_cast at this; linarith
  have hεHA : ε * lA.height P ≤ ε * (Real.log (t : ℝ) + CA) :=
    mul_le_mul_of_nonneg_left hHA_ub hε.le
  have hle : C_main ≤ max C_exc C_main := le_max_right _ _
  linarith

end M11
