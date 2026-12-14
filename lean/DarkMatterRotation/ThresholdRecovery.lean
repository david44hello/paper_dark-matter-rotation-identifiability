/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import DarkMatterRotation.Core
public import DarkMatterRotation.ModelAndMoments
public import DarkMatterRotation.TwoCycleIdentifiability
public import DarkMatterRotation.KeplerProjection

/-!
# Theorem 4: Positive-Threshold Recovery, Tail Mass/Mixture Recovery, and Hidden-Origin Barrier

This module proves `thm4_positive_threshold_recovery` (Section 3.5, Theorem 4 of `v1.12`):
1. Always-visible arbitrary compact mixtures (`∀ᵐ (λ, v), ∀ α δ, T ≤ λ ‖v - c(α, δ)‖²`):
   full mass-marginal recovery `ρ₁.map Prod.fst = ρ₂.map Prod.fst` under any smooth degree-one
   orbital clock `M` and additive periodic background `B`.
2. Always-visible finite mixtures: full joint mixture recovery `ρ₁ = ρ₂` and a.e. total
   background recovery `B₁ =ᵐ B₂` on `[T, U] × [0, 2π]²`.
3. Unrestricted threshold crossings, arbitrary compact mixtures: exact mass-marginal recovery on
   `(T / (4 C), ∞)`, proved via extremal Chebyshev polynomial weights on `[0, T]` and analytic
   continuation of the Stieltjes transform with Poisson approximate-identity inversion.
4. Unrestricted threshold crossings, finite mixtures: exact joint mixture recovery on
   `{ (λ, v) | T / (4 C) < λ }`, proved via Chebyshev coefficient bounds, strong induction on
   `min p q'`, exponential-polynomial peeling (`exp_poly_peeling`), and harmonic boundary
   inversion (`harmonic_boundary_inversion`).
5. Hidden-origin barrier: for `T > λ (a + b)²`, an open ball around `v = 0` produces identically
   zero recoil signal on `[T, U]` at all phases; at equality `T = λ (a + b)²`, a velocity atom at
   `v = 0` produces zero recoil signal on `(T, U]` at all phases.
-/

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators
open MeasureTheory

/-! ## Section 1: Generic Threshold Weighted Recoil Moments -/

/-- Threshold weight `w_P(E) = d/dE (√E · P(E)) = (2 √E)⁻¹ P(E) + √E P'(E)` for a real
polynomial `P`. -/
noncomputable def thresholdWeight (P : Polynomial ℝ) (E : ℝ) : ℝ :=
  (2 * Real.sqrt E)⁻¹ * P.eval E + Real.sqrt E * P.derivative.eval E

/-- Threshold-weighted recoil moment `∫_T^U w_P(E) R(E) dE`. -/
noncomputable def thresholdMoment (T U : ℝ) (P : Polynomial ℝ) (R : ℝ → ℝ) : ℝ :=
  ∫ E in T..U, thresholdWeight P E * R E

lemma thresholdWeight_continuousOn (P : Polynomial ℝ) {T U : ℝ} (hT : 0 < T) :
    ContinuousOn (thresholdWeight P) (Set.Icc T U) := by
  unfold thresholdWeight
  have hsqrt : ContinuousOn Real.sqrt (Set.Icc T U) := Real.continuous_sqrt.continuousOn
  have hne : ∀ x ∈ Set.Icc T U, 2 * Real.sqrt x ≠ 0 := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hT hx.1
    exact mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hxpos))
  exact ((continuousOn_const.mul hsqrt).inv₀ hne |>.mul P.continuous.continuousOn).add
    (hsqrt.mul P.derivative.continuous.continuousOn)

lemma hasDerivAt_sqrt_mul_poly (P : Polynomial ℝ) {E : ℝ} (hE : 0 < E) :
    HasDerivAt (fun x => Real.sqrt x * P.eval x) (thresholdWeight P E) E := by
  unfold thresholdWeight
  simpa [one_div] using (Real.hasDerivAt_sqrt (ne_of_gt hE)).fun_mul (P.hasDerivAt E)

/-- Exact threshold kernel evaluation: for `0 < T < U`, `0 ≤ q ≤ U`, and `P(T) = 0`,
`∫_T^U w_P(E) K(E, q) dE = 1_{T ≤ q} P(q)`. -/
lemma thresholdKernel_integral (T U q : ℝ) (P : Polynomial ℝ)
    (hT : 0 < T) (hTU : T < U) (_hq0 : 0 ≤ q) (hqU : q ≤ U) (hPT : P.eval T = 0) :
    ∫ E in T..U, thresholdWeight P E * recoilKernel E q = if T ≤ q then P.eval q else 0 := by
  by_cases hTq : T < q
  · have hTle : T ≤ q := le_of_lt hTq
    simp only [hTle, ↓reduceIte]
    have hqpos : 0 < q := lt_trans hT hTq
    have h1_eq : ∫ E in T..q, thresholdWeight P E * recoilKernel E q =
        (Real.sqrt q)⁻¹ * ∫ E in T..q, thresholdWeight P E := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with E hE
      rw [Set.uIoc_of_le hTle] at hE
      have hEpos : 0 < E := lt_trans hT hE.1
      unfold recoilKernel
      have hcond : 0 < q ∧ 0 < E ∧ E ≤ q := ⟨hqpos, hEpos, hE.2⟩
      simp [hcond, mul_comm]
    have h2_eq : ∫ E in q..U, thresholdWeight P E * recoilKernel E q = 0 := by
      trans ∫ _ in q..U, (0 : ℝ)
      · refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with E hE
        rw [Set.uIoc_of_le hqU] at hE
        unfold recoilKernel
        have hnot : ¬ (0 < q ∧ 0 < E ∧ E ≤ q) := fun h => not_lt_of_ge h.2.2 hE.1
        simp only [hnot, ↓reduceIte, mul_zero]
      · simp
    have h_int1 : IntervalIntegrable (fun E => thresholdWeight P E * recoilKernel E q) volume T q := by
      have hcont : ContinuousOn (fun E => (Real.sqrt q)⁻¹ * thresholdWeight P E) (Set.Icc T q) :=
        continuousOn_const.mul (thresholdWeight_continuousOn P hT)
      refine (hcont.intervalIntegrable_of_Icc hTle).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with E hE
      rw [Set.uIoc_of_le hTle] at hE
      unfold recoilKernel
      have hcond : 0 < q ∧ 0 < E ∧ E ≤ q := ⟨hqpos, lt_trans hT hE.1, hE.2⟩
      simp [hcond, mul_comm]
    have h_int2 : IntervalIntegrable (fun E => thresholdWeight P E * recoilKernel E q) volume q U := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with E hE
      rw [Set.uIoc_of_le hqU] at hE
      unfold recoilKernel
      have hnot : ¬ (0 < q ∧ 0 < E ∧ E ≤ q) := fun h => not_lt_of_ge h.2.2 hE.1
      simp only [hnot, ↓reduceIte, mul_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2, h1_eq, h2_eq, add_zero]
    have hftc : ∫ E in T..q, thresholdWeight P E = Real.sqrt q * P.eval q - Real.sqrt T * P.eval T := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.sqrt x * P.eval x) ?_ ?_
      · intro E hE
        rw [Set.uIcc_of_le hTle] at hE
        exact hasDerivAt_sqrt_mul_poly P (lt_of_lt_of_le hT hE.1)
      · exact (thresholdWeight_continuousOn P hT).intervalIntegrable_of_Icc hTle
    rw [hftc, hPT, mul_zero, sub_zero]
    have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqpos)
    field_simp [hsq_ne]
  · push Not at hTq
    have hzero : ∫ E in T..U, thresholdWeight P E * recoilKernel E q = 0 := by
      trans ∫ _ in T..U, (0 : ℝ)
      · refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with E hE
        rw [Set.uIoc_of_le (le_of_lt hTU)] at hE
        unfold recoilKernel
        have hnot : ¬ (0 < q ∧ 0 < E ∧ E ≤ q) := fun h => not_lt_of_ge (le_trans h.2.2 hTq) hE.1
        simp only [hnot, ↓reduceIte, mul_zero]
      · simp
    rw [hzero]
    split_ifs with hle
    · have hqT : q = T := le_antisymm hTq hle
      rw [hqT, hPT]
    · rfl

/-- Fubini expansion of `thresholdMoment` applied to `recoilSpectrum`. -/
lemma thresholdMoment_eq (lamMin lamMax V T U : ℝ) (P : Polynomial ℝ)
    (ρ : Measure (ℝ × Vec3)) (B : ℝ → ℝ) (c : Vec3)
    (hlamMin : 0 < lamMin) (_hlam : lamMin < lamMax) (_hV : 0 < V)
    (hT : 0 < T) (hTU : T < U) (hUc : lamMax * (V + ‖c‖) ^ 2 ≤ U)
    (hPT : P.eval T = 0) (hρ : IsCompactJointMeasure lamMin lamMax V ρ)
    (hB : IntegrableOn B (Set.Icc T U) volume) :
    thresholdMoment T U P (fun E => recoilSpectrum B ρ E c) =
    thresholdMoment T U P B +
      ∫ p, (if T ≤ p.1 * ‖p.2 - c‖ ^ 2 then P.eval (p.1 * ‖p.2 - c‖ ^ 2) else 0) ∂ρ := by
  have : IsFiniteMeasure ρ := hρ.isFinite
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (thresholdWeight_continuousOn P hT)
  have hMw0 : 0 ≤ Mw := le_trans (norm_nonneg _) (hMw T ⟨le_rfl, le_of_lt hTU⟩)
  -- Integrability of thresholdWeight P * B on [T, U]
  have hIntB : IntervalIntegrable (fun E => thresholdWeight P E * B E) volume T U := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hTU)]
    refine Integrable.bdd_mul (hB.mono_set Set.Ioc_subset_Icc_self) (c := Mw)
      ((thresholdWeight_continuousOn P hT).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
    exact hMw E (Set.Ioc_subset_Icc_self hE)
  -- Joint integrability of (E, p) ↦ thresholdWeight P E * recoilKernel E (p.1 * ‖p.2 - c‖²)
  set μE : Measure ℝ := volume.restrict (Set.Ioc T U)
  have : IsFiniteMeasure μE := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hmeas_q : Measurable (fun p : ℝ × Vec3 => p.1 * ‖p.2 - c‖ ^ 2) :=
    measurable_fst.mul (((measurable_snd.sub measurable_const).norm).pow_const 2)
  have hmeas_prod : AEStronglyMeasurable
      (fun x : ℝ × (ℝ × Vec3) => thresholdWeight P x.1 * recoilKernel x.1 (x.2.1 * ‖x.2.2 - c‖ ^ 2))
      (μE.prod ρ) := by
    have h1 : AEStronglyMeasurable (fun x : ℝ × (ℝ × Vec3) => thresholdWeight P x.1) (μE.prod ρ) :=
      ((thresholdWeight_continuousOn P hT).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
        measurableSet_Ioc).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : Measurable (fun x : ℝ × (ℝ × Vec3) => recoilKernel x.1 (x.2.1 * ‖x.2.2 - c‖ ^ 2)) :=
      measurable_recoilKernel.comp (measurable_fst.prodMk (hmeas_q.comp measurable_snd))
    exact h1.mul h2.aestronglyMeasurable
  have hIntProd : Integrable
      (fun x : ℝ × (ℝ × Vec3) => thresholdWeight P x.1 * recoilKernel x.1 (x.2.1 * ‖x.2.2 - c‖ ^ 2))
      (μE.prod ρ) := by
    refine Integrable.mono' (integrable_const (Mw * (Real.sqrt T)⁻¹)) hmeas_prod ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with x hx
    have hEpos : 0 < x.1 := lt_trans hT hx.1
    rw [norm_mul]
    have h1 : ‖thresholdWeight P x.1‖ ≤ Mw := hMw x.1 (Set.Ioc_subset_Icc_self hx)
    have h2 : ‖recoilKernel x.1 (x.2.1 * ‖x.2.2 - c‖ ^ 2)‖ ≤ (Real.sqrt T)⁻¹ := by
      rw [Real.norm_of_nonneg (recoilKernel_nonneg _ _)]
      calc recoilKernel x.1 (x.2.1 * ‖x.2.2 - c‖ ^ 2)
          ≤ (Real.sqrt x.1)⁻¹ := recoilKernel_le_inv_sqrt _ _ hEpos
        _ ≤ (Real.sqrt T)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hT) (Real.sqrt_le_sqrt (le_of_lt hx.1))
    exact mul_le_mul h1 h2 (norm_nonneg _) hMw0
  -- Split B and signal integral
  have hIntSig : IntervalIntegrable
      (fun E => thresholdWeight P E * ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ) volume T U := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hTU)]
    have hEq : (fun E => thresholdWeight P E * ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ) =
        fun E => ∫ p, thresholdWeight P E * recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ := by
      funext E; rw [integral_const_mul]
    rw [hEq]
    exact hIntProd.integral_prod_left
  unfold thresholdMoment recoilSpectrum
  have hsplit : (fun E => thresholdWeight P E * (B E + ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ)) =
      fun E => thresholdWeight P E * B E + thresholdWeight P E * ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ := by
    funext E; ring
  rw [hsplit, intervalIntegral.integral_add hIntB hIntSig]
  congr 1
  rw [intervalIntegral.integral_of_le (le_of_lt hTU)]
  have hpull : ∫ E, thresholdWeight P E * ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ ∂μE =
      ∫ E, ∫ p, thresholdWeight P E * recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ ∂μE := by
    congr 1; funext E; rw [integral_const_mul]
  rw [hpull, integral_integral_swap hIntProd]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hρ.support_subset] with p hp
  have hq0 : 0 ≤ p.1 * ‖p.2 - c‖ ^ 2 :=
    mul_nonneg (le_of_lt (lt_of_lt_of_le hlamMin hp.1.1)) (sq_nonneg _)
  have hqU : p.1 * ‖p.2 - c‖ ^ 2 ≤ U :=
    (endpoint_le_cover hlamMin hUc hp).2
  rw [← intervalIntegral.integral_of_le (le_of_lt hTU)]
  exact thresholdKernel_integral T U (p.1 * ‖p.2 - c‖ ^ 2) P hT hTU hq0 hqU hPT

/-! ## Section 2: Extremal Chebyshev Polynomials on `[0, T]` -/

/-- Monic degree-`k` shifted Chebyshev polynomial vanishing at `T`:
`R_k(x) = ∏_{j=0}^{k-1} (x - (T/2)(1 + cos(2 π j / k)))`. -/
noncomputable def chebPoly (T : ℝ) (k : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.range k,
    (Polynomial.X - Polynomial.C ((T / 2) * (1 + Real.cos (2 * Real.pi * (j : ℝ) / (k : ℝ)))))

lemma chebPoly_monic (T : ℝ) (k : ℕ) : (chebPoly T k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

lemma chebPoly_natDegree (T : ℝ) (k : ℕ) : (chebPoly T k).natDegree = k := by
  unfold chebPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

lemma chebPoly_coeff_top (T : ℝ) (k : ℕ) : (chebPoly T k).coeff k = 1 := by
  have h := (chebPoly_monic T k).leadingCoeff
  rw [Polynomial.leadingCoeff, chebPoly_natDegree] at h
  exact h

lemma chebPoly_eval_T (T : ℝ) {k : ℕ} (hk : 1 ≤ k) : (chebPoly T k).eval T = 0 := by
  unfold chebPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_zero, mul_zero,
    zero_div, Real.cos_zero]
  ring

/-- Vieta coefficient bound for any product of linear factors with roots in `[0, T]`. -/
lemma prod_linear_coeff_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ T) :
    ∀ m : ℕ, m ≤ s.card →
      |(∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff m| ≤
        ((s.card.choose (s.card - m) : ℕ) : ℝ) * T ^ (s.card - m) := by
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0; simp
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.card_insert_of_notMem ha] at hm ⊢
    rw [Finset.prod_insert ha]
    have hfa : 0 ≤ f a ∧ f a ≤ T := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ T := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    set P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
    have hPdeg : P.natDegree = s.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    have hcoeff : ((Polynomial.X - Polynomial.C (f a)) * P).coeff m =
        (if m = 0 then 0 else P.coeff (m - 1)) - f a * P.coeff m := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      congr 1
      cases m with
      | zero => simp
      | succ m' => simp [Polynomial.coeff_X_mul]
    rw [hcoeff]
    cases m with
    | zero =>
      simp only [↓reduceIte, zero_sub, abs_neg, abs_mul, abs_of_nonneg hfa.1, Nat.sub_zero]
      have h0 := ih hfs 0 (Nat.zero_le _)
      rw [Nat.sub_zero, Nat.choose_self] at h0
      rw [Nat.choose_self]
      push_cast at h0 ⊢
      calc f a * |P.coeff 0| ≤ T * (1 * T ^ s.card) :=
            mul_le_mul hfa.2 h0 (abs_nonneg _) hT
        _ = 1 * T ^ (s.card + 1) := by rw [pow_succ]; ring
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hm'_le : m' ≤ s.card := by omega
      have hsub1 : s.card + 1 - (m' + 1) = s.card - m' := by omega
      rw [hsub1]
      by_cases htop : m' = s.card
      · subst htop
        have hP0 : P.coeff (s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hP0, mul_zero, sub_zero]
        simpa using ih hfs s.card le_rfl
      · have hm'_lt : m' < s.card := lt_of_le_of_ne hm'_le htop
        have h1 := ih hfs m' hm'_le
        have h2 := ih hfs (m' + 1) (by omega)
        have hr : s.card - m' = (s.card - (m' + 1)) + 1 := by omega
        have hch : (s.card + 1).choose (s.card - m') =
            s.card.choose (s.card - (m' + 1)) + s.card.choose (s.card - m') := by
          conv_lhs => rw [hr]
          rw [Nat.choose_succ_succ]
          simp only [Nat.succ_eq_add_one, ← hr]
        calc |P.coeff m' - f a * P.coeff (m' + 1)|
            ≤ |P.coeff m'| + |f a * P.coeff (m' + 1)| := abs_sub _ _
          _ = |P.coeff m'| + f a * |P.coeff (m' + 1)| := by rw [abs_mul, abs_of_nonneg hfa.1]
          _ ≤ (s.card.choose (s.card - m') : ℝ) * T ^ (s.card - m') +
                T * ((s.card.choose (s.card - (m' + 1)) : ℝ) * T ^ (s.card - (m' + 1))) :=
              add_le_add h1 (mul_le_mul hfa.2 h2 (abs_nonneg _) hT)
          _ = (((s.card.choose (s.card - (m' + 1)) + s.card.choose (s.card - m') : ℕ) : ℝ)) *
                T ^ (s.card - m') := by
              rw [hr]; push_cast; rw [pow_succ]; ring
          _ = (((s.card + 1).choose (s.card - m') : ℕ) : ℝ) * T ^ (s.card - m') := by rw [hch]

lemma chebPoly_coeff_bound {T : ℝ} (hT : 0 ≤ T) (k r : ℕ) (hr : r ≤ k) :
    |(chebPoly T k).coeff (k - r)| ≤ ((k.choose r : ℕ) : ℝ) * T ^ r := by
  have h := prod_linear_coeff_bound (Finset.range k)
    (fun j => (T / 2) * (1 + Real.cos (2 * Real.pi * (j : ℝ) / (k : ℝ))))
    hT (fun j _ => by
      have hc1 : -1 ≤ Real.cos (2 * Real.pi * (j : ℝ) / (k : ℝ)) := Real.neg_one_le_cos _
      have hc2 : Real.cos (2 * Real.pi * (j : ℝ) / (k : ℝ)) ≤ 1 := Real.cos_le_one _
      constructor <;> nlinarith)
    (k - r) (by simp)
  simp only [Finset.card_range] at h
  have hsub : k - (k - r) = r := by omega
  rw [hsub] at h
  exact h

/-- Roots-of-unity factorization `∏_{j=0}^{k-1} (z - e^{2 π i j / k}) = z^k - 1`. -/
lemma prod_sub_exp_roots_of_unity {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    ∏ j ∈ Finset.range k, (z - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ))) =
      z ^ k - 1 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) = ζ ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hpow]
  set P : Polynomial ℂ := ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (ζ ^ j))
  set Q : Polynomial ℂ := Polynomial.X ^ k - 1
  have hPmon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hQmon : Q.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hPdeg : P.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hQdeg : Q.natDegree = k := Polynomial.natDegree_X_pow_sub_C
  have hdvd : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ?_))
      intro heq
      exact hij (hζ.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) heq)
    · intro j _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hPQ : Q = P := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hPmon hQmon hdvd (by omega)
  have heval := congrArg (Polynomial.eval z) hPQ.symm
  simpa [P, Q, Polynomial.eval_prod] using heval

/-- Uniform extremal bound `|R_k(x)| ≤ 4 (T / 4)^k` on `[0, T]` (`k ≥ 1`, `T > 0`). -/
lemma chebPoly_eval_bound_Icc {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx : x ∈ Set.Icc 0 T) :
    |(chebPoly T k).eval x| ≤ 4 * (T / 4) ^ k := by
  have hy1 : -1 ≤ 2 * x / T - 1 := by
    have : 0 ≤ 2 * x / T := div_nonneg (by linarith [hx.1]) (le_of_lt hT)
    linarith
  have hy2 : 2 * x / T - 1 ≤ 1 := by
    have : 2 * x / T ≤ 2 := by rw [div_le_iff₀ hT]; linarith [hx.2]
    linarith
  set θ : ℝ := Real.arccos (2 * x / T - 1)
  have hcos : Real.cos θ = 2 * x / T - 1 := Real.cos_arccos hy1 hy2
  have hx_eq : x = (T / 2) * (1 + Real.cos θ) := by
    rw [hcos]; field_simp [ne_of_gt hT]; ring
  have hfac : ∀ φ : ℝ,
      2 * |Real.cos θ - Real.cos φ| =
        ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))‖ *
        ‖Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))‖ := by
    intro φ
    rw [← norm_mul]
    have hid : (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) *
        (Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) =
        Complex.exp (Complex.I * (φ : ℂ)) *
          ((2 * (Real.cos φ - Real.cos θ) : ℝ) : ℂ) := by
      have hc : ∀ u : ℝ, ((2 * Real.cos u : ℝ) : ℂ) =
          Complex.exp (Complex.I * (u : ℂ)) + Complex.exp (-Complex.I * (u : ℂ)) := by
        intro u
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
        have h1 : (u : ℂ) * Complex.I = Complex.I * (u : ℂ) := mul_comm _ _
        have h2 : -(u : ℂ) * Complex.I = -Complex.I * (u : ℂ) := by ring
        rw [h1, h2]; ring
      have hsub : ((2 * (Real.cos φ - Real.cos θ) : ℝ) : ℂ) =
          ((2 * Real.cos φ : ℝ) : ℂ) - ((2 * Real.cos θ : ℝ) : ℂ) := by
        rw [mul_sub, Complex.ofReal_sub]
      rw [hsub, hc φ, hc θ]
      have h1 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have h2 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))) *
              (Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ)))
          = Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) +
              Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) -
              Complex.exp (Complex.I * (φ : ℂ)) *
                (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) := by ring
        _ = 1 + Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) -
              Complex.exp (Complex.I * (φ : ℂ)) *
                (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) := by rw [h1]
        _ = Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) +
              Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) -
              Complex.exp (Complex.I * (φ : ℂ)) *
                (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) := by rw [h2]
        _ = Complex.exp (Complex.I * (φ : ℂ)) *
              (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ)) -
                (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)))) := by ring
    rw [hid, norm_mul]
    have hunit : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
      have : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := mul_comm _ _
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_sub_comm]
  unfold chebPoly
  rw [Polynomial.eval_prod, Finset.abs_prod]
  have hterm : ∀ j ∈ Finset.range k,
      |Polynomial.eval x (Polynomial.X - Polynomial.C ((T / 2) * (1 + Real.cos (2 * Real.pi * (j : ℝ) / (k : ℝ)))))| =
      (T / 4) * (‖Complex.exp (Complex.I * (θ : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ))‖ *
        ‖Complex.exp (-Complex.I * (θ : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ))‖) := by
    intro j _
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hx_eq]
    have hdiff : (T / 2) * (1 + Real.cos θ) - (T / 2) * (1 + Real.cos (2 * Real.pi * (j : ℝ) / (k : ℝ))) =
        (T / 4) * (2 * (Real.cos θ - Real.cos (2 * Real.pi * (j : ℝ) / (k : ℝ)))) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < T / 4), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), hfac (2 * Real.pi * (j : ℝ) / (k : ℝ))]
    have hexp : Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ) := by push_cast; ring
    rw [hexp]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_mul_distrib, ← norm_prod, ← norm_prod,
    prod_sub_exp_roots_of_unity hk _, prod_sub_exp_roots_of_unity hk _]
  have h1 : ‖Complex.exp (Complex.I * (θ : ℂ)) ^ k - 1‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * (θ : ℂ)) ^ k - 1‖
        ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) ^ k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖Complex.exp (Complex.I * (θ : ℂ))‖ ^ k + 1 := by rw [norm_pow, norm_one]
      _ = 1 ^ k + 1 := by
          have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
          rw [this, Complex.norm_exp_ofReal_mul_I]
      _ = 2 := by norm_num
  have h2 : ‖Complex.exp (-Complex.I * (θ : ℂ)) ^ k - 1‖ ≤ 2 := by
    calc ‖Complex.exp (-Complex.I * (θ : ℂ)) ^ k - 1‖
        ≤ ‖Complex.exp (-Complex.I * (θ : ℂ)) ^ k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖Complex.exp (-Complex.I * (θ : ℂ))‖ ^ k + 1 := by rw [norm_pow, norm_one]
      _ = 1 ^ k + 1 := by
          have : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
      _ = 2 := by norm_num
  have hprod : ‖Complex.exp (Complex.I * (θ : ℂ)) ^ k - 1‖ *
      ‖Complex.exp (-Complex.I * (θ : ℂ)) ^ k - 1‖ ≤ 4 := by
    calc _ ≤ 2 * 2 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  calc (T / 4) ^ k * (‖Complex.exp (Complex.I * (θ : ℂ)) ^ k - 1‖ *
        ‖Complex.exp (-Complex.I * (θ : ℂ)) ^ k - 1‖)
      ≤ (T / 4) ^ k * 4 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 4 * (T / 4) ^ k := mul_comm _ _

/-! ## Section 3: Unified Fourier/Kepler Mode Extraction for Threshold Polynomials -/

/-- Threshold truncation error term for a polynomial `P` and compact joint measure `ρ`:
`errTerm(P, ρ; α, δ) = ∫ 1_{λ ‖v - c(α, δ)‖² < T} P(λ ‖v - c(α, δ)‖²) dρ`. -/
noncomputable def thresholdErrTerm (cfg : TwoCycleConfig) (T : ℝ) (P : Polynomial ℝ)
    (ρ : Measure (ℝ × Vec3)) (α δ : ℝ) : ℝ :=
  ∫ x, (if x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2 < T
    then P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) else 0) ∂ρ

/-- Polynomial-weighted deficit mode sum at `(k - p, s * (k - q'))` for a polynomial `P` of
degree at most `k`. -/
noncomputable def polyDeficitMode (cfg : TwoCycleConfig) (s : ℤ) (P : Polynomial ℝ)
    (ρ : Measure (ℝ × Vec3)) (k p q' : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (min p q' + 1),
    (P.coeff (k - r) : ℂ) *
      ∫ x, (x.1 : ℂ) ^ (k - r) * powDeficitCoeff cfg s (k - r) x.2 (p - r, q' - r) ∂ρ

/-- Core mode identity: for any polynomial `P` of degree `≤ k` with `P(T) = 0` and any uniform
error bound `E_max` on `|errTerm(ρ₁) - errTerm(ρ₂)|`, the `s * (k - q')` sidereal mode yields a
smooth `2π`-periodic function `Y : ℝ → ℂ` with `‖Y α‖ ≤ E_max` for a.e. `α ∈ [0, 2π]` whose
`l = k - p` Fourier/Kepler projection recovers `polyDeficitMode ρ₁ - polyDeficitMode ρ₂`! -/
lemma threshold_poly_mode_core {cfg : TwoCycleConfig} {M : ℝ → ℝ} {lamMin lamMax V T U : ℝ}
    {ρ₁ ρ₂ : Measure (ℝ × Vec3)} {B₁ B₂ : ℝ → ℝ → ℝ → ℝ}
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hT : 0 < T) (hTU : T < U)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hM : SmoothDegreeOneLift M)
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hB₁ : AdditivePeriodicBg M T U B₁)
    (hB₂ : AdditivePeriodicBg M T U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure T U),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2)
    (s : ℤ) (hs : s = -1 ∨ s = 1)
    (k : ℕ) (P : Polynomial ℝ) (hPdeg : P.natDegree ≤ k) (hPT : P.eval T = 0)
    (p q' : ℕ) (hp : p < k) (hq' : q' < k)
    (Emax : ℝ) (_hEmax0 : 0 ≤ Emax)
    (hErr : ∀ α δ, |thresholdErrTerm cfg T P ρ₁ α δ - thresholdErrTerm cfg T P ρ₂ α δ| ≤ Emax) :
    ∃ (pCoeffDiff : ℤ → ℂ) (cBs dBm : ℂ),
      pCoeffDiff ((k : ℤ) - (p : ℤ)) =
        polyDeficitMode cfg s P ρ₁ k p q' - polyDeficitMode cfg s P ρ₂ k p q' ∧
      ((∀ E α δ, B₁ E α δ = B₁ E 0 0 ∧ B₂ E α δ = B₂ E 0 0) → cBs = 0 ∧ dBm = 0) ∧
      let Y : ℝ → ℂ := fun α =>
        (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
        cBs + dBm * Complex.exp (-Complex.I * ((s * ((k - q' : ℕ) : ℤ) : ℤ) : ℂ) * (M α : ℂ))
      ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖Y α‖ ≤ Emax := by
  have hk : 1 ≤ k := by omega
  have : IsFiniteMeasure ρ₁ := hρ₁.isFinite
  have : IsFiniteMeasure ρ₂ := hρ₂.isFinite
  obtain ⟨B0₁, Ba₁, Bs₁, Bm₁, hdec₁, hBa₁p, hBs₁p, hBm₁p, hB0₁i, hBa₁i, hBs₁i, hBm₁i⟩ := hB₁.decomp
  obtain ⟨B0₂, Ba₂, Bs₂, Bm₂, hdec₂, hBa₂p, hBs₂p, hBm₂p, hB0₂i, hBa₂i, hBs₂i, hBm₂i⟩ := hB₂.decomp
  -- If B₁, B₂ are stationary, we can replace B0/Ba/Bs/Bm by pure B0 so cBs = dBm = 0!
  -- Rather than branching on decomposition, simply choose canonical decomposition when stationary.
  have hdec_choose : ∃ (B0₁' : ℝ → ℝ) (Ba₁' Bs₁' Bm₁' : ℝ → ℝ → ℝ)
      (B0₂' : ℝ → ℝ) (Ba₂' Bs₂' Bm₂' : ℝ → ℝ → ℝ),
      (∀ E α δ, B₁ E α δ = B0₁' E + Ba₁' E α + Bs₁' E δ + Bm₁' E (δ - M α)) ∧
      (∀ E α δ, B₂ E α δ = B0₂' E + Ba₂' E α + Bs₂' E δ + Bm₂' E (δ - M α)) ∧
      (∀ E α, Ba₁' E (α + 2 * Real.pi) = Ba₁' E α) ∧
      (∀ E δ, Bs₁' E (δ + 2 * Real.pi) = Bs₁' E δ) ∧
      (∀ E φ, Bm₁' E (φ + 2 * Real.pi) = Bm₁' E φ) ∧
      (∀ E α, Ba₂' E (α + 2 * Real.pi) = Ba₂' E α) ∧
      (∀ E δ, Bs₂' E (δ + 2 * Real.pi) = Bs₂' E δ) ∧
      (∀ E φ, Bm₂' E (φ + 2 * Real.pi) = Bm₂' E φ) ∧
      IntegrableOn B0₁' (Set.Icc T U) volume ∧
      IntegrableOn (fun x : ℝ × ℝ => Ba₁' x.1 x.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume ∧
      IntegrableOn (fun x : ℝ × ℝ => Bs₁' x.1 x.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume ∧
      IntegrableOn (fun x : ℝ × ℝ => Bm₁' x.1 x.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume ∧
      IntegrableOn B0₂' (Set.Icc T U) volume ∧
      IntegrableOn (fun x : ℝ × ℝ => Ba₂' x.1 x.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume ∧
      IntegrableOn (fun x : ℝ × ℝ => Bs₂' x.1 x.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume ∧
      IntegrableOn (fun x : ℝ × ℝ => Bm₂' x.1 x.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume ∧
      ((∀ E α δ, B₁ E α δ = B₁ E 0 0 ∧ B₂ E α δ = B₂ E 0 0) →
        (∀ E δ, Bs₁' E δ = 0) ∧ (∀ E φ, Bm₁' E φ = 0) ∧
        (∀ E δ, Bs₂' E δ = 0) ∧ (∀ E φ, Bm₂' E φ = 0)) := by
    by_cases hstat : ∀ E α δ, B₁ E α δ = B₁ E 0 0 ∧ B₂ E α δ = B₂ E 0 0
    · -- When stationary, B₁ E 0 0 is integrable on [T, U] (since ∫∫ B₁ over [T, U] × [0, 2π]² is finite)
      have hB1_int0 : IntegrableOn (fun E => B₁ E 0 0) (Set.Icc T U) volume := by
        set μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
        have hBm_int : IntegrableOn (fun x : ℝ × ℝ => Bm₁ x.1 (x.2 - M 0))
            (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume :=
          integrableOn_periodic_shift hBm₁p hBm₁i (M 0)
        have hprod_Ba : Integrable (fun x : ℝ × ℝ => Ba₁ x.1 x.2) ((volume.restrict (Set.Icc T U)).prod μI) := by
          unfold IntegrableOn at hBa₁i; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hBa₁i
        have hprod_Bs : Integrable (fun x : ℝ × ℝ => Bs₁ x.1 x.2) ((volume.restrict (Set.Icc T U)).prod μI) := by
          unfold IntegrableOn at hBs₁i; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hBs₁i
        have hprod_Bm : Integrable (fun x : ℝ × ℝ => Bm₁ x.1 (x.2 - M 0)) ((volume.restrict (Set.Icc T U)).prod μI) := by
          unfold IntegrableOn at hBm_int; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hBm_int
        have h_ae_α : ∀ᵐ α ∂μI, IntegrableOn (fun E => Ba₁ E α) (Set.Icc T U) volume := hprod_Ba.prod_left_ae
        have hμI_pos : μI Set.univ ≠ 0 := by
          rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
          exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
        have : NeZero μI := ⟨fun h => hμI_pos (by simp [h])⟩
        obtain ⟨α₀, hα₀⟩ := h_ae_α.exists
        have hBm_α₀ : IntegrableOn (fun x : ℝ × ℝ => Bm₁ x.1 (x.2 - M α₀))
            (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume :=
          integrableOn_periodic_shift hBm₁p hBm₁i (M α₀)
        have hprod_Bm0 : Integrable (fun x : ℝ × ℝ => Bm₁ x.1 (x.2 - M α₀))
            ((volume.restrict (Set.Icc T U)).prod μI) := by
          unfold IntegrableOn at hBm_α₀; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hBm_α₀
        obtain ⟨δ₀, hδ₀s, hδ₀m⟩ := (hprod_Bs.prod_left_ae.and hprod_Bm0.prod_left_ae).exists
        have heq : (fun E => B₁ E 0 0) = fun E => ((B0₁ E + Ba₁ E α₀) + Bs₁ E δ₀) + Bm₁ E (δ₀ - M α₀) := by
          funext E; rw [← (hstat E α₀ δ₀).1, hdec₁ E α₀ δ₀]
        rw [heq]; exact ((hB0₁i.add hα₀).add hδ₀s).add hδ₀m
      have hB2_int0 : IntegrableOn (fun E => B₂ E 0 0) (Set.Icc T U) volume := by
        set μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
        have hprod_Ba : Integrable (fun x : ℝ × ℝ => Ba₂ x.1 x.2) ((volume.restrict (Set.Icc T U)).prod μI) := by
          unfold IntegrableOn at hBa₂i; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hBa₂i
        have hprod_Bs : Integrable (fun x : ℝ × ℝ => Bs₂ x.1 x.2) ((volume.restrict (Set.Icc T U)).prod μI) := by
          unfold IntegrableOn at hBs₂i; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hBs₂i
        have hμI_pos : μI Set.univ ≠ 0 := by
          rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
          exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
        have : NeZero μI := ⟨fun h => hμI_pos (by simp [h])⟩
        obtain ⟨α₀, hα₀⟩ := hprod_Ba.prod_left_ae.exists
        have hBm_α₀ : IntegrableOn (fun x : ℝ × ℝ => Bm₂ x.1 (x.2 - M α₀))
            (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume :=
          integrableOn_periodic_shift hBm₂p hBm₂i (M α₀)
        have hprod_Bm0 : Integrable (fun x : ℝ × ℝ => Bm₂ x.1 (x.2 - M α₀))
            ((volume.restrict (Set.Icc T U)).prod μI) := by
          unfold IntegrableOn at hBm_α₀; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hBm_α₀
        obtain ⟨δ₀, hδ₀s, hδ₀m⟩ := (hprod_Bs.prod_left_ae.and hprod_Bm0.prod_left_ae).exists
        have heq : (fun E => B₂ E 0 0) = fun E => ((B0₂ E + Ba₂ E α₀) + Bs₂ E δ₀) + Bm₂ E (δ₀ - M α₀) := by
          funext E; rw [← (hstat E α₀ δ₀).2, hdec₂ E α₀ δ₀]
        rw [heq]; exact ((hB0₂i.add hα₀).add hδ₀s).add hδ₀m
      refine ⟨fun E => B₁ E 0 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
              fun E => B₂ E 0 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
        fun E α δ => by simp [(hstat E α δ).1],
        fun E α δ => by simp [(hstat E α δ).2],
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        hB1_int0, integrableOn_zero, integrableOn_zero, integrableOn_zero,
        hB2_int0, integrableOn_zero, integrableOn_zero, integrableOn_zero,
        fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
    · exact ⟨B0₁, Ba₁, Bs₁, Bm₁, B0₂, Ba₂, Bs₂, Bm₂,
        hdec₁, hdec₂, hBa₁p, hBs₁p, hBm₁p, hBa₂p, hBs₂p, hBm₂p,
        hB0₁i, hBa₁i, hBs₁i, hBm₁i, hB0₂i, hBa₂i, hBs₂i, hBm₂i,
        fun h => absurd h hstat⟩
  clear hdec₁ hBa₁p hBs₁p hBm₁p hB0₁i hBa₁i hBs₁i hBm₁i hdec₂ hBa₂p hBs₂p hBm₂p hB0₂i hBa₂i hBs₂i hBm₂i
  obtain ⟨B0₁, Ba₁, Bs₁, Bm₁, B0₂, Ba₂, Bs₂, Bm₂,
    hdec₁, hdec₂, hBa₁p, hBs₁p, hBm₁p, hBa₂p, hBs₂p, hBm₂p,
    hB0₁i, hBa₁i, hBs₁i, hBm₁i, hB0₂i, hBa₂i, hBs₂i, hBm₂i, hstat_zero⟩ := hdec_choose
  set μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
  have hpi_ne : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hspec_vol : ∀ᵐ x ∂((volume.restrict (Set.Icc T U)).prod (μI.prod μI)),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) x.1 x.2.1 x.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) x.1 x.2.1 x.2.2 := by
    have hbase : baseObsMeasure T U =
        (ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi)⁻¹) •
          ((volume.restrict (Set.Icc T U)).prod (μI.prod μI)) := by
      unfold baseObsMeasure
      rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_smul_right,
        Measure.prod_smul_right, smul_smul]
    rw [hbase, ae_iff, Measure.smul_apply, smul_eq_mul] at hspec
    rw [ae_iff]
    exact (mul_eq_zero.mp hspec).resolve_left (mul_ne_zero hpi_ne hpi_ne)
  have hQ_ae : ∀ᵐ α ∂μI, ∀ᵐ δ ∂μI,
      thresholdMoment T U P (fun E => recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) E α δ) =
      thresholdMoment T U P (fun E => recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) E α δ) := by
    have hswapped : ∀ᵐ y ∂((μI.prod μI).prod (volume.restrict (Set.Icc T U))),
        recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) y.2 y.1.1 y.1.2 =
        recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) y.2 y.1.1 y.1.2 :=
      (Measure.measurePreserving_swap (μ := μI.prod μI) (ν := volume.restrict (Set.Icc T U))).quasiMeasurePreserving.ae hspec_vol
    have h1 := Measure.ae_ae_of_ae_prod hswapped
    have h2 := Measure.ae_ae_of_ae_prod h1
    filter_upwards [h2] with α hα
    filter_upwards [hα] with δ hδ
    unfold thresholdMoment
    rw [intervalIntegral.integral_of_le (le_of_lt hTU), intervalIntegral.integral_of_le (le_of_lt hTU)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hδ] with E hE
    rw [hE]
  -- Slice integrability helper on [T, U] × [0, 2π]
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (thresholdWeight_continuousOn P hT)
  have hslice_int : ∀ (F : ℝ → ℝ → ℝ),
      IntegrableOn (fun x : ℝ × ℝ => F x.1 x.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume →
      (∀ᵐ θ ∂μI, IntegrableOn (fun E => F E θ) (Set.Icc T U) volume) ∧
      IntegrableOn (fun θ => thresholdMoment T U P (fun E => F E θ)) (Set.Icc 0 (2 * Real.pi)) volume := by
    intro F hFi
    have hprod : Integrable (fun x : ℝ × ℝ => F x.1 x.2) ((volume.restrict (Set.Icc T U)).prod μI) := by
      unfold IntegrableOn at hFi
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hFi
    have hae_sl : ∀ᵐ θ ∂μI, IntegrableOn (fun E => F E θ) (Set.Icc T U) volume := hprod.prod_left_ae
    have hwt : Integrable (fun x : ℝ × ℝ => thresholdWeight P x.1 * F x.1 x.2)
        ((volume.restrict (Set.Ioc T U)).prod μI) := by
      have hprod_ioc : Integrable (fun x : ℝ × ℝ => F x.1 x.2) ((volume.restrict (Set.Ioc T U)).prod μI) :=
        hprod.mono_measure (Measure.prod_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) le_rfl)
      refine hprod_ioc.bdd_mul (c := Mw) ?_ ?_
      · exact ((thresholdWeight_continuousOn P hT).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
          measurableSet_Ioc).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with x hx
        exact hMw x.1 (Set.Ioc_subset_Icc_self hx)
    have hmom_int : Integrable (fun θ => thresholdMoment T U P (fun E => F E θ)) μI := by
      have heq : (fun θ => thresholdMoment T U P (fun E => F E θ)) =
          fun θ => ∫ E, thresholdWeight P E * F E θ ∂(volume.restrict (Set.Ioc T U)) := by
        funext θ; unfold thresholdMoment; rw [intervalIntegral.integral_of_le (le_of_lt hTU)]
      rw [heq]; exact hwt.swap.integral_prod_left
    exact ⟨hae_sl, hmom_int⟩
  have hBa₁s := hslice_int Ba₁ hBa₁i
  have hBa₂s := hslice_int Ba₂ hBa₂i
  have hBs₁s := hslice_int Bs₁ hBs₁i
  have hBs₂s := hslice_int Bs₂ hBs₂i
  set κ : ℕ := k - q'
  have hκ_pos : 1 ≤ κ := by omega
  set mδ : ℤ := s * (κ : ℤ)
  have hmδ_ne : mδ ≠ 0 := by dsimp only [mδ]; rcases hs with rfl | rfl <;> omega
  let cBs : ℂ :=
    fourierCoeff2Pi (fun δ => ((thresholdMoment T U P (fun E => Bs₁ E δ) : ℝ) : ℂ)) mδ -
    fourierCoeff2Pi (fun δ => ((thresholdMoment T U P (fun E => Bs₂ E δ) : ℝ) : ℂ)) mδ
  let dBm : ℂ :=
    fourierCoeff2Pi (fun φ => ((thresholdMoment T U P (fun E => Bm₁ E φ) : ℝ) : ℂ)) mδ -
    fourierCoeff2Pi (fun φ => ((thresholdMoment T U P (fun E => Bm₂ E φ) : ℝ) : ℂ)) mδ
  -- Coefficient of e^{i m α} in the s * (k - q') sidereal Fourier mode of ∫ P(λ ‖v - c‖²) dρ
  let pCoeffOf : Measure (ℝ × Vec3) → ℤ → ℂ := fun ρ m =>
    ∑ j ∈ Finset.range (k + 1),
      if (j : ℤ) ≥ m ∧ (j : ℤ) ≥ (κ : ℤ) ∧ (j : ℤ) + m ≥ 0 then
        (P.coeff j : ℂ) * ∫ x, (x.1 : ℂ) ^ j *
          powDeficitCoeff cfg s j x.2 ((j - m).toNat, j - κ) ∂ρ
      else 0
  let pCoeffDiff : ℤ → ℂ := fun m => pCoeffOf ρ₁ m - pCoeffOf ρ₂ m
  let Pdiff : ℝ → ℂ := fun α =>
    ∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))
  -- Check that pCoeffDiff (k - p) = polyDeficitMode ρ₁ - polyDeficitMode ρ₂!
  have hpCoeff_eq : ∀ ρ : Measure (ℝ × Vec3),
      pCoeffOf ρ ((k : ℤ) - (p : ℤ)) = polyDeficitMode cfg s P ρ k p q' := by
    intro ρ
    dsimp only [pCoeffOf, polyDeficitMode]
    have hfilt : (Finset.range (k + 1)).filter
        (fun j : ℕ => (j : ℤ) ≥ (k : ℤ) - (p : ℤ) ∧ (j : ℤ) ≥ (κ : ℤ) ∧ (j : ℤ) + ((k : ℤ) - (p : ℤ)) ≥ 0) =
        (Finset.range (min p q' + 1)).image (fun r : ℕ => k - r) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hj, h1, h2, _⟩
        refine ⟨k - j, ?_, by omega⟩
        have : k - j ≤ min p q' := by
          rw [le_min_iff]; dsimp only [κ] at h2; omega
        omega
      · rintro ⟨r, hr, rfl⟩
        dsimp only [κ]
        have hr1 : r ≤ p := le_trans (by omega : r ≤ min p q') (min_le_left p q')
        have hr2 : r ≤ q' := le_trans (by omega : r ≤ min p q') (min_le_right p q')
        omega
    rw [← Finset.sum_filter, hfilt]
    rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have : r₁ ≤ k := le_trans (by omega : r₁ ≤ min p q') (le_trans (min_le_left p q') (le_of_lt hp))
      have : r₂ ≤ k := le_trans (by omega : r₂ ≤ min p q') (le_trans (min_le_left p q') (le_of_lt hp))
      omega)]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have hr1 : r ≤ p := le_trans (by omega : r ≤ min p q') (min_le_left p q')
    have hr2 : r ≤ q' := le_trans (by omega : r ≤ min p q') (min_le_right p q')
    have h1 : (((k - r : ℕ) : ℤ) - ((k : ℤ) - (p : ℤ))).toNat = p - r := by omega
    have h2 : k - r - κ = q' - r := by dsimp only [κ]; omega
    rw [h1, h2]
  -- Fourier expansion in δ of ∫ P(λ ‖v - c(α, δ)‖²) dρ
  have hpoly_mode : ∀ (ρ : Measure (ℝ × Vec3)) (hρ : IsCompactJointMeasure lamMin lamMax V ρ) (α : ℝ),
      fourierCoeff2Pi
        (fun δ => ((∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ : ℝ) : ℂ)) mδ =
      ∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffOf ρ m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) := by
    intro ρ hρ α
    have : IsFiniteMeasure ρ := hρ.isFinite
    have hP_eval : ∀ x : ℝ × Vec3, ∀ δ : ℝ,
        ((P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) : ℝ) : ℂ) =
        ∑ j ∈ Finset.range (k + 1),
          (P.coeff j : ℂ) * ((x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2 : ℝ) : ℂ) ^ j := by
      intro x δ
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg)]
      push_cast; rfl
    have hint_j : ∀ j ∈ Finset.range (k + 1), ∀ δ : ℝ,
        Integrable (fun x : ℝ × Vec3 =>
          (P.coeff j : ℂ) * ((x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2 : ℝ) : ℂ) ^ j) ρ := by
      intro j _ δ
      have hcont : Continuous (fun x : ℝ × Vec3 =>
          (P.coeff j : ℂ) * ((x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2 : ℝ) : ℂ) ^ j) :=
        continuous_const.mul ((Complex.continuous_ofReal.comp
          (continuous_fst.mul ((continuous_snd.sub continuous_const).norm.pow 2))).pow j)
      obtain ⟨Mb, hMb⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
        hcont.continuousOn
      refine Integrable.mono' (integrable_const Mb) hcont.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hρ.support_subset] with x hx; exact hMb x hx
    have hfun_eq : (fun δ : ℝ => ((∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ : ℝ) : ℂ)) =
        fun δ : ℝ => ∑ j ∈ Finset.range (k + 1),
          (P.coeff j : ℂ) *
            ∑ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
              (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
                Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) +
                  ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ))) := by
      funext δ
      rw [ofReal_integral]
      simp_rw [hP_eval _ δ]
      rw [integral_finsetSum _ fun j hj => hint_j j hj δ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      congr 1
      have hpt : ∀ x : ℝ × Vec3,
          ((x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2 : ℝ) : ℂ) ^ j =
          ∑ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
            ((x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq) *
              Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) +
                ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ))) := by
        intro x
        rw [Complex.ofReal_mul, mul_pow]
        have hexp := norm_sub_twoCycleVel_pow_expand cfg s hs j x.2 α δ
        rw [Complex.ofReal_pow] at hexp
        rw [hexp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun pq _ => ?_
        have hcast : (((j : ℂ) - (pq.1 : ℂ)) * (α : ℂ) + ((j : ℂ) - (pq.2 : ℂ)) * (s : ℂ) * (δ : ℂ)) =
            (((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) + ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ) := by
          push_cast; ring
        rw [hcast]; ring
      simp_rw [hpt]
      have hint_pq : ∀ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
          Integrable (fun x : ℝ × Vec3 =>
            ((x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq) *
              Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) +
                ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)))) ρ := by
        intro pq _
        have hcont : Continuous (fun x : ℝ × Vec3 =>
            ((x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq) *
              Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) +
                ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)))) :=
          (((Complex.continuous_ofReal.comp continuous_fst).pow j).mul
            ((powDeficitCoeff_continuous cfg s j pq).comp continuous_snd)).mul continuous_const
        obtain ⟨Mb, hMb⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
          hcont.continuousOn
        refine Integrable.mono' (integrable_const Mb) hcont.aestronglyMeasurable ?_
        filter_upwards [ae_iff.mpr hρ.support_subset] with x hx; exact hMb x hx
      rw [integral_finsetSum _ hint_pq]
      refine Finset.sum_congr rfl fun pq _ => integral_mul_const _ _
    rw [hfun_eq]
    -- Compute fourierCoeff2Pi term-by-term!
    have hfc_j : ∀ j ∈ Finset.range (k + 1),
        fourierCoeff2Pi (fun δ => (P.coeff j : ℂ) *
          ∑ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
            (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
              Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) +
                ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)))) mδ =
        ∑ m ∈ Finset.Icc (-(k : ℤ)) k,
          (if (j : ℤ) ≥ m ∧ (j : ℤ) ≥ (κ : ℤ) ∧ (j : ℤ) + m ≥ 0 then
            (P.coeff j : ℂ) * ∫ x, (x.1 : ℂ) ^ j *
              powDeficitCoeff cfg s j x.2 ((j - m).toNat, j - κ) ∂ρ
          else 0) * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) := by
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      unfold fourierCoeff2Pi
      have hrewrite : ∀ δ : ℝ,
          ((P.coeff j : ℂ) *
            ∑ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
              (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
                Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) +
                  ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)))) *
            Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) =
          ∑ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
            ((P.coeff j : ℂ) * (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
              Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ)))) *
              (Complex.exp (Complex.I * ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)) *
                Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) := by
        intro δ
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun pq _ => ?_
        have hexp : Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) +
              ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ))) =
            Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ))) *
            Complex.exp (Complex.I * ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp]; ring
      simp_rw [hrewrite]
      have hint_pq : ∀ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
          IntervalIntegrable (fun δ : ℝ =>
            ((P.coeff j : ℂ) * (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
              Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ)))) *
              (Complex.exp (Complex.I * ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)) *
                Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)))) volume 0 (2 * Real.pi) :=
        fun _ _ => (continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint_pq]
      rw [Finset.mul_sum]
      have hterm_eq : ∀ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
          (2 * Real.pi : ℂ)⁻¹ *
            ∫ δ in (0 : ℝ)..(2 * Real.pi),
              ((P.coeff j : ℂ) * (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
                Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ)))) *
                (Complex.exp (Complex.I * ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)) *
                  Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) =
          if pq.2 = j - κ ∧ κ ≤ j then
            (P.coeff j : ℂ) * (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
              Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ)))
          else 0 := by
        intro pq _
        rw [intervalIntegral.integral_const_mul, mul_left_comm]
        have he := fourierCoeff2Pi_exp (s * ((j : ℤ) - (pq.2 : ℤ))) mδ
        unfold fourierCoeff2Pi at he
        rw [he]
        have hcond : (s * ((j : ℤ) - (pq.2 : ℤ)) = mδ) ↔ (pq.2 = j - κ ∧ κ ≤ j) := by
          dsimp only [mδ]
          have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> omega
          rw [mul_right_inj' hs_ne]
          omega
        split_ifs with h1 h2 h3
        · ring
        · exact absurd (hcond.mp h1) h2
        · exact absurd (hcond.mpr h3) h1
        · ring
      rw [Finset.sum_congr rfl hterm_eq]
      by_cases hjκ : κ ≤ j
      · -- Sum over pq.1 ∈ range (2j+1) with pq.2 = j - κ
        rw [Finset.sum_product]
        have hinner : ∀ a ∈ Finset.range (2 * j + 1),
            (∑ b ∈ Finset.range (2 * j + 1),
              if b = j - κ ∧ κ ≤ j then
                (P.coeff j : ℂ) * (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 (a, b) ∂ρ) *
                  Complex.exp (Complex.I * ((((j : ℤ) - (a : ℤ) : ℤ) : ℂ) * (α : ℂ)))
              else 0) =
            (P.coeff j : ℂ) * (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 (a, j - κ) ∂ρ) *
              Complex.exp (Complex.I * ((((j : ℤ) - (a : ℤ) : ℤ) : ℂ) * (α : ℂ))) := by
          intro a _
          rw [Finset.sum_eq_single (j - κ)]
          · simp [hjκ]
          · intro b _ hb; simp [hb]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        rw [Finset.sum_congr rfl hinner]
        -- Reindex m = j - a ∈ [-j, j] ⊆ [-k, k]
        symm
        have hfilt2 : (Finset.Icc (-(k : ℤ)) k).filter
            (fun m => (j : ℤ) ≥ m ∧ (j : ℤ) ≥ (κ : ℤ) ∧ (j : ℤ) + m ≥ 0) =
            Finset.Icc (-(j : ℤ)) j := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have hrhs : ∑ m ∈ Finset.Icc (-(k : ℤ)) k,
            (if (j : ℤ) ≥ m ∧ (j : ℤ) ≥ (κ : ℤ) ∧ (j : ℤ) + m ≥ 0 then
              (P.coeff j : ℂ) * ∫ x, (x.1 : ℂ) ^ j *
                powDeficitCoeff cfg s j x.2 ((j - m).toNat, j - κ) ∂ρ
            else 0) * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) =
            ∑ m ∈ Finset.Icc (-(j : ℤ)) j,
              (P.coeff j : ℂ) * (∫ x, (x.1 : ℂ) ^ j *
                powDeficitCoeff cfg s j x.2 ((j - m).toNat, j - κ) ∂ρ) *
                Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) := by
          rw [← hfilt2, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
        rw [hrhs]
        refine Finset.sum_bij (fun m _ => ((j : ℤ) - m).toNat) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
        · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
        · intro a ha; simp only [Finset.mem_range] at ha
          exact ⟨(j : ℤ) - (a : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro m hm; simp only [Finset.mem_Icc] at hm
          have hcast : ((j : ℤ) - ((((j : ℤ) - m).toNat : ℕ) : ℤ)) = m := by omega
          rw [hcast, mul_assoc Complex.I]
      · -- κ > j: both sides are 0!
        have hlhs0 : (∑ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
            if pq.2 = j - κ ∧ κ ≤ j then
              (P.coeff j : ℂ) * (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
                Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ)))
            else 0) = 0 := Finset.sum_eq_zero fun _ _ => by simp [hjκ]
        have hrhs0 : (∑ m ∈ Finset.Icc (-(k : ℤ)) k,
            (if (j : ℤ) ≥ m ∧ (j : ℤ) ≥ (κ : ℤ) ∧ (j : ℤ) + m ≥ 0 then
              (P.coeff j : ℂ) * ∫ x, (x.1 : ℂ) ^ j *
                powDeficitCoeff cfg s j x.2 ((j - m).toNat, j - κ) ∂ρ
            else 0) * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) = 0 :=
          Finset.sum_eq_zero fun m _ => by
            split_ifs with h
            · exact absurd (by omega : κ ≤ j) hjκ
            · simp
        rw [hlhs0, hrhs0]
    -- Sum over j ∈ range (k + 1) and swap sums
    unfold fourierCoeff2Pi
    have hcont_j : ∀ j ∈ Finset.range (k + 1), Continuous (fun δ : ℝ =>
        ((P.coeff j : ℂ) *
          ∑ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
            (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
              Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) +
                ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)))) *
          Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) := by
      intro j _
      refine (continuous_const.mul (continuous_finsetSum _ fun _ _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hmul_sum : (fun δ : ℝ =>
        (∑ j ∈ Finset.range (k + 1),
          (P.coeff j : ℂ) *
            ∑ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
              (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
                Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) +
                  ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)))) *
        Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) =
        fun δ : ℝ => ∑ j ∈ Finset.range (k + 1),
          ((P.coeff j : ℂ) *
            ∑ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
              (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
                Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) +
                  ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)))) *
          Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) := by
      funext δ; exact Finset.sum_mul _ _ _
    rw [hmul_sum, intervalIntegral.integral_finsetSum (fun j hj => (hcont_j j hj).intervalIntegrable _ _),
      Finset.mul_sum]
    have hstep : ∑ j ∈ Finset.range (k + 1),
        (2 * Real.pi : ℂ)⁻¹ * ∫ δ in (0 : ℝ)..(2 * Real.pi),
          ((P.coeff j : ℂ) *
            ∑ pq ∈ Finset.range (2 * j + 1) ×ˢ Finset.range (2 * j + 1),
              (∫ x, (x.1 : ℂ) ^ j * powDeficitCoeff cfg s j x.2 pq ∂ρ) *
                Complex.exp (Complex.I * ((((j : ℤ) - (pq.1 : ℤ) : ℤ) : ℂ) * (α : ℂ) +
                  ((s * ((j : ℤ) - (pq.2 : ℤ)) : ℤ) : ℂ) * (δ : ℂ)))) *
          Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) =
        ∑ j ∈ Finset.range (k + 1),
          ∑ m ∈ Finset.Icc (-(k : ℤ)) k,
            (if (j : ℤ) ≥ m ∧ (j : ℤ) ≥ (κ : ℤ) ∧ (j : ℤ) + m ≥ 0 then
              (P.coeff j : ℂ) * ∫ x, (x.1 : ℂ) ^ j *
                powDeficitCoeff cfg s j x.2 ((j - m).toNat, j - κ) ∂ρ
            else 0) * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) :=
      Finset.sum_congr rfl fun j hj => hfc_j j hj
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
  -- Define Y α := Pdiff α + cBs + dBm * exp(-i mδ M α)
  let Y : ℝ → ℂ := fun α =>
    Pdiff α + cBs + dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))
  -- For a.e. α ∈ [0, 2π], Y α equals the δ-Fourier mode of (errTerm ρ₁ - errTerm ρ₂), hence ‖Y α‖ ≤ Emax!
  have hY_ae : ∀ᵐ α ∂μI, ‖Y α‖ ≤ Emax := by
    filter_upwards [hQ_ae, hBa₁s.1, hBa₂s.1] with α hQα hBa₁α hBa₂α
    have hBm₁α := hslice_int (fun E δ => Bm₁ E (δ - M α)) (integrableOn_periodic_shift hBm₁p hBm₁i (M α))
    have hBm₂α := hslice_int (fun E δ => Bm₂ E (δ - M α)) (integrableOn_periodic_shift hBm₂p hBm₂i (M α))
    -- Pointwise a.e. in δ equality
    have hδ_ae : ∀ᵐ δ ∂μI,
        ((thresholdMoment T U P B0₁ + thresholdMoment T U P (fun E => Ba₁ E α) +
          thresholdMoment T U P (fun E => Bs₁ E δ) + thresholdMoment T U P (fun E => Bm₁ E (δ - M α)) +
          (∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ₁) -
          thresholdErrTerm cfg T P ρ₁ α δ : ℝ) : ℂ) =
        ((thresholdMoment T U P B0₂ + thresholdMoment T U P (fun E => Ba₂ E α) +
          thresholdMoment T U P (fun E => Bs₂ E δ) + thresholdMoment T U P (fun E => Bm₂ E (δ - M α)) +
          (∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ₂) -
          thresholdErrTerm cfg T P ρ₂ α δ : ℝ) : ℂ) := by
      filter_upwards [hQα, hBs₁s.1, hBs₂s.1, hBm₁α.1, hBm₂α.1] with δ hQδ hBs₁δ hBs₂δ hBm₁δ hBm₂δ
      have hUc : lamMax * (V + ‖twoCycleVel cfg α δ‖) ^ 2 ≤ U := by
        have hle : V + ‖twoCycleVel cfg α δ‖ ≤ V + cfg.a + cfg.b := by
          linarith [twoCycleVel_norm_le cfg α δ]
        have hsq : (V + ‖twoCycleVel cfg α δ‖) ^ 2 ≤ (V + cfg.a + cfg.b) ^ 2 := by
          nlinarith [norm_nonneg (twoCycleVel cfg α δ)]
        exact le_trans (mul_le_mul_of_nonneg_left hsq (le_of_lt (lt_trans hlamMin hlam))) hU
      have hB1_int : IntegrableOn (fun E => B₁ E α δ) (Set.Icc T U) volume := by
        have : (fun E => B₁ E α δ) = fun E => ((B0₁ E + Ba₁ E α) + Bs₁ E δ) + Bm₁ E (δ - M α) := by
          funext E; rw [hdec₁ E α δ]
        rw [this]; exact ((hB0₁i.add hBa₁α).add hBs₁δ).add hBm₁δ
      have hB2_int : IntegrableOn (fun E => B₂ E α δ) (Set.Icc T U) volume := by
        have : (fun E => B₂ E α δ) = fun E => ((B0₂ E + Ba₂ E α) + Bs₂ E δ) + Bm₂ E (δ - M α) := by
          funext E; rw [hdec₂ E α δ]
        rw [this]; exact ((hB0₂i.add hBa₂α).add hBs₂δ).add hBm₂δ
      have h1 := thresholdMoment_eq lamMin lamMax V T U P ρ₁ (fun E => B₁ E α δ) (twoCycleVel cfg α δ)
        hlamMin hlam hV hT hTU hUc hPT hρ₁ hB1_int
      have h2 := thresholdMoment_eq lamMin lamMax V T U P ρ₂ (fun E => B₂ E α δ) (twoCycleVel cfg α δ)
        hlamMin hlam hV hT hTU hUc hPT hρ₂ hB2_int
      -- Split if T ≤ q into P(q) - if q < T
      have hsplit_sig : ∀ (ρ : Measure (ℝ × Vec3)) (hρ : IsCompactJointMeasure lamMin lamMax V ρ),
          ∫ p, (if T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2 then
            P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) else 0) ∂ρ =
          (∫ p, P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ) -
            thresholdErrTerm cfg T P ρ α δ := by
        intro ρ hρ
        have : IsFiniteMeasure ρ := hρ.isFinite
        unfold thresholdErrTerm
        have hcont : Continuous (fun p : ℝ × Vec3 => P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2)) :=
          P.continuous.comp (continuous_fst.mul ((continuous_snd.sub continuous_const).norm.pow 2))
        obtain ⟨Mb, hMb⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
          hcont.continuousOn
        have hint1 : Integrable (fun p : ℝ × Vec3 => P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2)) ρ := by
          refine Integrable.mono' (integrable_const Mb) hcont.aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hρ.support_subset] with x hx; exact hMb x hx
        have hint2 : Integrable (fun p : ℝ × Vec3 =>
            if p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2 < T then
              P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) else 0) ρ := by
          have hmeas : Measurable (fun p : ℝ × Vec3 =>
              if p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2 < T then
                P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) else 0) :=
            Measurable.ite (measurableSet_lt
              (measurable_fst.mul ((measurable_snd.sub measurable_const).norm.pow_const 2))
              measurable_const) hcont.measurable measurable_const
          refine Integrable.mono' (integrable_const (max 0 Mb)) hmeas.aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
          split_ifs
          · exact le_trans (hMb x hx) (le_max_right _ _)
          · simp
        rw [← integral_sub hint1 hint2]
        congr 1; funext p
        by_cases hle : T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2
        · simp only [hle, not_lt.mpr hle, ↓reduceIte, sub_zero]
        · simp only [hle, lt_of_not_ge hle, ↓reduceIte, sub_self]
      -- Expand thresholdMoment T U P (B_i · α δ)
      have hlin : ∀ (f g : ℝ → ℝ),
          IntegrableOn f (Set.Icc T U) volume → IntegrableOn g (Set.Icc T U) volume →
          thresholdMoment T U P (fun E => f E + g E) =
            thresholdMoment T U P f + thresholdMoment T U P g := by
        intro f g hf hg
        unfold thresholdMoment
        have hif : IntervalIntegrable (fun E => thresholdWeight P E * f E) volume T U := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hTU)]
          refine Integrable.bdd_mul (hf.mono_set Set.Ioc_subset_Icc_self) (c := Mw)
            ((thresholdWeight_continuousOn P hT).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
              measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
          exact hMw E (Set.Ioc_subset_Icc_self hE)
        have hig : IntervalIntegrable (fun E => thresholdWeight P E * g E) volume T U := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hTU)]
          refine Integrable.bdd_mul (hg.mono_set Set.Ioc_subset_Icc_self) (c := Mw)
            ((thresholdWeight_continuousOn P hT).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
              measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
          exact hMw E (Set.Ioc_subset_Icc_self hE)
        have hfg : (fun E => thresholdWeight P E * (f E + g E)) =
            fun E => thresholdWeight P E * f E + thresholdWeight P E * g E := by funext E; ring
        rw [hfg, intervalIntegral.integral_add hif hig]
      have hB1_mom : thresholdMoment T U P (fun E => B₁ E α δ) =
          thresholdMoment T U P B0₁ + thresholdMoment T U P (fun E => Ba₁ E α) +
          thresholdMoment T U P (fun E => Bs₁ E δ) + thresholdMoment T U P (fun E => Bm₁ E (δ - M α)) := by
        have hEq : (fun E => B₁ E α δ) = fun E => ((B0₁ E + Ba₁ E α) + Bs₁ E δ) + Bm₁ E (δ - M α) := by
          funext E; exact hdec₁ E α δ
        have h12 : IntegrableOn (fun E => B0₁ E + Ba₁ E α) (Set.Icc T U) volume := hB0₁i.add hBa₁α
        have h123 : IntegrableOn (fun E => (B0₁ E + Ba₁ E α) + Bs₁ E δ) (Set.Icc T U) volume := h12.add hBs₁δ
        rw [hEq, hlin (fun E => (B0₁ E + Ba₁ E α) + Bs₁ E δ) (fun E => Bm₁ E (δ - M α)) h123 hBm₁δ,
          hlin (fun E => B0₁ E + Ba₁ E α) (fun E => Bs₁ E δ) h12 hBs₁δ,
          hlin B0₁ (fun E => Ba₁ E α) hB0₁i hBa₁α]
      have hB2_mom : thresholdMoment T U P (fun E => B₂ E α δ) =
          thresholdMoment T U P B0₂ + thresholdMoment T U P (fun E => Ba₂ E α) +
          thresholdMoment T U P (fun E => Bs₂ E δ) + thresholdMoment T U P (fun E => Bm₂ E (δ - M α)) := by
        have hEq : (fun E => B₂ E α δ) = fun E => ((B0₂ E + Ba₂ E α) + Bs₂ E δ) + Bm₂ E (δ - M α) := by
          funext E; exact hdec₂ E α δ
        have h12 : IntegrableOn (fun E => B0₂ E + Ba₂ E α) (Set.Icc T U) volume := hB0₂i.add hBa₂α
        have h123 : IntegrableOn (fun E => (B0₂ E + Ba₂ E α) + Bs₂ E δ) (Set.Icc T U) volume := h12.add hBs₂δ
        rw [hEq, hlin (fun E => (B0₂ E + Ba₂ E α) + Bs₂ E δ) (fun E => Bm₂ E (δ - M α)) h123 hBm₂δ,
          hlin (fun E => B0₂ E + Ba₂ E α) (fun E => Bs₂ E δ) h12 hBs₂δ,
          hlin B0₂ (fun E => Ba₂ E α) hB0₂i hBa₂α]
      have hEqR : thresholdMoment T U P (fun E => recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) E α δ) =
          thresholdMoment T U P (fun E => recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) E α δ) := hQδ
      have hspec1 : (fun E => recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) E α δ) =
          fun E => recoilSpectrum (fun E => B₁ E α δ) ρ₁ E (twoCycleVel cfg α δ) := rfl
      have hspec2 : (fun E => recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) E α δ) =
          fun E => recoilSpectrum (fun E => B₂ E α δ) ρ₂ E (twoCycleVel cfg α δ) := rfl
      rw [hspec1, hspec2, h1, h2, hB1_mom, hB2_mom, hsplit_sig ρ₁ hρ₁, hsplit_sig ρ₂ hρ₂] at hEqR
      exact congrArg ((↑) : ℝ → ℂ) (by linarith)
    -- Take mδ Fourier mode in δ of both sides!
    -- Helper: integrability of errTerm in δ on [0, 2π]
    have hvc : Continuous (fun δ : ℝ => twoCycleVel cfg α δ) := by
      unfold twoCycleVel
      fun_prop
    have herr_int : ∀ (ρ : Measure (ℝ × Vec3)) (hρ : IsCompactJointMeasure lamMin lamMax V ρ),
        IntervalIntegrable (fun δ => ((thresholdErrTerm cfg T P ρ α δ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) volume 0 (2 * Real.pi) := by
      intro ρ hρ
      have : IsFiniteMeasure ρ := hρ.isFinite
      have hcontP : Continuous (fun p : (ℝ × Vec3) × ℝ =>
          P.eval (p.1.1 * ‖p.1.2 - twoCycleVel cfg α p.2‖ ^ 2)) :=
        P.continuous.comp ((continuous_fst.comp continuous_fst).mul
          ((((continuous_snd.comp continuous_fst).sub (hvc.comp continuous_snd)).norm).pow 2))
      have hmeas_err : Measurable (fun p : (ℝ × Vec3) × ℝ =>
          if p.1.1 * ‖p.1.2 - twoCycleVel cfg α p.2‖ ^ 2 < T then
            P.eval (p.1.1 * ‖p.1.2 - twoCycleVel cfg α p.2‖ ^ 2) else 0) := by
        have hq : Continuous (fun p : (ℝ × Vec3) × ℝ => p.1.1 * ‖p.1.2 - twoCycleVel cfg α p.2‖ ^ 2) :=
          (continuous_fst.comp continuous_fst).mul
            ((((continuous_snd.comp continuous_fst).sub (hvc.comp continuous_snd)).norm).pow 2)
        exact Measurable.ite (measurableSet_lt hq.measurable measurable_const) hcontP.measurable measurable_const
      obtain ⟨Mp, hMp⟩ := ((isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn hcontP.continuousOn
      have hprod_err : Integrable (fun p : (ℝ × Vec3) × ℝ =>
          if p.1.1 * ‖p.1.2 - twoCycleVel cfg α p.2‖ ^ 2 < T then
            P.eval (p.1.1 * ‖p.1.2 - twoCycleVel cfg α p.2‖ ^ 2) else 0) (ρ.prod μI) := by
        refine Integrable.mono' (integrable_const (max 0 Mp)) hmeas_err.aestronglyMeasurable ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_iff.mpr hρ.support_subset),
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p hp1 hp2
        split_ifs
        · exact le_trans (hMp p ⟨hp1, hp2⟩) (le_max_right _ _)
        · simp
      have hint_δ : Integrable (fun δ => thresholdErrTerm cfg T P ρ α δ) μI :=
        hprod_err.integral_prod_right
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
      have hcomm : Integrable (fun δ : ℝ => Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) *
          ((thresholdErrTerm cfg T P ρ α δ : ℝ) : ℂ)) μI := by
        refine Integrable.bdd_mul (hint_δ.ofReal) (c := 1)
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
        filter_upwards with δ
        have : -Complex.I * (mδ : ℂ) * (δ : ℂ) = (((-(mδ : ℝ) * δ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      exact hcomm.congr (Filter.Eventually.of_forall fun δ => mul_comm _ _)
    -- Helper: integrability of each term * exp(-i mδ δ) on [0, 2π]
    have hcont_exp : Continuous (fun δ : ℝ => Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hexp_norm : ∀ δ : ℝ, ‖Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))‖ = 1 := fun δ => by
      have : -Complex.I * (mδ : ℂ) * (δ : ℂ) = (((-(mδ : ℝ) * δ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hmul_exp_int : ∀ (f : ℝ → ℝ), IntegrableOn f (Set.Icc 0 (2 * Real.pi)) volume →
        IntervalIntegrable (fun δ => ((f δ : ℝ) : ℂ) * Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)))
          volume 0 (2 * Real.pi) := by
      intro f hf
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
      have hcomm : Integrable (fun δ : ℝ => Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) * ((f δ : ℝ) : ℂ))
          (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) := by
        refine Integrable.bdd_mul (hf.ofReal) (c := 1) hcont_exp.aestronglyMeasurable ?_
        filter_upwards with δ; rw [hexp_norm δ]
      exact hcomm.congr (Filter.Eventually.of_forall fun δ => mul_comm _ _)
    have hsig_cont : ∀ (ρ : Measure (ℝ × Vec3)) (hρ : IsCompactJointMeasure lamMin lamMax V ρ),
        Continuous (fun δ : ℝ => ((∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ : ℝ) : ℂ)) := by
      intro ρ hρ
      have : IsFiniteMeasure ρ := hρ.isFinite
      refine Complex.continuous_ofReal.comp ?_
      have hcontF : Continuous (fun p : ℝ × (ℝ × Vec3) =>
          P.eval (p.2.1 * ‖p.2.2 - twoCycleVel cfg α p.1‖ ^ 2)) :=
        P.continuous.comp ((continuous_fst.comp continuous_snd).mul
          ((((continuous_snd.comp continuous_snd).sub (hvc.comp continuous_fst)).norm).pow 2))
      refine continuous_iff_continuousAt.mpr fun δ₀ => ?_
      obtain ⟨Mb, hMb⟩ := ((isCompact_closedBall δ₀ 1).prod
        (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V))).exists_bound_of_continuousOn hcontF.continuousOn
      refine continuousAt_of_dominated (bound := fun _ => Mb) ?_ ?_ (integrable_const Mb) ?_
      · exact Filter.Eventually.of_forall fun δ =>
          (hcontF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [Metric.closedBall_mem_nhds δ₀ zero_lt_one] with δ hδ
        filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
        exact hMb (δ, x) ⟨hδ, hx⟩
      · exact Filter.Eventually.of_forall fun x =>
          (hcontF.comp (continuous_id.prodMk continuous_const)).continuousAt
    -- Periodicity shift of Bm Fourier mode: fourierCoeff2Pi (f (· - M α)) mδ = exp(-i mδ M α) * fourierCoeff2Pi f mδ
    have hBm_shift : ∀ (Bm : ℝ → ℝ → ℝ),
        (∀ E φ, Bm E (φ + 2 * Real.pi) = Bm E φ) →
        IntegrableOn (fun x : ℝ × ℝ => Bm x.1 x.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume →
        fourierCoeff2Pi (fun δ => ((thresholdMoment T U P (fun E => Bm E (δ - M α)) : ℝ) : ℂ)) mδ =
        fourierCoeff2Pi (fun φ => ((thresholdMoment T U P (fun E => Bm E φ) : ℝ) : ℂ)) mδ *
          Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ)) := by
      intro Bm hBmp hBmi
      unfold fourierCoeff2Pi
      have hper_g : Function.Periodic
          (fun φ : ℝ => ((thresholdMoment T U P (fun E => Bm E φ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (mδ : ℂ) * (φ : ℂ))) (2 * Real.pi) := by
        intro φ
        dsimp only
        have hBm_eq : (fun E => Bm E (φ + 2 * Real.pi)) = fun E => Bm E φ := funext fun E => hBmp E φ
        rw [hBm_eq]
        congr 1
        have hexp : Complex.exp (-Complex.I * (mδ : ℂ) * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (mδ : ℂ) * (φ : ℂ)) *
              Complex.exp ((-mδ : ℤ) * (2 * Real.pi * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      let g_bm : ℝ → ℂ := fun φ =>
        ((thresholdMoment T U P (fun E => Bm E φ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (mδ : ℂ) * (φ : ℂ))
      have hrewrite : (fun δ : ℝ => ((thresholdMoment T U P (fun E => Bm E (δ - M α)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) =
          fun δ => g_bm (δ - M α) * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ)) := by
        funext δ
        dsimp only [g_bm]
        symm
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have hshift : ∫ δ in (0 : ℝ)..(2 * Real.pi), g_bm (δ - M α) =
          ∫ φ in (0 - M α)..(2 * Real.pi - M α), g_bm φ :=
        intervalIntegral.integral_comp_sub_right g_bm (M α)
      have hper_eq : ∫ φ in (0 - M α)..(2 * Real.pi - M α), g_bm φ =
          ∫ φ in (0 : ℝ)..(2 * Real.pi), g_bm φ := by
        have h1 := hper_g.intervalIntegral_add_eq (0 - M α) 0
        have he1 : 0 - M α + 2 * Real.pi = 2 * Real.pi - M α := by ring
        have he2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
        rwa [he1, he2] at h1
      rw [hrewrite, intervalIntegral.integral_mul_const, hshift, hper_eq]
      dsimp only [g_bm]; ring
    -- Take fourierCoeff2Pi · mδ of the a.e. equality hδ_ae!
    have hfc_eq : fourierCoeff2Pi (fun δ =>
        ((thresholdMoment T U P B0₁ + thresholdMoment T U P (fun E => Ba₁ E α) +
          thresholdMoment T U P (fun E => Bs₁ E δ) + thresholdMoment T U P (fun E => Bm₁ E (δ - M α)) +
          (∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ₁) -
          thresholdErrTerm cfg T P ρ₁ α δ : ℝ) : ℂ)) mδ =
        fourierCoeff2Pi (fun δ =>
        ((thresholdMoment T U P B0₂ + thresholdMoment T U P (fun E => Ba₂ E α) +
          thresholdMoment T U P (fun E => Bs₂ E δ) + thresholdMoment T U P (fun E => Bm₂ E (δ - M α)) +
          (∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ₂) -
          thresholdErrTerm cfg T P ρ₂ α δ : ℝ) : ℂ)) mδ := by
      unfold fourierCoeff2Pi
      congr 1
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hδ_ae] with δ hδ
      rw [hδ]
    -- Expand both sides of hfc_eq using linearity of fourierCoeff2Pi
    have hfc_expand : ∀ (B0 : ℝ → ℝ) (Ba Bs Bm : ℝ → ℝ → ℝ) (ρ : Measure (ℝ × Vec3))
        (hρ : IsCompactJointMeasure lamMin lamMax V ρ)
        (hBmp : ∀ E φ, Bm E (φ + 2 * Real.pi) = Bm E φ)
        (hBsi : IntegrableOn (fun θ => thresholdMoment T U P (fun E => Bs E θ)) (Set.Icc 0 (2 * Real.pi)) volume)
        (hBmi : IntegrableOn (fun x : ℝ × ℝ => Bm x.1 x.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume)
        (hBmα : IntegrableOn (fun θ => thresholdMoment T U P (fun E => Bm E (θ - M α))) (Set.Icc 0 (2 * Real.pi)) volume),
        fourierCoeff2Pi (fun δ =>
          ((thresholdMoment T U P B0 + thresholdMoment T U P (fun E => Ba E α) +
            thresholdMoment T U P (fun E => Bs E δ) + thresholdMoment T U P (fun E => Bm E (δ - M α)) +
            (∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ) -
            thresholdErrTerm cfg T P ρ α δ : ℝ) : ℂ)) mδ =
        fourierCoeff2Pi (fun δ => ((thresholdMoment T U P (fun E => Bs E δ) : ℝ) : ℂ)) mδ +
        fourierCoeff2Pi (fun φ => ((thresholdMoment T U P (fun E => Bm E φ) : ℝ) : ℂ)) mδ *
          Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ)) +
        (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffOf ρ m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) -
        fourierCoeff2Pi (fun δ => ((thresholdErrTerm cfg T P ρ α δ : ℝ) : ℂ)) mδ := by
      intro B0 Ba Bs Bm ρ hρ hBmp hBsi hBmi hBmα
      set c₀ : ℂ := ((thresholdMoment T U P B0 + thresholdMoment T U P (fun E => Ba E α) : ℝ) : ℂ)
      have h1 : IntervalIntegrable (fun δ => c₀ * Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)))
          volume 0 (2 * Real.pi) := (continuous_const.mul hcont_exp).intervalIntegrable _ _
      have h2 := hmul_exp_int _ hBsi
      have h3 := hmul_exp_int _ hBmα
      have h4 : IntervalIntegrable (fun δ =>
          ((∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) volume 0 (2 * Real.pi) :=
        ((hsig_cont ρ hρ).mul hcont_exp).intervalIntegrable _ _
      have h5 := herr_int ρ hρ
      have hfun : (fun δ : ℝ =>
          ((thresholdMoment T U P B0 + thresholdMoment T U P (fun E => Ba E α) +
            thresholdMoment T U P (fun E => Bs E δ) + thresholdMoment T U P (fun E => Bm E (δ - M α)) +
            (∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ) -
            thresholdErrTerm cfg T P ρ α δ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) =
          fun δ : ℝ =>
            (((c₀ * Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) +
               ((thresholdMoment T U P (fun E => Bs E δ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) +
               ((thresholdMoment T U P (fun E => Bm E (δ - M α)) : ℝ) : ℂ) * Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) +
               ((∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ : ℝ) : ℂ) * Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) -
               ((thresholdErrTerm cfg T P ρ α δ : ℝ) : ℂ) * Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) := by
        funext δ; dsimp only [c₀]; push_cast; ring
      have hc0_fc : fourierCoeff2Pi (fun _ => c₀) mδ = 0 := by
        rw [fourierCoeff2Pi_const]; simp [hmδ_ne]
      conv_lhs => unfold fourierCoeff2Pi
      rw [hfun, intervalIntegral.integral_sub (((h1.add h2).add h3).add h4) h5,
        intervalIntegral.integral_add ((h1.add h2).add h3) h4,
        intervalIntegral.integral_add (h1.add h2) h3,
        intervalIntegral.integral_add h1 h2]
      rw [mul_sub, mul_add, mul_add, mul_add]
      change fourierCoeff2Pi (fun _ => c₀) mδ +
        fourierCoeff2Pi (fun δ => ((thresholdMoment T U P (fun E => Bs E δ) : ℝ) : ℂ)) mδ +
        fourierCoeff2Pi (fun δ => ((thresholdMoment T U P (fun E => Bm E (δ - M α)) : ℝ) : ℂ)) mδ +
        fourierCoeff2Pi (fun δ => ((∫ x, P.eval (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ : ℝ) : ℂ)) mδ -
        fourierCoeff2Pi (fun δ => ((thresholdErrTerm cfg T P ρ α δ : ℝ) : ℂ)) mδ = _
      rw [hc0_fc, zero_add, hBm_shift Bm hBmp hBmi, hpoly_mode ρ hρ α]
    rw [hfc_expand B0₁ Ba₁ Bs₁ Bm₁ ρ₁ hρ₁ hBm₁p hBs₁s.2 hBm₁i hBm₁α.2,
      hfc_expand B0₂ Ba₂ Bs₂ Bm₂ ρ₂ hρ₂ hBm₂p hBs₂s.2 hBm₂i hBm₂α.2] at hfc_eq
    -- Rearrange: Y α = fourierCoeff2Pi (errTerm ρ₁ - errTerm ρ₂) mδ
    have hY_eq : Y α = fourierCoeff2Pi (fun δ =>
        ((thresholdErrTerm cfg T P ρ₁ α δ - thresholdErrTerm cfg T P ρ₂ α δ : ℝ) : ℂ)) mδ := by
      have hPdiff_eq : Pdiff α =
          (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffOf ρ₁ m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) -
          (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffOf ρ₂ m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) := by
        dsimp only [Pdiff, pCoeffDiff]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      have herr_sub : fourierCoeff2Pi (fun δ =>
          ((thresholdErrTerm cfg T P ρ₁ α δ - thresholdErrTerm cfg T P ρ₂ α δ : ℝ) : ℂ)) mδ =
          fourierCoeff2Pi (fun δ => ((thresholdErrTerm cfg T P ρ₁ α δ : ℝ) : ℂ)) mδ -
          fourierCoeff2Pi (fun δ => ((thresholdErrTerm cfg T P ρ₂ α δ : ℝ) : ℂ)) mδ := by
        unfold fourierCoeff2Pi
        have hfn : (fun δ : ℝ =>
            ((thresholdErrTerm cfg T P ρ₁ α δ - thresholdErrTerm cfg T P ρ₂ α δ : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) =
            fun δ =>
              ((thresholdErrTerm cfg T P ρ₁ α δ : ℝ) : ℂ) * Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) -
              ((thresholdErrTerm cfg T P ρ₂ α δ : ℝ) : ℂ) * Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) := by
          funext δ; push_cast; ring
        rw [hfn, intervalIntegral.integral_sub (herr_int ρ₁ hρ₁) (herr_int ρ₂ hρ₂), mul_sub]
      rw [herr_sub]
      dsimp only [Y, cBs, dBm]
      rw [hPdiff_eq]
      linear_combination hfc_eq
    rw [hY_eq]
    unfold fourierCoeff2Pi
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hint_norm : ‖∫ δ in (0 : ℝ)..(2 * Real.pi),
        ((thresholdErrTerm cfg T P ρ₁ α δ - thresholdErrTerm cfg T P ρ₂ α δ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))‖ ≤ Emax * (2 * Real.pi) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Emax)
        (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun δ => ((thresholdErrTerm cfg T P ρ₁ α δ - thresholdErrTerm cfg T P ρ₂ α δ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)))
        (fun δ _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm δ, mul_one]
          exact hErr α δ)
      simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] using h1
    calc (2 * Real.pi)⁻¹ * ‖∫ δ in (0 : ℝ)..(2 * Real.pi),
            ((thresholdErrTerm cfg T P ρ₁ α δ - thresholdErrTerm cfg T P ρ₂ α δ : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))‖
        ≤ (2 * Real.pi)⁻¹ * (Emax * (2 * Real.pi)) := mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = Emax := by field_simp [show (2 * Real.pi : ℝ) ≠ 0 by positivity]
  -- Upgrade a.e. bound on [0, 2π] to EVERYWHERE on [0, 2π] by continuity of Y!
  have hY_cont : Continuous Y := by
    dsimp only [Y, Pdiff]
    exact ((continuous_finsetSum _ fun m _ => continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).add continuous_const).add
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hM.smooth.continuous))))
  have hY_all : ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖Y α‖ ≤ Emax := by
    intro α hα
    by_contra hgt
    push Not at hgt
    have hopen : IsOpen {t : ℝ | Emax < ‖Y t‖} := isOpen_lt continuous_const hY_cont.norm
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen α hgt
    have hsub : Set.Ioo (max 0 (α - ε)) (min (2 * Real.pi) (α + ε)) ⊆
        Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {t : ℝ | Emax < ‖Y t‖} := by
      intro t ht
      refine ⟨⟨le_trans (le_max_left _ _) (le_of_lt ht.1), le_trans (le_of_lt ht.2) (min_le_left _ _)⟩,
        hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 (α - ε), min_le_right (2 * Real.pi) (α + ε), ht.1, ht.2]
    have hlt : max 0 (α - ε) < min (2 * Real.pi) (α + ε) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by positivity, by linarith [hα.1]⟩, ⟨by linarith [hα.2], by linarith⟩⟩
    have hpos : 0 < volume (Set.Ioo (max 0 (α - ε)) (min (2 * Real.pi) (α + ε))) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    have hnull : volume (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {t : ℝ | Emax < ‖Y t‖}) = 0 := by
      rw [ae_iff] at hY_ae
      have hEq : {t : ℝ | ¬ ‖Y t‖ ≤ Emax} = {t : ℝ | Emax < ‖Y t‖} := by ext t; simp
      rw [hEq, Measure.restrict_apply (hopen.measurableSet)] at hY_ae
      simpa [Set.inter_comm] using hY_ae
    exact ne_of_gt hpos (measure_mono_null hsub hnull)
  refine ⟨pCoeffDiff, cBs, dBm, ?_, ?_, hY_all⟩
  · dsimp only [pCoeffDiff]; rw [hpCoeff_eq ρ₁, hpCoeff_eq ρ₂]
  · intro hstat
    obtain ⟨h1, h2, h3, h4⟩ := hstat_zero hstat
    have hzero_fc : ∀ (f : ℝ → ℝ → ℝ), (∀ E θ, f E θ = 0) →
        fourierCoeff2Pi (fun θ => ((thresholdMoment T U P (fun E => f E θ) : ℝ) : ℂ)) mδ = 0 := by
      intro f hf
      have h0 : (fun θ => ((thresholdMoment T U P (fun E => f E θ) : ℝ) : ℂ)) = fun _ => 0 := by
        funext θ; unfold thresholdMoment; simp [hf]
      rw [h0]; unfold fourierCoeff2Pi; simp
    constructor
    · dsimp only [cBs]; rw [hzero_fc Bs₁ h1, hzero_fc Bs₂ h3, sub_self]
    · dsimp only [dBm]; rw [hzero_fc Bm₁ h2, hzero_fc Bm₂ h4, sub_self]

/-- Mode recovery when the threshold truncation error vanishes identically (`Emax = 0`):
holds for EVERY `k > max p q'` on channel `s = 1` (and any `SmoothDegreeOneLift M`). -/
lemma threshold_poly_mode_eq_of_err_zero {cfg : TwoCycleConfig} {M : ℝ → ℝ} {lamMin lamMax V T U : ℝ}
    {ρ₁ ρ₂ : Measure (ℝ × Vec3)} {B₁ B₂ : ℝ → ℝ → ℝ → ℝ}
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hT : 0 < T) (hTU : T < U)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hM : SmoothDegreeOneLift M)
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hB₁ : AdditivePeriodicBg M T U B₁)
    (hB₂ : AdditivePeriodicBg M T U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure T U),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2)
    (k : ℕ) (P : Polynomial ℝ) (hPdeg : P.natDegree ≤ k) (hPT : P.eval T = 0)
    (p q' : ℕ) (hp : p < k) (hq' : q' < k)
    (hErr0 : ∀ α δ, thresholdErrTerm cfg T P ρ₁ α δ = 0 ∧ thresholdErrTerm cfg T P ρ₂ α δ = 0) :
    polyDeficitMode cfg 1 P ρ₁ k p q' = polyDeficitMode cfg 1 P ρ₂ k p q' := by
  obtain ⟨pCoeffDiff, cBs, dBm, hp_eq, _, hY_le⟩ :=
    threshold_poly_mode_core hlamMin hlam hV hT hTU hU hM hρ₁ hρ₂ hB₁ hB₂ hspec
      1 (Or.inr rfl) k P hPdeg hPT p q' hp hq' 0 le_rfl
      (fun α δ => by rw [(hErr0 α δ).1, (hErr0 α δ).2, sub_self, abs_zero])
  set κ : ℕ := k - q'
  have hκ_pos : 1 ≤ κ := by omega
  set l : ℤ := (k : ℤ) - (p : ℤ)
  have hl_ne : l ≠ 0 := by omega
  have hl_le : |l| ≤ k := by dsimp only [l]; rw [abs_of_pos (by omega)]; omega
  have hY0 : ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
        cBs + dBm * clockHarmonic M κ α = 0 := by
    intro α hα
    have h := hY_le α hα
    rw [norm_le_zero_iff] at h
    simpa [clockHarmonic] using h
  have hpdiff0 : pCoeffDiff l = 0 := by
    by_cases hnonaff : ∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂
    · have hrec := keplerProj_exact_recovery hM hnonaff k κ hκ_pos hl_ne hl_le pCoeffDiff cBs dBm
      have hproj0 : keplerProj M k κ l (fun α =>
          (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
            cBs + dBm * clockHarmonic M κ α) = 0 := by
        unfold keplerProj fourierCoeff2Pi l2Inner2Pi
        have h1 : ∫ α in (0 : ℝ)..(2 * Real.pi),
            ((∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
              cBs + dBm * clockHarmonic M κ α) *
              Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = 0 := by
          trans ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ)
          · refine intervalIntegral.integral_congr fun α hα => ?_
            rw [Set.uIcc_of_le (by positivity)] at hα; rw [hY0 α hα, zero_mul]
          · simp
        have h2 : ∫ α in (0 : ℝ)..(2 * Real.pi),
            starRingEnd ℂ (clockResidual M k κ α) *
              ((∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
                cBs + dBm * clockHarmonic M κ α) = 0 := by
          trans ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ)
          · refine intervalIntegral.integral_congr fun α hα => ?_
            rw [Set.uIcc_of_le (by positivity)] at hα; rw [hY0 α hα, mul_zero]
          · simp
        rw [h1, h2]; simp
      dsimp only at hrec; rw [hproj0] at hrec; exact hrec.symm
    · push Not at hnonaff
      have hderiv1 : ∀ α, deriv M α = 1 := by
        have hconst : ∀ α, deriv M α = deriv M 0 := fun α => hnonaff α 0
        have havg := smoothDegreeOneLift_avg_deriv hM
        simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at havg
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have h0 : deriv M 0 = 1 := by field_simp [hpi] at havg; linarith
        intro α; rw [hconst α, h0]
      have hM_aff : ∀ α, M α = α + M 0 := by
        intro α
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := α)
          (fun x _ => (hM.smooth.differentiable (by simp) x).hasDerivAt)
          ((hM.smooth.continuous_deriv (by simp)).intervalIntegrable 0 α)
        simp_rw [hderiv1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hftc
        linarith
      have hfc0 : fourierCoeff2Pi (fun α =>
          (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
            cBs + dBm * clockHarmonic M κ α) l = 0 := by
        unfold fourierCoeff2Pi
        have h1 : ∫ α in (0 : ℝ)..(2 * Real.pi),
            ((∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
              cBs + dBm * clockHarmonic M κ α) *
              Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = 0 := by
          trans ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ)
          · refine intervalIntegral.integral_congr fun α hα => ?_
            rw [Set.uIcc_of_le (by positivity)] at hα; rw [hY0 α hα, zero_mul]
          · simp
        rw [h1, mul_zero]
      have hfc_val : fourierCoeff2Pi (fun α =>
          (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
            cBs + dBm * clockHarmonic M κ α) l = pCoeffDiff l := by
        unfold fourierCoeff2Pi
        have hP_cont : Continuous (fun α : ℝ =>
            ∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) :=
          continuous_finsetSum _ fun _ _ => continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        have hg_cont : Continuous (fun α => dBm * clockHarmonic M κ α) :=
          continuous_const.mul (clockHarmonic_smooth hM κ).continuous
        have he_cont : Continuous (fun α : ℝ => Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        have hfn : (fun α : ℝ => ((∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
            cBs + dBm * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) =
            fun α : ℝ => ((∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) *
              Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) +
              cBs * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) +
              (dBm * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) := by funext α; ring
        have h1 : IntervalIntegrable (fun α : ℝ =>
            (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) *
              Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) volume 0 (2 * Real.pi) :=
          (hP_cont.mul he_cont).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun α : ℝ =>
            cBs * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) volume 0 (2 * Real.pi) :=
          (continuous_const.mul he_cont).intervalIntegrable _ _
        have h3 : IntervalIntegrable (fun α : ℝ =>
            (dBm * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) volume 0 (2 * Real.pi) :=
          (hg_cont.mul he_cont).intervalIntegrable _ _
        rw [hfn, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
          mul_add, mul_add]
        have hPc : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
            (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) *
              Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = pCoeffDiff l := by
          have hP_exp : ∀ α : ℝ,
              (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) *
                Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
              ∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m *
                (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) := by
            intro α; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [hP_exp]
          have hPm : ∀ m ∈ Finset.Icc (-(k : ℤ)) k, IntervalIntegrable
              (fun α : ℝ => pCoeffDiff m *
                (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))))
              volume 0 (2 * Real.pi) :=
            fun _ _ => (continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
              he_cont)).intervalIntegrable _ _
          rw [intervalIntegral.integral_finsetSum hPm, Finset.mul_sum]
          rw [Finset.sum_eq_single l]
          · rw [intervalIntegral.integral_const_mul, mul_left_comm]
            have he := fourierCoeff2Pi_exp l l; unfold fourierCoeff2Pi at he
            simp only [↓reduceIte] at he; rw [he, mul_one]
          · intro m _ hml
            rw [intervalIntegral.integral_const_mul, mul_left_comm]
            have he := fourierCoeff2Pi_exp m l; unfold fourierCoeff2Pi at he
            simp only [hml, ↓reduceIte] at he; rw [he, mul_zero]
          · intro h; exact absurd (Finset.mem_Icc.mpr (abs_le.mp hl_le)) h
        have hc0 : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
            cBs * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = 0 := by
          have h := fourierCoeff2Pi_const cBs l; unfold fourierCoeff2Pi at h; rw [h]; simp [hl_ne]
        have hd0 : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
            (dBm * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = 0 := by
          have hrew : ∀ α : ℝ,
              (dBm * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
              (dBm * Complex.exp (-Complex.I * (κ : ℂ) * (M 0 : ℂ))) *
                Complex.exp (Complex.I * ((-(κ : ℤ) - l : ℤ) : ℂ) * (α : ℂ)) := by
            intro α; unfold clockHarmonic; rw [hM_aff α]
            have hexp : Complex.exp (-Complex.I * (κ : ℂ) * ((α + M 0 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
                Complex.exp (-Complex.I * (κ : ℂ) * (M 0 : ℂ)) *
                  Complex.exp (Complex.I * ((-(κ : ℤ) - l : ℤ) : ℂ) * (α : ℂ)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
            rw [mul_assoc, hexp, ← mul_assoc]
          simp_rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_twoPi (-(κ : ℤ) - l)]
          have hne : -(κ : ℤ) - l ≠ 0 := by dsimp only [κ, l]; omega
          simp [hne]
        rw [hPc, hc0, hd0, add_zero, add_zero]
      rw [← hfc_val, hfc0]
  exact sub_eq_zero.mp (hp_eq.symm.trans hpdiff0)

/-- Uniform `O_M(Emax)` mode-difference bound across all three admissible `(C, s)` regimes of
Theorem 4(2) (anti-solar `C_-` with any clock, solar `C_+` with non-affine clock, or solar `C_+`
with stationary backgrounds). -/
lemma threshold_poly_mode_bound {cfg : TwoCycleConfig} {M : ℝ → ℝ} {lamMin lamMax V T U C : ℝ}
    {ρ₁ ρ₂ : Measure (ℝ × Vec3)} {B₁ B₂ : ℝ → ℝ → ℝ → ℝ}
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hT : 0 < T) (hTU : T < U)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hM : SmoothDegreeOneLift M)
    (hC : C = cfg.Cminus ∨
      (C = cfg.Cplus ∧ (∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂)) ∨
      (C = cfg.Cplus ∧ (∀ E α δ, B₁ E α δ = B₁ E 0 0 ∧ B₂ E α δ = B₂ E 0 0)))
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hB₁ : AdditivePeriodicBg M T U B₁)
    (hB₂ : AdditivePeriodicBg M T U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure T U),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) :
    ∃ (s : ℤ) (C_M : ℝ), (s = -1 ∨ s = 1) ∧ channelCoeff cfg s = C ∧ 0 < C_M ∧
      ∀ q' : ℕ, ∃ k₀ : ℕ, ∀ (k p : ℕ), k₀ ≤ k → p < k → q' < k →
        ∀ (P : Polynomial ℝ) (Emax : ℝ), P.natDegree ≤ k → P.eval T = 0 → 0 ≤ Emax →
          (∀ α δ, |thresholdErrTerm cfg T P ρ₁ α δ - thresholdErrTerm cfg T P ρ₂ α δ| ≤ Emax) →
          ‖polyDeficitMode cfg s P ρ₁ k p q' - polyDeficitMode cfg s P ρ₂ k p q'‖ ≤ C_M * Emax := by
  -- Helper: bound ‖fourierCoeff2Pi f l‖ ≤ Emax if ‖f α‖ ≤ Emax on [0, 2π]
  have hfc_bound : ∀ (f : ℝ → ℂ) (l : ℤ) (Emax : ℝ),
      (∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖f α‖ ≤ Emax) →
      ‖fourierCoeff2Pi f l‖ ≤ Emax := by
    intro f l Emax hf
    unfold fourierCoeff2Pi
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Emax)
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun α => f α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)))
      (fun α hα => by
        rw [Set.uIoc_of_le (by positivity)] at hα
        rw [norm_mul]
        have hexp : ‖Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))‖ = 1 := by
          have : -Complex.I * (l : ℂ) * (α : ℂ) = (((-(l : ℝ) * α : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
        exact hf α (Set.Ioc_subset_Icc_self hα))
    have h2 : ‖∫ α in (0 : ℝ)..(2 * Real.pi), f α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))‖ ≤
        Emax * (2 * Real.pi) := by simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] using h1
    calc (2 * Real.pi)⁻¹ * ‖∫ α in (0 : ℝ)..(2 * Real.pi), f α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))‖
        ≤ (2 * Real.pi)⁻¹ * (Emax * (2 * Real.pi)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Emax := by field_simp [show (2 * Real.pi : ℝ) ≠ 0 by positivity]
  -- Helper: √(l2NormSq2Pi f) ≤ Emax if ‖f α‖ ≤ Emax on [0, 2π] and Emax ≥ 0
  have hl2_bound : ∀ (f : ℝ → ℂ) (Emax : ℝ), Continuous f → 0 ≤ Emax →
      (∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖f α‖ ≤ Emax) →
      Real.sqrt (l2NormSq2Pi f) ≤ Emax := by
    intro f Emax hf hEmax0 hle
    refine Real.sqrt_le_iff.mpr ⟨hEmax0, ?_⟩
    unfold l2NormSq2Pi
    have hint : IntervalIntegrable (fun α => ‖f α‖ ^ 2) volume 0 (2 * Real.pi) :=
      (hf.norm.pow 2).intervalIntegrable _ _
    have hmono : ∫ α in (0 : ℝ)..(2 * Real.pi), ‖f α‖ ^ 2 ≤
        ∫ _ in (0 : ℝ)..(2 * Real.pi), Emax ^ 2 := by
      refine intervalIntegral.integral_mono_on (by positivity) hint intervalIntegrable_const fun α hα => ?_
      exact sq_le_sq' (by linarith [norm_nonneg (f α), hle α hα]) (hle α hα)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    calc (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖f α‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * Emax ^ 2) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = Emax ^ 2 := by field_simp [show (2 * Real.pi : ℝ) ≠ 0 by positivity]
  -- Split on the three cases of hC
  rcases hC with rfl | ⟨rfl, hnonaff⟩ | ⟨rfl, hstat⟩
  · -- Case 1: C = cfg.Cminus, s = 1
    by_cases hnonaff : ∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂
    · obtain ⟨C_M, hCM_pos, hCM⟩ := keplerProj_uniform_bound hM hnonaff
      refine ⟨1, C_M, Or.inr rfl, by simp [channelCoeff], hCM_pos, fun q' => ?_⟩
      obtain ⟨k₀, hk₀⟩ := hCM q'
      refine ⟨k₀, fun k p hk hp hq' P Emax hPdeg hPT hEmax0 hErr => ?_⟩
      obtain ⟨pCoeffDiff, cBs, dBm, hp_eq, _, hY_le⟩ :=
        threshold_poly_mode_core hlamMin hlam hV hT hTU hU hM hρ₁ hρ₂ hB₁ hB₂ hspec
          1 (Or.inr rfl) k P hPdeg hPT p q' hp hq' Emax hEmax0 hErr
      set κ : ℕ := k - q'
      set l : ℤ := (k : ℤ) - (p : ℤ)
      have hκ_pos : 1 ≤ κ := by omega
      have hl_ne : l ≠ 0 := by omega
      have hl_le : |l| ≤ k := by dsimp only [l]; rw [abs_of_pos (by omega)]; omega
      let Y : ℝ → ℂ := fun α =>
        (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
        cBs + dBm * clockHarmonic M κ α
      have hY_cont : Continuous Y :=
        ((continuous_finsetSum _ fun _ _ => continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).add continuous_const).add
          (continuous_const.mul (clockHarmonic_smooth hM κ).continuous)
      have hY_per : ∀ α, Y (α + 2 * Real.pi) = Y α := by
        intro α; dsimp only [Y]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_
          congr 1
          have hexp : Complex.exp (Complex.I * (m : ℂ) * ((α + 2 * Real.pi : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * Complex.exp ((m : ℤ) * (2 * Real.pi * Complex.I)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        · rw [clockHarmonic_periodic hM κ α]
      have hrec := keplerProj_exact_recovery hM hnonaff k κ hκ_pos hl_ne hl_le pCoeffDiff cBs dBm
      have hbound := hk₀ k hk hq' l hl_ne hl_le Y hY_cont hY_per
      have hY_le' : ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖Y α‖ ≤ Emax := fun α hα => by
        simpa [Y, clockHarmonic] using hY_le α hα
      rw [← hp_eq]
      calc ‖pCoeffDiff l‖ = ‖keplerProj M k κ l Y‖ := by rw [hrec]
        _ ≤ C_M * Real.sqrt (l2NormSq2Pi Y) := hbound
        _ ≤ C_M * Emax := mul_le_mul_of_nonneg_left (hl2_bound Y Emax hY_cont hEmax0 hY_le') (le_of_lt hCM_pos)
    · -- Affine M, s = 1: direct Fourier extraction gives C_M = 1!
      push Not at hnonaff
      have hderiv1 : ∀ α, deriv M α = 1 := by
        have hconst : ∀ α, deriv M α = deriv M 0 := fun α => hnonaff α 0
        have havg := smoothDegreeOneLift_avg_deriv hM
        simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at havg
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have h0 : deriv M 0 = 1 := by field_simp [hpi] at havg; linarith
        intro α; rw [hconst α, h0]
      have hM_aff : ∀ α, M α = α + M 0 := by
        intro α
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := α)
          (fun x _ => (hM.smooth.differentiable (by simp) x).hasDerivAt)
          ((hM.smooth.continuous_deriv (by simp)).intervalIntegrable 0 α)
        simp_rw [hderiv1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hftc
        linarith
      refine ⟨1, 1, Or.inr rfl, by simp [channelCoeff], zero_lt_one, fun q' => ⟨0, fun k p _ hp hq' P Emax hPdeg hPT hEmax0 hErr => ?_⟩⟩
      obtain ⟨pCoeffDiff, cBs, dBm, hp_eq, _, hY_le⟩ :=
        threshold_poly_mode_core hlamMin hlam hV hT hTU hU hM hρ₁ hρ₂ hB₁ hB₂ hspec
          1 (Or.inr rfl) k P hPdeg hPT p q' hp hq' Emax hEmax0 hErr
      set κ : ℕ := k - q'
      set l : ℤ := (k : ℤ) - (p : ℤ)
      have hl_ne : l ≠ 0 := by omega
      have hl_le : |l| ≤ k := by dsimp only [l]; rw [abs_of_pos (by omega)]; omega
      let Y : ℝ → ℂ := fun α =>
        (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
        cBs + dBm * clockHarmonic M κ α
      have hfc_val : fourierCoeff2Pi Y l = pCoeffDiff l := by
        unfold fourierCoeff2Pi
        have hP_cont : Continuous (fun α : ℝ =>
            ∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) :=
          continuous_finsetSum _ fun _ _ => continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        have hg_cont : Continuous (fun α => dBm * clockHarmonic M κ α) :=
          continuous_const.mul (clockHarmonic_smooth hM κ).continuous
        have he_cont : Continuous (fun α : ℝ => Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        have hfn : (fun α : ℝ => Y α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) =
            fun α : ℝ => ((∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) *
              Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) +
              cBs * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) +
              (dBm * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) := by funext α; dsimp only [Y]; ring
        have h1 : IntervalIntegrable (fun α : ℝ =>
            (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) *
              Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) volume 0 (2 * Real.pi) :=
          (hP_cont.mul he_cont).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun α : ℝ =>
            cBs * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) volume 0 (2 * Real.pi) :=
          (continuous_const.mul he_cont).intervalIntegrable _ _
        have h3 : IntervalIntegrable (fun α : ℝ =>
            (dBm * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) volume 0 (2 * Real.pi) :=
          (hg_cont.mul he_cont).intervalIntegrable _ _
        rw [hfn, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
          mul_add, mul_add]
        have hPc : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
            (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) *
              Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = pCoeffDiff l := by
          have hP_exp : ∀ α : ℝ,
              (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) *
                Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
              ∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m *
                (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) := by
            intro α; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [hP_exp]
          have hPm : ∀ m ∈ Finset.Icc (-(k : ℤ)) k, IntervalIntegrable
              (fun α : ℝ => pCoeffDiff m *
                (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))))
              volume 0 (2 * Real.pi) :=
            fun _ _ => (continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
              he_cont)).intervalIntegrable _ _
          rw [intervalIntegral.integral_finsetSum hPm, Finset.mul_sum]
          rw [Finset.sum_eq_single l]
          · rw [intervalIntegral.integral_const_mul, mul_left_comm]
            have he := fourierCoeff2Pi_exp l l; unfold fourierCoeff2Pi at he
            simp only [↓reduceIte] at he; rw [he, mul_one]
          · intro m _ hml
            rw [intervalIntegral.integral_const_mul, mul_left_comm]
            have he := fourierCoeff2Pi_exp m l; unfold fourierCoeff2Pi at he
            simp only [hml, ↓reduceIte] at he; rw [he, mul_zero]
          · intro h; exact absurd (Finset.mem_Icc.mpr (abs_le.mp hl_le)) h
        have hc0 : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
            cBs * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = 0 := by
          have h := fourierCoeff2Pi_const cBs l; unfold fourierCoeff2Pi at h; rw [h]; simp [hl_ne]
        have hd0 : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
            (dBm * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = 0 := by
          have hrew : ∀ α : ℝ,
              (dBm * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
              (dBm * Complex.exp (-Complex.I * (κ : ℂ) * (M 0 : ℂ))) *
                Complex.exp (Complex.I * ((-(κ : ℤ) - l : ℤ) : ℂ) * (α : ℂ)) := by
            intro α; unfold clockHarmonic; rw [hM_aff α]
            have hexp : Complex.exp (-Complex.I * (κ : ℂ) * ((α + M 0 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
                Complex.exp (-Complex.I * (κ : ℂ) * (M 0 : ℂ)) *
                  Complex.exp (Complex.I * ((-(κ : ℤ) - l : ℤ) : ℂ) * (α : ℂ)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
            rw [mul_assoc, hexp, ← mul_assoc]
          simp_rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_twoPi (-(κ : ℤ) - l)]
          have hne : -(κ : ℤ) - l ≠ 0 := by dsimp only [κ, l]; omega
          simp [hne]
        rw [hPc, hc0, hd0, add_zero, add_zero]
      rw [← hp_eq, ← hfc_val, one_mul]
      exact hfc_bound Y l Emax (fun α hα => by simpa [Y, clockHarmonic] using hY_le α hα)
  · -- Case 2: C = cfg.Cplus, s = -1, non-affine M: conjugate Y and apply keplerProj!
    obtain ⟨C_M, hCM_pos, hCM⟩ := keplerProj_uniform_bound hM hnonaff
    refine ⟨-1, C_M, Or.inl rfl, by simp [channelCoeff], hCM_pos, fun q' => ?_⟩
    obtain ⟨k₀, hk₀⟩ := hCM q'
    refine ⟨k₀, fun k p hk hp hq' P Emax hPdeg hPT hEmax0 hErr => ?_⟩
    obtain ⟨pCoeffDiff, cBs, dBm, hp_eq, _, hY_le⟩ :=
      threshold_poly_mode_core hlamMin hlam hV hT hTU hU hM hρ₁ hρ₂ hB₁ hB₂ hspec
        (-1) (Or.inl rfl) k P hPdeg hPT p q' hp hq' Emax hEmax0 hErr
    set κ : ℕ := k - q'
    set l : ℤ := (k : ℤ) - (p : ℤ)
    have hκ_pos : 1 ≤ κ := by omega
    have hnl_ne : -l ≠ 0 := by omega
    have hnl_le : |-l| ≤ k := by rw [abs_neg]; dsimp only [l]; rw [abs_of_pos (by omega)]; omega
    let pConj : ℤ → ℂ := fun m => starRingEnd ℂ (pCoeffDiff (-m))
    let Yc : ℝ → ℂ := fun α =>
      (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pConj m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
      starRingEnd ℂ cBs + starRingEnd ℂ dBm * clockHarmonic M κ α
    have hYc_eq : ∀ α : ℝ, Yc α = starRingEnd ℂ
        ((∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
          cBs + dBm * Complex.exp (-Complex.I * (((-1 : ℤ) * (κ : ℤ) : ℤ) : ℂ) * (M α : ℂ))) := by
      intro α
      dsimp only [Yc, pConj]
      rw [map_add, map_add, map_mul, map_sum]
      congr 1
      · congr 1
        refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        · intro m₁ _ m₂ _ h; omega
        · intro m hm; exact ⟨-m, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hm; omega), neg_neg m⟩
        · intro m _
          rw [map_mul, ← Complex.exp_conj]
          congr 2; simp [Complex.conj_I]
      · congr 1
        unfold clockHarmonic
        rw [← Complex.exp_conj]
        congr 1; simp [Complex.conj_I]
    have hYc_cont : Continuous Yc :=
      ((continuous_finsetSum _ fun _ _ => continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).add continuous_const).add
        (continuous_const.mul (clockHarmonic_smooth hM κ).continuous)
    have hYc_per : ∀ α, Yc (α + 2 * Real.pi) = Yc α := by
      intro α; dsimp only [Yc]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        have hexp : Complex.exp (Complex.I * (m : ℂ) * ((α + 2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * Complex.exp ((m : ℤ) * (2 * Real.pi * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · rw [clockHarmonic_periodic hM κ α]
    have hrec := keplerProj_exact_recovery hM hnonaff k κ hκ_pos hnl_ne hnl_le pConj (starRingEnd ℂ cBs) (starRingEnd ℂ dBm)
    have hbound := hk₀ k hk hq' (-l) hnl_ne hnl_le Yc hYc_cont hYc_per
    have hYc_le : ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖Yc α‖ ≤ Emax := fun α hα => by
      rw [hYc_eq α, RCLike.norm_conj]
      exact hY_le α hα
    rw [← hp_eq]
    calc ‖pCoeffDiff l‖ = ‖starRingEnd ℂ (pCoeffDiff l)‖ := (RCLike.norm_conj _).symm
      _ = ‖pConj (-l)‖ := by dsimp only [pConj]; rw [neg_neg]
      _ = ‖keplerProj M k κ (-l) Yc‖ := by rw [hrec]
      _ ≤ C_M * Real.sqrt (l2NormSq2Pi Yc) := hbound
      _ ≤ C_M * Emax := mul_le_mul_of_nonneg_left (hl2_bound Yc Emax hYc_cont hEmax0 hYc_le) (le_of_lt hCM_pos)
  · -- Case 3: C = cfg.Cplus, s = -1, stationary B₁, B₂: cBs = 0, dBm = 0, direct Fourier gives C_M = 1!
    refine ⟨-1, 1, Or.inl rfl, by simp [channelCoeff], zero_lt_one, fun q' => ⟨0, fun k p _ hp hq' P Emax hPdeg hPT hEmax0 hErr => ?_⟩⟩
    obtain ⟨pCoeffDiff, cBs, dBm, hp_eq, hcd0, hY_le⟩ :=
      threshold_poly_mode_core hlamMin hlam hV hT hTU hU hM hρ₁ hρ₂ hB₁ hB₂ hspec
        (-1) (Or.inl rfl) k P hPdeg hPT p q' hp hq' Emax hEmax0 hErr
    obtain ⟨hc0, hd0⟩ := hcd0 hstat
    set l : ℤ := (k : ℤ) - (p : ℤ)
    have hl_le : |l| ≤ k := by dsimp only [l]; rw [abs_of_pos (by omega)]; omega
    let Pdiff : ℝ → ℂ := fun α =>
      ∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))
    have hfc_val : fourierCoeff2Pi Pdiff l = pCoeffDiff l := by
      unfold fourierCoeff2Pi
      have hP_exp : ∀ α : ℝ,
          Pdiff α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
          ∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m *
            (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) := by
        intro α; dsimp only [Pdiff]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hP_exp]
      have hPm : ∀ m ∈ Finset.Icc (-(k : ℤ)) k, IntervalIntegrable
          (fun α : ℝ => pCoeffDiff m *
            (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))))
          volume 0 (2 * Real.pi) :=
        fun _ _ => (continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hPm, Finset.mul_sum]
      rw [Finset.sum_eq_single l]
      · rw [intervalIntegral.integral_const_mul, mul_left_comm]
        have he := fourierCoeff2Pi_exp l l; unfold fourierCoeff2Pi at he
        simp only [↓reduceIte] at he; rw [he, mul_one]
      · intro m _ hml
        rw [intervalIntegral.integral_const_mul, mul_left_comm]
        have he := fourierCoeff2Pi_exp m l; unfold fourierCoeff2Pi at he
        simp only [hml, ↓reduceIte] at he; rw [he, mul_zero]
      · intro h; exact absurd (Finset.mem_Icc.mpr (abs_le.mp hl_le)) h
    rw [← hp_eq, ← hfc_val, one_mul]
    exact hfc_bound Pdiff l Emax (fun α hα => by simpa [Pdiff, hc0, hd0] using hY_le α hα)

/-! ## Section 4: Stieltjes Transform and Poisson Approximate-Identity Inversion -/

/-- If two finite positive Borel measures on `[lamMin, lamMax]` have moment differences bounded by
`C₀ * R_cut ^ k` for all `k ≥ k₀` (`R_cut > 0`), then they agree identically on `(R_cut, ∞)`. -/
lemma measure_restrict_Ioi_eq_of_moments_exp_bound {lamMin lamMax R_cut C₀ : ℝ} {k₀ : ℕ}
    {M₁ M₂ : Measure ℝ} [IsFiniteMeasure M₁] [IsFiniteMeasure M₂]
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hR : 0 < R_cut) (hC₀ : 0 ≤ C₀)
    (hM₁ : M₁ (Set.Icc lamMin lamMax)ᶜ = 0) (hM₂ : M₂ (Set.Icc lamMin lamMax)ᶜ = 0)
    (hmom : ∀ k ≥ k₀, |∫ x, x ^ k ∂M₁ - ∫ x, x ^ k ∂M₂| ≤ C₀ * R_cut ^ k) :
    M₁.restrict (Set.Ioi R_cut) = M₂.restrict (Set.Ioi R_cut) := by
  let a : ℕ → ℝ := fun k => (∫ x, x ^ k ∂M₁) - (∫ x, x ^ k ∂M₂)
  let S : ℂ → ℂ := fun z => (∫ x, (z - (x : ℂ))⁻¹ ∂M₁) - (∫ x, (z - (x : ℂ))⁻¹ ∂M₂)
  let F : ℂ → ℂ := fun z => ∑' k : ℕ, (a k : ℂ) * z⁻¹ ^ (k + 1)
  let Ω : Set ℂ := {z : ℂ | R_cut < ‖z‖ ∧ 0 < z.im}
  -- Step 1: Ω is open and preconnected!
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hΩ_preconn : IsPreconnected Ω := by
    have hbox : IsPreconnected (Set.Ioi R_cut ×ˢ Set.Ioo (0 : ℝ) Real.pi) :=
      (convex_Ioi R_cut).isPreconnected.prod (convex_Ioo 0 Real.pi).isPreconnected
    have hcont : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Ioi R_cut ×ˢ Set.Ioo (0 : ℝ) Real.pi) :=
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn
    have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
        (Set.Ioi R_cut ×ˢ Set.Ioo (0 : ℝ) Real.pi) = Ω := by
      ext z
      constructor
      · rintro ⟨⟨r, θ⟩, ⟨hr, hθ0, hθpi⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_trans hR hr)),
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr
        · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.exp_ofReal_mul_I_im]
          exact mul_pos (lt_trans hR hr) (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi)
      · rintro ⟨hr, him⟩
        refine ⟨(‖z‖, z.arg), ⟨hr, ?_, Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt him))⟩,
          Complex.norm_mul_exp_arg_mul_I z⟩
        -- z.im > 0 implies 0 < z.arg
        have hsin := Complex.sin_arg z
        have hpos : 0 < Real.sin z.arg := by
          rw [hsin]; exact div_pos him (lt_trans hR hr)
        have hle := Complex.neg_pi_lt_arg z
        have hlt := Complex.arg_le_pi z
        by_contra hnp
        push Not at hnp
        have hsn : Real.sin z.arg ≤ 0 := by
          have : -Real.sin z.arg = Real.sin (-z.arg) := (Real.sin_neg z.arg).symm
          have hnn : 0 ≤ Real.sin (-z.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          linarith
        linarith
    rw [← himg]
    exact hbox.image _ hcont
  -- Step 2: Summability helper for |a k| * r⁻¹^(k+1) when r > R_cut
  have ha_summable : ∀ r : ℝ, R_cut < r → Summable (fun k : ℕ => |a k| * r⁻¹ ^ (k + 1)) := by
    intro r hr
    have hr0 : 0 < r := lt_trans hR hr
    have hq_lt : R_cut / r < 1 := (div_lt_one hr0).mpr hr
    have hq_nn : 0 ≤ R_cut / r := div_nonneg (le_of_lt hR) (le_of_lt hr0)
    have hgeom : Summable (fun k : ℕ => C₀ * r⁻¹ * (R_cut / r) ^ k) :=
      (summable_geometric_of_lt_one hq_nn hq_lt).mul_left (C₀ * r⁻¹)
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (by positivity)) ?_
      (hgeom.add (summable_of_ne_finset_zero (s := Finset.range k₀)
        (f := fun k => if k < k₀ then |a k| * r⁻¹ ^ (k + 1) else 0)
        (fun k hk => by simp [show ¬ k < k₀ from by simpa using hk])))
    intro k
    by_cases hk : k < k₀
    · simp only [hk, ↓reduceIte]
      have : 0 ≤ C₀ * r⁻¹ * (R_cut / r) ^ k := by positivity
      linarith
    · simp only [hk, ↓reduceIte, add_zero]
      push Not at hk
      calc |a k| * r⁻¹ ^ (k + 1)
          ≤ (C₀ * R_cut ^ k) * r⁻¹ ^ (k + 1) := mul_le_mul_of_nonneg_right (hmom k hk) (by positivity)
        _ = C₀ * r⁻¹ * (R_cut / r) ^ k := by rw [pow_succ, div_pow, div_eq_mul_inv]; ring
  -- Step 3: F is DifferentiableOn ℂ F Ω (hence AnalyticOnNhd ℂ F Ω)
  have hF_an : AnalyticOnNhd ℂ F Ω := by
    have hdiff : DifferentiableOn ℂ F Ω := by
      intro z₀ hz₀
      have hz₀_gt : R_cut < ‖z₀‖ := hz₀.1
      set r := (R_cut + ‖z₀‖) / 2
      have hRr : R_cut < r := by dsimp only [r]; linarith
      have hrz₀ : r < ‖z₀‖ := by dsimp only [r]; linarith
      have hr0 : 0 < r := lt_trans hR hRr
      set U_r : Set ℂ := {z : ℂ | r < ‖z‖}
      have hUr_open : IsOpen U_r := isOpen_lt continuous_const continuous_norm
      have hdiff_Ur : DifferentiableOn ℂ F U_r := by
        refine Complex.differentiableOn_tsum_of_summable_norm (ha_summable r hRr) ?_ hUr_open ?_
        · intro k
          exact (differentiableOn_const _).mul
            ((differentiableOn_inv.mono (fun z hz => show z ≠ 0 from norm_pos_iff.mp (lt_trans hr0 hz))).pow (k + 1))
        · intro k w hw
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr0 (le_of_lt hw)) (k + 1)
      exact (hdiff_Ur.differentiableAt (hUr_open.mem_nhds hrz₀)).differentiableWithinAt
    exact hdiff.analyticOnNhd hΩ_open
  -- Step 4: S is DifferentiableOn ℂ S Ω (hence AnalyticOnNhd ℂ S Ω)
  have hS_an : AnalyticOnNhd ℂ S Ω := by
    have hStieltjes_diff : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        DifferentiableOn ℂ (fun z : ℂ => ∫ x, (z - (x : ℂ))⁻¹ ∂μ) Ω := by
      intro μ _ z₀ hz₀
      set ε := z₀.im / 2
      have hε : 0 < ε := half_pos hz₀.2
      have hball_mem : Metric.ball z₀ ε ∈ nhds z₀ := Metric.ball_mem_nhds z₀ hε
      have hsub_im : ∀ z ∈ Metric.ball z₀ ε, ε < z.im := by
        intro z hz
        rw [Metric.mem_ball, Complex.dist_eq] at hz
        have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
          simpa using Complex.abs_im_le_norm (z - z₀)
        have hlt := (abs_lt.mp (lt_of_le_of_lt him hz)).1
        dsimp only [ε] at hlt ⊢; linarith
      have hne_z : ∀ z ∈ Metric.ball z₀ ε, ∀ x : ℝ, z - (x : ℂ) ≠ 0 := by
        intro z hz x heq
        have := congrArg Complex.im heq
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
        linarith [hsub_im z hz]
      have hnorm_ge : ∀ z ∈ Metric.ball z₀ ε, ∀ x : ℝ, ε ≤ ‖z - (x : ℂ)‖ := by
        intro z hz x
        have him : |z.im| ≤ ‖z - (x : ℂ)‖ := by
          have := Complex.abs_im_le_norm (z - (x : ℂ))
          simpa using this
        rw [abs_of_pos (lt_trans hε (hsub_im z hz))] at him
        exact le_of_lt (lt_of_lt_of_le (hsub_im z hz) him)
      have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
        (F := fun (z : ℂ) (x : ℝ) => (z - (x : ℂ))⁻¹)
        (F' := fun (z : ℂ) (x : ℝ) => -((z - (x : ℂ)) ^ 2)⁻¹)
        (bound := fun _ => (ε ^ 2)⁻¹)
        hball_mem
        (Filter.Eventually.of_forall fun z =>
          ((continuous_const.sub Complex.continuous_ofReal).measurable.inv).aestronglyMeasurable)
        (by
          refine Integrable.mono' (integrable_const ε⁻¹)
            ((continuous_const.sub Complex.continuous_ofReal).measurable.inv).aestronglyMeasurable ?_
          filter_upwards with x
          rw [norm_inv]
          exact inv_anti₀ hε (hnorm_ge z₀ (Metric.mem_ball_self hε) x))
        ((((continuous_const.sub Complex.continuous_ofReal).pow 2).measurable.inv.neg).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x z hz => by
          rw [norm_neg, norm_inv, norm_pow]
          exact inv_anti₀ (pow_pos hε 2) (pow_le_pow_left₀ (le_of_lt hε) (hnorm_ge z hz x) 2))
        (integrable_const _)
        (Filter.Eventually.of_forall fun x z hz => by
          have hd : HasDerivAt (fun w : ℂ => w - (x : ℂ)) 1 z := (hasDerivAt_id z).sub_const _
          simpa [neg_div, one_div] using hd.fun_inv (hne_z z hz x))
      exact hderiv.2.differentiableAt.differentiableWithinAt
    exact ((hStieltjes_diff M₁).sub (hStieltjes_diff M₂)).analyticOnNhd hΩ_open
  -- Step 5: S = F on {z ∈ Ω | lamMax < ‖z‖} via geometric series + Fubini
  have hSF_far : ∀ z ∈ Ω, lamMax < ‖z‖ → S z = F z := by
    intro z hz hzl
    have hlamMax0 : 0 < lamMax := lt_trans hlamMin hlam
    have hz_pos : 0 < ‖z‖ := lt_trans hlamMax0 hzl
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hser : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ (Set.Icc lamMin lamMax)ᶜ = 0 →
        ∫ x, (z - (x : ℂ))⁻¹ ∂μ = ∑' k : ℕ, ((∫ x, x ^ k ∂μ : ℝ) : ℂ) * z⁻¹ ^ (k + 1) := by
      intro μ _ hμ
      have hgeom_eq : ∀ᵐ (x : ℝ) ∂μ, (z - (x : ℂ))⁻¹ = ∑' k : ℕ, (x : ℂ) ^ k * z⁻¹ ^ (k + 1) := by
        filter_upwards [ae_iff.mpr hμ] with x hx
        have hr_lt : ‖(x : ℂ) * z⁻¹‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hlamMin hx.1)),
            norm_inv, ← div_eq_mul_inv, div_lt_one hz_pos]
          exact lt_of_le_of_lt hx.2 hzl
        have hsum := (hasSum_geometric_of_norm_lt_one hr_lt).mul_left z⁻¹
        have hval : z⁻¹ * (1 - (x : ℂ) * z⁻¹)⁻¹ = (z - (x : ℂ))⁻¹ := by
          have h1 : 1 - (x : ℂ) * z⁻¹ = (z - (x : ℂ)) * z⁻¹ := by field_simp [hz_ne]
          rw [h1, mul_inv, inv_inv]; field_simp [hz_ne]
        rw [← hval, ← hsum.tsum_eq]
        congr 1; funext k; rw [mul_pow, pow_succ]; ring
      rw [integral_congr_ae hgeom_eq]
      have htsum_eq : ∫ x, (∑' k : ℕ, (x : ℂ) ^ k * z⁻¹ ^ (k + 1)) ∂μ =
          ∑' k : ℕ, ∫ x, (x : ℂ) ^ k * z⁻¹ ^ (k + 1) ∂μ := by
        refine MeasureTheory.integral_tsum
          (fun k => ((Complex.continuous_ofReal.pow k).mul continuous_const).aestronglyMeasurable) ?_
        have hbd : ∀ k : ℕ, ∫⁻ x, ‖(x : ℂ) ^ k * z⁻¹ ^ (k + 1)‖ₑ ∂μ ≤
            μ Set.univ * ENNReal.ofReal (‖z‖⁻¹ * (lamMax / ‖z‖) ^ k) := by
          intro k
          have hle : ∀ᵐ (x : ℝ) ∂μ, ‖(x : ℂ) ^ k * z⁻¹ ^ (k + 1)‖ₑ ≤
              ENNReal.ofReal (‖z‖⁻¹ * (lamMax / ‖z‖) ^ k) := by
            filter_upwards [ae_iff.mpr hμ] with x hx
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hlamMin hx.1)),
              norm_pow, norm_inv, pow_succ, div_pow, div_eq_mul_inv, inv_pow]
            have hxk : x ^ k ≤ lamMax ^ k := pow_le_pow_left₀ (le_of_lt (lt_of_lt_of_le hlamMin hx.1)) hx.2 k
            have hinv0 : 0 ≤ (‖z‖ ^ k)⁻¹ * ‖z‖⁻¹ := by positivity
            calc x ^ k * ((‖z‖ ^ k)⁻¹ * ‖z‖⁻¹)
                ≤ lamMax ^ k * ((‖z‖ ^ k)⁻¹ * ‖z‖⁻¹) := mul_le_mul_of_nonneg_right hxk hinv0
              _ = ‖z‖⁻¹ * (lamMax ^ k * (‖z‖ ^ k)⁻¹) := by ring
          calc ∫⁻ x, ‖(x : ℂ) ^ k * z⁻¹ ^ (k + 1)‖ₑ ∂μ
              ≤ ∫⁻ _, ENNReal.ofReal (‖z‖⁻¹ * (lamMax / ‖z‖) ^ k) ∂μ := lintegral_mono_ae hle
            _ = ENNReal.ofReal (‖z‖⁻¹ * (lamMax / ‖z‖) ^ k) * μ Set.univ := lintegral_const _
            _ = μ Set.univ * ENNReal.ofReal (‖z‖⁻¹ * (lamMax / ‖z‖) ^ k) := mul_comm _ _
        have hsum_fin : ∑' k : ℕ, μ Set.univ * ENNReal.ofReal (‖z‖⁻¹ * (lamMax / ‖z‖) ^ k) ≠ ⊤ := by
          rw [ENNReal.tsum_mul_left]
          refine ENNReal.mul_ne_top (measure_ne_top μ Set.univ) ?_
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hz_pos).mpr hzl)).mul_left ‖z‖⁻¹)]
          exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top hsum_fin (ENNReal.tsum_le_tsum hbd)
      rw [htsum_eq]
      congr 1; funext k
      rw [integral_mul_const, ofReal_integral]; congr 1
      congr 1; funext x; push_cast; rfl
    -- Subtract the two summable series
    have hs1 : Summable (fun k : ℕ => ((∫ x, x ^ k ∂M₁ : ℝ) : ℂ) * z⁻¹ ^ (k + 1)) := by
      refine Summable.of_norm ?_
      have hgeom := (summable_geometric_of_lt_one (by positivity) ((div_lt_one hz_pos).mpr hzl)).mul_left
        ((M₁ Set.univ).toReal * ‖z‖⁻¹)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv]
      have hint_le : |∫ x, x ^ k ∂M₁| ≤ (M₁ Set.univ).toReal * lamMax ^ k := by
        calc |∫ x, x ^ k ∂M₁| ≤ ∫ x, |x ^ k| ∂M₁ := abs_integral_le_integral_abs
          _ ≤ ∫ _, lamMax ^ k ∂M₁ := by
              refine integral_mono_ae (by
                refine Integrable.mono' (integrable_const (lamMax ^ k))
                  (continuous_pow k).abs.aestronglyMeasurable ?_
                filter_upwards [ae_iff.mpr hM₁] with x hx
                rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (pow_nonneg (le_of_lt (lt_of_lt_of_le hlamMin hx.1)) k)]
                exact pow_le_pow_left₀ (le_of_lt (lt_of_lt_of_le hlamMin hx.1)) hx.2 k)
                (integrable_const _) ?_
              filter_upwards [ae_iff.mpr hM₁] with x hx
              rw [abs_of_nonneg (pow_nonneg (le_of_lt (lt_of_lt_of_le hlamMin hx.1)) k)]
              exact pow_le_pow_left₀ (le_of_lt (lt_of_lt_of_le hlamMin hx.1)) hx.2 k
          _ = (M₁ Set.univ).toReal * lamMax ^ k := by simp [Measure.real]
      calc |∫ x, x ^ k ∂M₁| * ‖z‖⁻¹ ^ (k + 1)
          ≤ ((M₁ Set.univ).toReal * lamMax ^ k) * ‖z‖⁻¹ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hint_le (by positivity)
        _ = (M₁ Set.univ).toReal * ‖z‖⁻¹ * (lamMax / ‖z‖) ^ k := by
            rw [pow_succ, div_pow, div_eq_mul_inv]; ring
    have hs2 : Summable (fun k : ℕ => ((∫ x, x ^ k ∂M₂ : ℝ) : ℂ) * z⁻¹ ^ (k + 1)) := by
      refine Summable.of_norm ?_
      have hgeom := (summable_geometric_of_lt_one (by positivity) ((div_lt_one hz_pos).mpr hzl)).mul_left
        ((M₂ Set.univ).toReal * ‖z‖⁻¹)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv]
      have hint_le : |∫ x, x ^ k ∂M₂| ≤ (M₂ Set.univ).toReal * lamMax ^ k := by
        calc |∫ x, x ^ k ∂M₂| ≤ ∫ x, |x ^ k| ∂M₂ := abs_integral_le_integral_abs
          _ ≤ ∫ _, lamMax ^ k ∂M₂ := by
              refine integral_mono_ae (by
                refine Integrable.mono' (integrable_const (lamMax ^ k))
                  (continuous_pow k).abs.aestronglyMeasurable ?_
                filter_upwards [ae_iff.mpr hM₂] with x hx
                rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (pow_nonneg (le_of_lt (lt_of_lt_of_le hlamMin hx.1)) k)]
                exact pow_le_pow_left₀ (le_of_lt (lt_of_lt_of_le hlamMin hx.1)) hx.2 k)
                (integrable_const _) ?_
              filter_upwards [ae_iff.mpr hM₂] with x hx
              rw [abs_of_nonneg (pow_nonneg (le_of_lt (lt_of_lt_of_le hlamMin hx.1)) k)]
              exact pow_le_pow_left₀ (le_of_lt (lt_of_lt_of_le hlamMin hx.1)) hx.2 k
          _ = (M₂ Set.univ).toReal * lamMax ^ k := by simp [Measure.real]
      calc |∫ x, x ^ k ∂M₂| * ‖z‖⁻¹ ^ (k + 1)
          ≤ ((M₂ Set.univ).toReal * lamMax ^ k) * ‖z‖⁻¹ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hint_le (by positivity)
        _ = (M₂ Set.univ).toReal * ‖z‖⁻¹ * (lamMax / ‖z‖) ^ k := by
            rw [pow_succ, div_pow, div_eq_mul_inv]; ring
    dsimp only [S, F, a]
    rw [hser M₁ hM₁, hser M₂ hM₂, ← hs1.tsum_sub hs2]
    congr 1; funext k; push_cast; ring
  -- Step 6: Identity theorem gives S = F on all of Ω!
  have hSF_all : Set.EqOn S F Ω := by
    set z₁ : ℂ := ((max lamMax R_cut + 1 : ℝ) : ℂ) * Complex.I
    have hz₁_im : 0 < z₁.im := by
      simp only [z₁, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      linarith [le_max_right lamMax R_cut]
    have hz₁_norm : ‖z₁‖ = max lamMax R_cut + 1 := by
      simp only [z₁, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by linarith [le_max_right lamMax R_cut] : 0 ≤ max lamMax R_cut + 1)]
    have hz₁_mem : z₁ ∈ Ω := ⟨by rw [hz₁_norm]; linarith [le_max_right lamMax R_cut], hz₁_im⟩
    have hfar_open : IsOpen ({z : ℂ | lamMax < ‖z‖} ∩ Ω) :=
      (isOpen_lt continuous_const continuous_norm).inter hΩ_open
    have hz₁_far : z₁ ∈ {z : ℂ | lamMax < ‖z‖} ∩ Ω :=
      ⟨show lamMax < ‖z₁‖ by rw [hz₁_norm]; linarith [le_max_left lamMax R_cut], hz₁_mem⟩
    have hev : S =ᶠ[nhds z₁] F :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨_, hfar_open.mem_nhds hz₁_far, fun z hz => hSF_far z hz.2 hz.1⟩
    exact hS_an.eqOn_of_preconnected_of_eventuallyEq hF_an hΩ_preconn hz₁_mem hev
  -- Step 7: For any continuous ψ supported in [u, v] ⊂ (R_cut, ∞), ∫ ψ dM₁ = ∫ ψ dM₂ via Poisson limit!
  have htest_eq : ∀ (u v : ℝ) (ψ : ℝ → ℝ), R_cut < u → u < v → Continuous ψ →
      (∀ x ∉ Set.Icc u v, ψ x = 0) → ∫ x, ψ x ∂M₁ = ∫ x, ψ x ∂M₂ := by
    intro u v ψ hu huv hψ_cont hψ_supp
    have hu0 : 0 < u := lt_trans hR hu
    obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont.continuousOn
    have hMψ0 : 0 ≤ Mψ := le_trans (norm_nonneg _) (hMψ u ⟨le_rfl, le_of_lt huv⟩)
    have hψ_bdd : ∀ x : ℝ, |ψ x| ≤ Mψ := fun x => by
      by_cases hx : x ∈ Set.Icc u v
      · simpa [Real.norm_eq_abs] using hMψ x hx
      · rw [hψ_supp x hx, abs_zero]; exact hMψ0
    -- Poisson kernel limit for any finite measure μ
    have hPois_lim : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        Filter.Tendsto
          (fun n : ℕ =>
            (Real.pi)⁻¹ * ∫ x in u..v, ψ x *
              ∫ t, (((n : ℝ) + 1)⁻¹ / ((x - t) ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2)) ∂μ)
          Filter.atTop (nhds (∫ t, ψ t ∂μ)) := by
      intro μ _
      -- First rewrite each n via Fubini to ∫ t, K_n(t) ∂μ
      have hrew : ∀ n : ℕ,
          (Real.pi)⁻¹ * ∫ x in u..v, ψ x *
            ∫ t, (((n : ℝ) + 1)⁻¹ / ((x - t) ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2)) ∂μ =
          ∫ t, ((Real.pi)⁻¹ * ∫ y : ℝ, ψ (t + ((n : ℝ) + 1)⁻¹ * y) * (1 + y ^ 2)⁻¹) ∂μ := by
        intro n
        set ε : ℝ := ((n : ℝ) + 1)⁻¹
        have hε : 0 < ε := by positivity
        set μuv : Measure ℝ := volume.restrict (Set.Ioc u v)
        have : IsFiniteMeasure μuv := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have hcontK : Continuous (fun p : ℝ × ℝ => ψ p.1 * (ε / ((p.1 - p.2) ^ 2 + ε ^ 2))) :=
          (hψ_cont.comp continuous_fst).mul
            (continuous_const.div (((continuous_fst.sub continuous_snd).pow 2).add continuous_const)
              fun p => by positivity)
        have hintP : Integrable (fun p : ℝ × ℝ => ψ p.1 * (ε / ((p.1 - p.2) ^ 2 + ε ^ 2))) (μuv.prod μ) := by
          refine Integrable.mono' (integrable_const (Mψ / ε)) hcontK.aestronglyMeasurable ?_
          filter_upwards with p
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
          have hden : ε ^ 2 ≤ (p.1 - p.2) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
          have hfrac : ε / ((p.1 - p.2) ^ 2 + ε ^ 2) ≤ ε⁻¹ := by
            calc ε / ((p.1 - p.2) ^ 2 + ε ^ 2) ≤ ε / ε ^ 2 :=
                  div_le_div_of_nonneg_left (le_of_lt hε) (pow_pos hε 2) hden
              _ = ε⁻¹ := by field_simp [ne_of_gt hε]
          calc |ψ p.1| * (ε / ((p.1 - p.2) ^ 2 + ε ^ 2)) ≤ Mψ * ε⁻¹ :=
                mul_le_mul (hψ_bdd p.1) hfrac (by positivity) hMψ0
            _ = Mψ / ε := (div_eq_mul_inv Mψ ε).symm
        rw [intervalIntegral.integral_of_le (le_of_lt huv)]
        have hpull : ∫ x, ψ x * ∫ t, (ε / ((x - t) ^ 2 + ε ^ 2)) ∂μ ∂μuv =
            ∫ x, ∫ t, ψ x * (ε / ((x - t) ^ 2 + ε ^ 2)) ∂μ ∂μuv := by
          congr 1; funext x; rw [integral_const_mul]
        rw [hpull, integral_integral_swap hintP, ← integral_const_mul]
        congr 1; funext t
        congr 1
        -- Extend integral from Ioc u v to all of ℝ (since ψ = 0 outside [u, v])
        have hext : ∫ x, ψ x * (ε / ((x - t) ^ 2 + ε ^ 2)) ∂μuv =
            ∫ x : ℝ, ψ x * (ε / ((x - t) ^ 2 + ε ^ 2)) := by
          rw [← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae ?_
          have hne_u : ∀ᵐ x : ℝ ∂volume, x ≠ u := ae_iff.mpr (by simp)
          filter_upwards [hne_u] with x hxu
          by_cases hx : x ∈ Set.Ioc u v
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx]
            have hnot : x ∉ Set.Icc u v := fun h => hx ⟨lt_of_le_of_ne h.1 hxu.symm, h.2⟩
            rw [hψ_supp x hnot, zero_mul]
        rw [hext]
        -- Change variables x = t + ε * y
        rw [← integral_add_left_eq_self (fun x => ψ x * (ε / ((x - t) ^ 2 + ε ^ 2))) t]
        simp only [add_sub_cancel_left]
        have hscale := Measure.integral_comp_mul_left
          (fun x : ℝ => ψ (t + x) * (ε / (x ^ 2 + ε ^ 2))) ε
        have hscale' : ∫ y : ℝ, ψ (t + ε * y) * (ε / ((ε * y) ^ 2 + ε ^ 2)) =
            |ε⁻¹| * ∫ x : ℝ, ψ (t + x) * (ε / (x ^ 2 + ε ^ 2)) := by
          simpa [smul_eq_mul] using hscale
        rw [abs_of_pos (inv_pos.mpr hε)] at hscale'
        have hsimp : (fun y : ℝ => ψ (t + ε * y) * (1 + y ^ 2)⁻¹) =
            fun y : ℝ => ε * (ψ (t + ε * y) * (ε / ((ε * y) ^ 2 + ε ^ 2))) := by
          funext y
          have hε_ne : ε ≠ 0 := ne_of_gt hε
          have hden : (ε * y) ^ 2 + ε ^ 2 = ε ^ 2 * (1 + y ^ 2) := by ring
          rw [hden]; field_simp [hε_ne, show (1 + y ^ 2 : ℝ) ≠ 0 by positivity]
        rw [hsimp, integral_const_mul, hscale', ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), one_mul]
      simp_rw [hrew]
      -- Dominated convergence over μ with constant bound Mψ!
      refine tendsto_integral_of_dominated_convergence (fun _ => Mψ) ?_ (integrable_const Mψ) ?_ ?_
      · intro n
        set ε : ℝ := ((n : ℝ) + 1)⁻¹
        have hcont_t : Continuous (fun t : ℝ => (Real.pi)⁻¹ * ∫ y : ℝ, ψ (t + ε * y) * (1 + y ^ 2)⁻¹) := by
          refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t₀ => ?_)
          refine continuousAt_of_dominated (bound := fun y => Mψ * (1 + y ^ 2)⁻¹) ?_ ?_
            (integrable_inv_one_add_sq.const_mul Mψ) ?_
          · exact Filter.Eventually.of_forall fun t =>
              ((hψ_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
                ((continuous_const.add (continuous_id.pow 2)).inv₀ fun y => by dsimp; positivity)).aestronglyMeasurable
          · exact Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun y => by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ (1 + y ^ 2)⁻¹ by positivity)]
              exact mul_le_mul_of_nonneg_right (hψ_bdd _) (by positivity)
          · exact Filter.Eventually.of_forall fun y =>
              ((hψ_cont.comp (continuous_id.add continuous_const)).mul continuous_const).continuousAt
        exact hcont_t.aestronglyMeasurable
      · intro n
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
        have hbd : |∫ y : ℝ, ψ (t + ((n : ℝ) + 1)⁻¹ * y) * (1 + y ^ 2)⁻¹| ≤ Mψ * Real.pi := by
          calc |∫ y : ℝ, ψ (t + ((n : ℝ) + 1)⁻¹ * y) * (1 + y ^ 2)⁻¹|
              ≤ ∫ y : ℝ, |ψ (t + ((n : ℝ) + 1)⁻¹ * y) * (1 + y ^ 2)⁻¹| := abs_integral_le_integral_abs
            _ ≤ ∫ y : ℝ, Mψ * (1 + y ^ 2)⁻¹ := by
                refine integral_mono ?_ (integrable_inv_one_add_sq.const_mul Mψ) fun y => ?_
                · refine Integrable.mono' (integrable_inv_one_add_sq.const_mul Mψ)
                    (((hψ_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
                      ((continuous_const.add (continuous_id.pow 2)).inv₀ fun y => by dsimp; positivity)).abs.aestronglyMeasurable) ?_
                  filter_upwards with y
                  rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul,
                    abs_of_nonneg (show 0 ≤ (1 + y ^ 2)⁻¹ by positivity)]
                  exact mul_le_mul_of_nonneg_right (hψ_bdd _) (by positivity)
                · rw [abs_mul, abs_of_nonneg (show 0 ≤ (1 + y ^ 2)⁻¹ by positivity)]
                  exact mul_le_mul_of_nonneg_right (hψ_bdd _) (by positivity)
            _ = Mψ * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
        calc (Real.pi)⁻¹ * |∫ y : ℝ, ψ (t + ((n : ℝ) + 1)⁻¹ * y) * (1 + y ^ 2)⁻¹|
            ≤ (Real.pi)⁻¹ * (Mψ * Real.pi) := mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = Mψ := by field_simp [ne_of_gt Real.pi_pos]
      · filter_upwards with t
        have hinner : Filter.Tendsto
            (fun n : ℕ => ∫ y : ℝ, ψ (t + ((n : ℝ) + 1)⁻¹ * y) * (1 + y ^ 2)⁻¹)
            Filter.atTop (nhds (∫ y : ℝ, ψ t * (1 + y ^ 2)⁻¹)) := by
          refine tendsto_integral_of_dominated_convergence (fun y => Mψ * (1 + y ^ 2)⁻¹) ?_
            (integrable_inv_one_add_sq.const_mul Mψ) ?_ ?_
          · intro n
            exact ((hψ_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
              ((continuous_const.add (continuous_id.pow 2)).inv₀ fun y => by dsimp; positivity)).aestronglyMeasurable
          · intro n; filter_upwards with y
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ (1 + y ^ 2)⁻¹ by positivity)]
            exact mul_le_mul_of_nonneg_right (hψ_bdd _) (by positivity)
          · filter_upwards with y
            have h0 : Filter.Tendsto (fun n : ℕ => t + ((n : ℝ) + 1)⁻¹ * y) Filter.atTop (nhds (t + 0 * y)) :=
              tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const y)
            rw [zero_mul, add_zero] at h0
            exact (hψ_cont.continuousAt.tendsto.comp h0).mul_const _
        have hmul := hinner.const_mul (Real.pi)⁻¹
        rw [integral_const_mul, integral_univ_inv_one_add_sq] at hmul
        have heq : (Real.pi)⁻¹ * (ψ t * Real.pi) = ψ t := by field_simp [ne_of_gt Real.pi_pos]
        rwa [heq] at hmul
    -- On the other hand, the difference equals -(1/π) ∫_u^v ψ(x) (F(x + ε_n I)).im dx → 0!
    let εn : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    have hεn_pos : ∀ n : ℕ, 0 < εn n := fun n => by dsimp only [εn]; positivity
    have hF_lim : Filter.Tendsto
        (fun n : ℕ => -(Real.pi)⁻¹ * ∫ x in u..v, ψ x * (F ((x : ℂ) + (εn n : ℂ) * Complex.I)).im)
        Filter.atTop (nhds 0) := by
      set B_F : ℝ := ∑' k : ℕ, |a k| * u⁻¹ ^ (k + 1)
      have hsum_u := ha_summable u hu
      have hinner : Filter.Tendsto
          (fun n : ℕ => ∫ x in u..v, ψ x * (F ((x : ℂ) + (εn n : ℂ) * Complex.I)).im)
          Filter.atTop (nhds (∫ _ in u..v, (0 : ℝ))) := by
        simp_rw [intervalIntegral.integral_of_le (le_of_lt huv)]
        refine tendsto_integral_of_dominated_convergence (fun _ => Mψ * B_F) ?_ (integrable_const _) ?_ ?_
        · intro n
          have hF_cont : ContinuousOn (fun x : ℝ => (F ((x : ℂ) + (εn n : ℂ) * Complex.I)).im)
              (Set.Icc u v) := by
            have hmap : Set.MapsTo (fun x : ℝ => (x : ℂ) + (εn n : ℂ) * Complex.I) (Set.Icc u v) Ω := by
              intro x hx
              refine ⟨?_, by simp [hεn_pos n]⟩
              have hre : |x| ≤ ‖(x : ℂ) + (εn n : ℂ) * Complex.I‖ := by
                simpa using Complex.abs_re_le_norm ((x : ℂ) + (εn n : ℂ) * Complex.I)
              rw [abs_of_pos (lt_of_lt_of_le hu0 hx.1)] at hre
              exact lt_of_lt_of_le hu (le_trans hx.1 hre)
            exact Complex.continuous_im.comp_continuousOn
              ((hF_an.continuousOn).comp
                ((Complex.continuous_ofReal.add continuous_const).continuousOn) hmap)
          exact ((hψ_cont.continuousOn.mul hF_cont).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc
        · intro n
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hx_ge : u ≤ ‖(x : ℂ) + (εn n : ℂ) * Complex.I‖ := by
            have hre : |x| ≤ ‖(x : ℂ) + (εn n : ℂ) * Complex.I‖ := by
              simpa using Complex.abs_re_le_norm ((x : ℂ) + (εn n : ℂ) * Complex.I)
            rw [abs_of_pos (lt_trans hu0 hx.1)] at hre
            exact le_trans (le_of_lt hx.1) hre
          have hF_bd : |(F ((x : ℂ) + (εn n : ℂ) * Complex.I)).im| ≤ B_F := by
            calc |(F ((x : ℂ) + (εn n : ℂ) * Complex.I)).im|
                ≤ ‖F ((x : ℂ) + (εn n : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
              _ ≤ ∑' k : ℕ, ‖(a k : ℂ) * ((x : ℂ) + (εn n : ℂ) * Complex.I)⁻¹ ^ (k + 1)‖ := by
                  refine norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_u)
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv]
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hu0 hx_ge) _) (abs_nonneg _)
              _ ≤ B_F := by
                  refine Summable.tsum_le_tsum (fun k => ?_) ?_ hsum_u
                  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv]
                    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hu0 hx_ge) _) (abs_nonneg _)
                  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_u
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv]
                    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hu0 hx_ge) _) (abs_nonneg _)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hψ_bdd x) hF_bd (abs_nonneg _) hMψ0
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hx0 : 0 < x := lt_trans hu0 hx.1
          have hF_t : Filter.Tendsto
              (fun n : ℕ => F ((x : ℂ) + (εn n : ℂ) * Complex.I))
              Filter.atTop (nhds (F (x : ℂ))) := by
            refine tendsto_tsum_of_dominated_convergence hsum_u (fun k => ?_) ?_
            · have hε_t : Filter.Tendsto εn Filter.atTop (nhds 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              have hz_t : Filter.Tendsto (fun n : ℕ => (x : ℂ) + (εn n : ℂ) * Complex.I)
                  Filter.atTop (nhds ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
                tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp hε_t).mul_const Complex.I)
              simp only [Complex.ofReal_zero, zero_mul, add_zero] at hz_t
              exact ((hz_t.inv₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hx0))).pow (k + 1)).const_mul _
            · exact Filter.Eventually.of_forall fun n k => by
                have hx_ge : u ≤ ‖(x : ℂ) + (εn n : ℂ) * Complex.I‖ := by
                  have hre : |x| ≤ ‖(x : ℂ) + (εn n : ℂ) * Complex.I‖ := by
                    simpa using Complex.abs_re_le_norm ((x : ℂ) + (εn n : ℂ) * Complex.I)
                  rw [abs_of_pos hx0] at hre; exact le_trans (le_of_lt hx.1) hre
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hu0 hx_ge) _) (abs_nonneg _)
          have hFx_im : (F (x : ℂ)).im = 0 := by
            dsimp only [F]
            have hreal : ∀ k : ℕ, (a k : ℂ) * (x : ℂ)⁻¹ ^ (k + 1) = (((a k * x⁻¹ ^ (k + 1) : ℝ)) : ℂ) := by
              intro k; push_cast; rfl
            simp_rw [hreal]
            rw [← Complex.ofReal_tsum, Complex.ofReal_im]
          have him_t : Filter.Tendsto
              (fun n : ℕ => (F ((x : ℂ) + (εn n : ℂ) * Complex.I)).im)
              Filter.atTop (nhds 0) := by
            rw [← hFx_im]
            exact Complex.continuous_im.continuousAt.tendsto.comp hF_t
          simpa using him_t.const_mul (ψ x)
      simpa using hinner.const_mul (-(Real.pi)⁻¹)
    -- Show the two sequences are IDENTICAL for every n!
    have hseq_eq : ∀ n : ℕ,
        ((Real.pi)⁻¹ * ∫ x in u..v, ψ x *
            ∫ t, (εn n / ((x - t) ^ 2 + (εn n) ^ 2)) ∂M₁) -
        ((Real.pi)⁻¹ * ∫ x in u..v, ψ x *
            ∫ t, (εn n / ((x - t) ^ 2 + (εn n) ^ 2)) ∂M₂) =
        -(Real.pi)⁻¹ * ∫ x in u..v, ψ x * (F ((x : ℂ) + (εn n : ℂ) * Complex.I)).im := by
      intro n
      set ε : ℝ := εn n
      have hε : 0 < ε := hεn_pos n
      have hpt : ∀ x ∈ Set.Icc u v,
          (F ((x : ℂ) + (ε : ℂ) * Complex.I)).im =
          (∫ t, -(ε / ((x - t) ^ 2 + ε ^ 2)) ∂M₁) - (∫ t, -(ε / ((x - t) ^ 2 + ε ^ 2)) ∂M₂) := by
        intro x hx
        have hz_mem : (x : ℂ) + (ε : ℂ) * Complex.I ∈ Ω := by
          refine ⟨?_, by simp [hε]⟩
          have hre : |x| ≤ ‖(x : ℂ) + (ε : ℂ) * Complex.I‖ := by
            simpa using Complex.abs_re_le_norm ((x : ℂ) + (ε : ℂ) * Complex.I)
          rw [abs_of_pos (lt_of_lt_of_le hu0 hx.1)] at hre
          exact lt_of_lt_of_le hu (le_trans hx.1 hre)
        rw [← hSF_all hz_mem]
        dsimp only [S]
        rw [Complex.sub_im]
        have him_int : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
            (∫ t, ((x : ℂ) + (ε : ℂ) * Complex.I - (t : ℂ))⁻¹ ∂μ).im =
            ∫ t, -(ε / ((x - t) ^ 2 + ε ^ 2)) ∂μ := by
          intro μ _
          have hint : Integrable (fun t : ℝ => ((x : ℂ) + (ε : ℂ) * Complex.I - (t : ℂ))⁻¹) μ := by
            refine Integrable.mono' (integrable_const ε⁻¹)
              ((continuous_const.sub Complex.continuous_ofReal).measurable.inv).aestronglyMeasurable ?_
            filter_upwards with t
            rw [norm_inv]
            have him : ε ≤ ‖(x : ℂ) + (ε : ℂ) * Complex.I - (t : ℂ)‖ := by
              have := Complex.abs_im_le_norm ((x : ℂ) + (ε : ℂ) * Complex.I - (t : ℂ))
              simpa [abs_of_pos hε] using this
            exact inv_anti₀ hε him
          rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
          congr 1; funext t
          rw [Complex.imCLM_apply, Complex.inv_im]
          have hns : Complex.normSq ((x : ℂ) + (ε : ℂ) * Complex.I - (t : ℂ)) = (x - t) ^ 2 + ε ^ 2 := by
            have h1 : (x : ℂ) + (ε : ℂ) * Complex.I - (t : ℂ) = ((x - t : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by
              push_cast; ring
            rw [h1, Complex.normSq_add_mul_I]
          rw [hns]
          simp [div_eq_mul_inv]
        rw [him_int M₁, him_int M₂]
      have hint_m : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
          IntervalIntegrable (fun x => ψ x * ∫ t, (ε / ((x - t) ^ 2 + ε ^ 2)) ∂μ) volume u v := by
        intro μ _
        have hcont_t : Continuous (fun x : ℝ => ∫ t, (ε / ((x - t) ^ 2 + ε ^ 2)) ∂μ) := by
          refine continuous_iff_continuousAt.mpr fun x₀ => ?_
          refine continuousAt_of_dominated (bound := fun _ => ε⁻¹) ?_ ?_ (integrable_const _) ?_
          · exact Filter.Eventually.of_forall fun x =>
              (continuous_const.div (((continuous_const.sub continuous_id).pow 2).add continuous_const)
                fun _ => by dsimp; positivity).aestronglyMeasurable
          · exact Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              have hden : ε ^ 2 ≤ (x - t) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
              calc ε / ((x - t) ^ 2 + ε ^ 2) ≤ ε / ε ^ 2 :=
                    div_le_div_of_nonneg_left (le_of_lt hε) (pow_pos hε 2) hden
                _ = ε⁻¹ := by field_simp [ne_of_gt hε]
          · exact Filter.Eventually.of_forall fun t =>
              (continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
                fun _ => by dsimp; positivity).continuousAt
        exact (hψ_cont.mul hcont_t).intervalIntegrable _ _
      rw [← mul_sub, ← intervalIntegral.integral_sub (hint_m M₁) (hint_m M₂)]
      rw [neg_mul, ← mul_neg, ← intervalIntegral.integral_neg]
      congr 1
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (le_of_lt huv)] at hx
      rw [hpt x hx, integral_neg, integral_neg]
      ring
    have hdiff_lim := (hPois_lim M₁).sub (hPois_lim M₂)
    have hdiff_zero : Filter.Tendsto
        (fun n : ℕ =>
          ((Real.pi)⁻¹ * ∫ x in u..v, ψ x *
              ∫ t, (εn n / ((x - t) ^ 2 + (εn n) ^ 2)) ∂M₁) -
          ((Real.pi)⁻¹ * ∫ x in u..v, ψ x *
              ∫ t, (εn n / ((x - t) ^ 2 + (εn n) ^ 2)) ∂M₂))
        Filter.atTop (nhds 0) := by
      simp_rw [hseq_eq]; exact hF_lim
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_zero)
  -- Step 8: Deduce M₁ (Ioo c d) = M₂ (Ioo c d) for all R_cut < c < d via continuous trapezoids!
  have hIoo_gt : ∀ c d : ℝ, R_cut < c → c < d → M₁ (Set.Ioo c d) = M₂ (Set.Ioo c d) := by
    intro c d hc hcd
    let trap : ℕ → ℝ → ℝ := fun n x =>
      min 1 (max 0 (((n : ℝ) + 1) * min (x - c) (d - x)))
    have htrap_cont : ∀ n : ℕ, Continuous (trap n) := fun n =>
      continuous_const.min (continuous_const.max (continuous_const.mul
        ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))))
    have htrap_supp : ∀ n : ℕ, ∀ x ∉ Set.Icc c d, trap n x = 0 := by
      intro n x hx
      dsimp only [trap]
      have hmin : min (x - c) (d - x) ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hx ⟨by linarith [(lt_min_iff.mp hpos).1], by linarith [(lt_min_iff.mp hpos).2]⟩
      have hmul : ((n : ℝ) + 1) * min (x - c) (d - x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin
      rw [max_eq_left hmul]; norm_num
    have htrap_bd : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ trap n x ∧ trap n x ≤ 1 := fun n x =>
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have htrap_lim : ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => trap n x) Filter.atTop
        (nhds ((Set.Ioo c d).indicator (fun _ => (1 : ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ Set.Ioo c d
      · rw [Set.indicator_of_mem hx]
        have hpos : 0 < min (x - c) (d - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (min (x - c) (d - x))⁻¹) fun n hn => ?_
        dsimp only [trap]
        have hge : 1 ≤ ((n : ℝ) + 1) * min (x - c) (d - x) := by
          have hn' : (min (x - c) (d - x))⁻¹ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
          calc (1 : ℝ) = (min (x - c) (d - x))⁻¹ * min (x - c) (d - x) := (inv_mul_cancel₀ (ne_of_gt hpos)).symm
            _ ≤ ((n : ℝ) + 1) * min (x - c) (d - x) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hpos)
        rw [max_eq_right (le_trans zero_le_one hge), min_eq_left hge]
      · rw [Set.indicator_of_notMem hx]
        have hle : min (x - c) (d - x) ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hx ⟨by linarith [(lt_min_iff.mp hpos).1], by linarith [(lt_min_iff.mp hpos).2]⟩
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
        dsimp only [trap]
        have hmul : ((n : ℝ) + 1) * min (x - c) (d - x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
        rw [max_eq_left hmul]; norm_num
    have hlim_μ : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        Filter.Tendsto (fun n : ℕ => ∫ x, trap n x ∂μ) Filter.atTop (nhds ((μ (Set.Ioo c d)).toReal)) := by
      intro μ _
      have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
        (fun n => (htrap_cont n).aestronglyMeasurable) (integrable_const 1)
        (fun n => Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (htrap_bd n x).1]; exact (htrap_bd n x).2)
        (Filter.Eventually.of_forall htrap_lim)
      simpa [integral_indicator measurableSet_Ioo, Measure.real] using h
    have hEq_n : ∀ n : ℕ, ∫ x, trap n x ∂M₁ = ∫ x, trap n x ∂M₂ :=
      fun n => htest_eq c d (trap n) hc hcd (htrap_cont n) (htrap_supp n)
    have hEq_real : (M₁ (Set.Ioo c d)).toReal = (M₂ (Set.Ioo c d)).toReal :=
      tendsto_nhds_unique (hlim_μ M₁) (by simp_rw [hEq_n]; exact hlim_μ M₂)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top M₁ _) (measure_ne_top M₂ _)).mp hEq_real
  -- Step 9: Conclude M₁.restrict (Ioi R_cut) = M₂.restrict (Ioi R_cut) via Measure.ext_of_Ioc!
  refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
  have hIoo_all : ∀ c d : ℝ, c < d →
      (M₁.restrict (Set.Ioi R_cut)) (Set.Ioo c d) = (M₂.restrict (Set.Ioi R_cut)) (Set.Ioo c d) := by
    intro c d hcd
    rw [Measure.restrict_apply measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]
    by_cases hd : d ≤ R_cut
    · have hempty : Set.Ioo c d ∩ Set.Ioi R_cut = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hxd⟩, hxR⟩; linarith
      rw [hempty, measure_empty, measure_empty]
    · push Not at hd
      by_cases hc : R_cut < c
      · have heq : Set.Ioo c d ∩ Set.Ioi R_cut = Set.Ioo c d := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi, and_iff_left_iff_imp]
          intro hx; exact lt_trans hc hx.1
        rw [heq]; exact hIoo_gt c d hc hcd
      · push Not at hc
        have heq : Set.Ioo c d ∩ Set.Ioi R_cut = Set.Ioo R_cut d := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
          constructor
          · rintro ⟨⟨_, hxd⟩, hxR⟩; exact ⟨hxR, hxd⟩
          · rintro ⟨hxR, hxd⟩; exact ⟨⟨lt_of_le_of_lt hc hxR, hxd⟩, hxR⟩
        rw [heq]
        have hunion : Set.Ioo R_cut d = ⋃ n : ℕ, Set.Ioo (R_cut + (d - R_cut) / ((n : ℝ) + 2)) d := by
          ext x; simp only [Set.mem_Ioo, Set.mem_iUnion]
          constructor
          · rintro ⟨hxR, hxd⟩
            obtain ⟨n, hn⟩ := exists_nat_gt ((d - R_cut) / (x - R_cut))
            refine ⟨n, ?_, hxd⟩
            have h1 : (d - R_cut) / ((n : ℝ) + 2) < x - R_cut := by
              rw [div_lt_iff₀ (by positivity)]
              have h2 : d - R_cut < (x - R_cut) * (n : ℝ) := by
                have := (div_lt_iff₀ (sub_pos.mpr hxR)).mp hn; linarith
              nlinarith [sub_pos.mpr hxR]
            linarith
          · rintro ⟨n, h1, h2⟩
            exact ⟨by linarith [div_pos (sub_pos.mpr hd) (by positivity : (0 : ℝ) < (n : ℝ) + 2)], h2⟩
        have hmono : Monotone (fun n : ℕ => Set.Ioo (R_cut + (d - R_cut) / ((n : ℝ) + 2)) d) := by
          intro m n hmn x hx
          refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2⟩
          have hdiv : (d - R_cut) / ((n : ℝ) + 2) ≤ (d - R_cut) / ((m : ℝ) + 2) :=
            div_le_div_of_nonneg_left (le_of_lt (sub_pos.mpr hd)) (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
          linarith
        rw [hunion, hmono.measure_iUnion, hmono.measure_iUnion]
        refine iSup_congr fun n => hIoo_gt _ _
          (by linarith [div_pos (sub_pos.mpr hd) (by positivity : (0 : ℝ) < (n : ℝ) + 2)])
          (by
            have hlt1 : (d - R_cut) / ((n : ℝ) + 2) < d - R_cut := by
              rw [div_lt_iff₀ (by positivity)]
              have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              nlinarith [sub_pos.mpr hd]
            linarith)
  have hinter : Set.Ioc a b = ⋂ n : ℕ, Set.Ioo a (b + 1 / ((n : ℝ) + 1)) := by
    ext x; simp only [Set.mem_Ioc, Set.mem_iInter, Set.mem_Ioo]
    constructor
    · rintro ⟨hax, hxb⟩ n; exact ⟨hax, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    · intro h
      refine ⟨(h 0).1, le_of_forall_pos_le_add fun ε hε => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
      have h1 : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have : 1 < ε * (n : ℝ) := by
          have := (inv_lt_iff_one_lt_mul₀ hε).mp hn; linarith
        nlinarith
      linarith [(h n).2]
  have hanti : Antitone (fun n : ℕ => Set.Ioo a (b + 1 / ((n : ℝ) + 1))) := by
    intro m n hmn x hx
    refine ⟨hx.1, lt_of_lt_of_le hx.2 ?_⟩
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ n + 1))
    linarith
  rw [hinter,
    hanti.measure_iInter (fun _ => measurableSet_Ioo.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩,
    hanti.measure_iInter (fun _ => measurableSet_Ioo.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  refine iInf_congr fun n => hIoo_all a (b + 1 / ((n : ℝ) + 1))
    (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])

/-! ## Section 5: The Five Conjuncts of Theorem 4 -/

/-- Helper: if `∀ᵐ p ∂ρ, ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖²`, then `thresholdErrTerm = 0`. -/
lemma thresholdErrTerm_eq_zero_of_always_visible {cfg : TwoCycleConfig} {T : ℝ} {P : Polynomial ℝ}
    {ρ : Measure (ℝ × Vec3)}
    (hvis : ∀ᵐ p ∂ρ, ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) (α δ : ℝ) :
    thresholdErrTerm cfg T P ρ α δ = 0 := by
  unfold thresholdErrTerm
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hvis] with p hp
  simp [not_lt.mpr (hp α δ)]

/-- Helper: general uniform bound on `|thresholdErrTerm ρ₁ - thresholdErrTerm ρ₂|` from a bound
`M_P` on `|P.eval x|` for `x ∈ [0, T]`. -/
lemma thresholdErrTerm_sub_le {cfg : TwoCycleConfig} {lamMin lamMax V T M_P : ℝ}
    {P : Polynomial ℝ} {ρ₁ ρ₂ : Measure (ℝ × Vec3)}
    (hlamMin : 0 < lamMin) (hM_P : 0 ≤ M_P)
    (hP_bd : ∀ x ∈ Set.Icc 0 T, |P.eval x| ≤ M_P)
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂) (α δ : ℝ) :
    |thresholdErrTerm cfg T P ρ₁ α δ - thresholdErrTerm cfg T P ρ₂ α δ| ≤
      ((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal) * M_P := by
  have hsingle : ∀ (ρ : Measure (ℝ × Vec3)) (hρ : IsCompactJointMeasure lamMin lamMax V ρ),
      |thresholdErrTerm cfg T P ρ α δ| ≤ (ρ Set.univ).toReal * M_P := by
    intro ρ hρ
    have : IsFiniteMeasure ρ := hρ.isFinite
    unfold thresholdErrTerm
    have hcont : Continuous (fun p : ℝ × Vec3 => P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2)) :=
      P.continuous.comp (continuous_fst.mul ((continuous_snd.sub continuous_const).norm.pow 2))
    have hmeas : Measurable (fun p : ℝ × Vec3 =>
        if p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2 < T then
          P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) else 0) :=
      Measurable.ite (measurableSet_lt
        (measurable_fst.mul ((measurable_snd.sub measurable_const).norm.pow_const 2))
        measurable_const) hcont.measurable measurable_const
    have hae_bd : ∀ᵐ p ∂ρ,
        |if p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2 < T then
          P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) else 0| ≤ M_P := by
      filter_upwards [ae_iff.mpr hρ.support_subset] with p hp
      split_ifs with hlt
      · exact hP_bd _ ⟨mul_nonneg (le_of_lt (lt_of_lt_of_le hlamMin hp.1.1)) (sq_nonneg _), le_of_lt hlt⟩
      · simpa using hM_P
    calc |∫ p, (if p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2 < T then
            P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) else 0) ∂ρ|
        ≤ ∫ p, |if p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2 < T then
            P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) else 0| ∂ρ := abs_integral_le_integral_abs
      _ ≤ ∫ _, M_P ∂ρ := by
          refine integral_mono_ae ?_ (integrable_const M_P) hae_bd
          exact Integrable.mono' (integrable_const M_P) hmeas.abs.aestronglyMeasurable
            (hae_bd.mono fun p hp => by simpa [Real.norm_of_nonneg (abs_nonneg _)] using hp)
      _ = (ρ Set.univ).toReal * M_P := by simp [Measure.real]
  calc |thresholdErrTerm cfg T P ρ₁ α δ - thresholdErrTerm cfg T P ρ₂ α δ|
      ≤ |thresholdErrTerm cfg T P ρ₁ α δ| + |thresholdErrTerm cfg T P ρ₂ α δ| := abs_sub _ _
    _ ≤ (ρ₁ Set.univ).toReal * M_P + (ρ₂ Set.univ).toReal * M_P := add_le_add (hsingle ρ₁ hρ₁) (hsingle ρ₂ hρ₂)
    _ = ((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal) * M_P := by ring

/-- Theorem 4, Conjunct 1: Always-visible arbitrary compact mixtures recover the full mass marginal. -/
lemma thm4_part1 (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U : ℝ)
    (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hT : 0 < T) (hTU : T < U)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hM : SmoothDegreeOneLift Mclock)
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hvis₁ : ∀ᵐ p ∂ρ₁, ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2)
    (hvis₂ : ∀ᵐ p ∂ρ₂, ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2)
    (hB₁ : AdditivePeriodicBg Mclock T U B₁)
    (hB₂ : AdditivePeriodicBg Mclock T U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure T U),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) :
    ρ₁.map Prod.fst = ρ₂.map Prod.fst := by
  have : IsFiniteMeasure ρ₁ := hρ₁.isFinite
  have : IsFiniteMeasure ρ₂ := hρ₂.isFinite
  have hm1_supp : (ρ₁.map Prod.fst) (Set.Icc lamMin lamMax)ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst measurableSet_Icc.compl]
    exact measure_mono_null (fun p hp => by simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or]; exact Or.inl hp)
      hρ₁.support_subset
  have hm2_supp : (ρ₂.map Prod.fst) (Set.Icc lamMin lamMax)ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst measurableSet_Icc.compl]
    exact measure_mono_null (fun p hp => by simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or]; exact Or.inl hp)
      hρ₂.support_subset
  refine measure_eq_of_moments_eq_Icc hlamMin hlam hm1_supp hm2_supp fun k hk => ?_
  let P : Polynomial ℝ := Polynomial.X ^ (k - 1) * (Polynomial.X - Polynomial.C T)
  have hPdeg : P.natDegree ≤ k := by
    calc P.natDegree ≤ (Polynomial.X ^ (k - 1) : Polynomial ℝ).natDegree +
            (Polynomial.X - Polynomial.C T).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (k - 1) + 1 := by simp
      _ = k := by omega
  have hPT : P.eval T = 0 := by simp [P]
  have hPtop : P.coeff k = 1 := by
    have hP_eq : P = Polynomial.X ^ k - Polynomial.C T * Polynomial.X ^ (k - 1) := by
      dsimp only [P]; rw [mul_sub, ← pow_succ, Nat.sub_add_cancel hk, mul_comm (Polynomial.X ^ (k - 1))]
    rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    simp [show k ≠ k - 1 by omega]
  have hmode := threshold_poly_mode_eq_of_err_zero hlamMin hlam hV hT hTU hU hM hρ₁ hρ₂ hB₁ hB₂ hspec
    k P hPdeg hPT 0 0 (by omega) (by omega)
    (fun α δ => ⟨thresholdErrTerm_eq_zero_of_always_visible hvis₁ α δ,
      thresholdErrTerm_eq_zero_of_always_visible hvis₂ α δ⟩)
  unfold polyDeficitMode at hmode
  simp only [Nat.min_self, zero_add, Finset.sum_range_one, Nat.sub_zero, hPtop, Complex.ofReal_one,
    one_mul, powDeficitCoeff_zero_zero] at hmode
  have hpull : ∀ (ρ : Measure (ℝ × Vec3)) [IsFiniteMeasure ρ],
      ∫ p, (p.1 : ℂ) ^ k * (channelCoeff cfg 1 : ℂ) ^ k ∂ρ =
      (channelCoeff cfg 1 : ℂ) ^ k * ((∫ x, x ^ k ∂(ρ.map Prod.fst) : ℝ) : ℂ) := by
    intro ρ _
    rw [integral_map measurable_fst.aemeasurable (continuous_pow k).aestronglyMeasurable,
      ofReal_integral, ← integral_const_mul]
    congr 1; funext p; push_cast; ring
  rw [hpull ρ₁, hpull ρ₂] at hmode
  have hCne : (channelCoeff cfg 1 : ℂ) ^ k ≠ 0 :=
    pow_ne_zero k (Complex.ofReal_ne_zero.mpr (ne_of_gt (channelCoeff_pos cfg 1)))
  exact Complex.ofReal_injective (mul_left_cancel₀ hCne hmode)

/-- Theorem 4, Conjunct 2: Always-visible finite mixtures recover the full joint mixture and
a.e. total background on `[T, U] × [0, 2π]²`. -/
lemma thm4_part2 (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U : ℝ)
    (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
    (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3)
    (B₁ B₂ : ℝ → ℝ → ℝ → ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hT : 0 < T) (hTU : T < U)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hM : SmoothDegreeOneLift Mclock)
    (h1 : IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁)
    (h2 : IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂)
    (hvis₁ : ∀ᵐ p ∂(finiteMixture lam₁ vel₁), ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2)
    (hvis₂ : ∀ᵐ p ∂(finiteMixture lam₂ vel₂), ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2)
    (hB₁ : AdditivePeriodicBg Mclock T U B₁)
    (hB₂ : AdditivePeriodicBg Mclock T U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure T U),
      recoilSpectrumPhase B₁ (finiteMixture lam₁ vel₁) (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ (finiteMixture lam₂ vel₂) (twoCycleVel cfg) p.1 p.2.1 p.2.2) :
    finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂ ∧
    (∀ᵐ p ∂(baseObsMeasure T U), B₁ p.1 p.2.1 p.2.2 = B₂ p.1 p.2.1 p.2.2) := by
  have hρ₁ := finiteMixture_isCompactJoint h1
  have hρ₂ := finiteMixture_isCompactJoint h2
  have hmarg := thm4_part1 cfg Mclock lamMin lamMax V T U _ _ B₁ B₂ hlamMin hlam hV hT hTU hU hM
    hρ₁ hρ₂ hvis₁ hvis₂ hB₁ hB₂ hspec
  -- Extract K₁ = K₂ and lam₁ = lam₂ from equal mass marginals
  have hmarg_atom : ∀ (K : ℕ) (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3),
      IsFiniteMixtureSpec lamMin lamMax V lam vel →
      (finiteMixture lam vel).map Prod.fst =
        ∑ j : Fin K, (vel j Set.univ) • Measure.dirac (lam j) := by
    intro K lam vel hspec'
    unfold finiteMixture
    ext A hA
    rw [Measure.map_apply measurable_fst hA, Measure.finsetSum_apply, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : IsFiniteMeasure (vel j) := hspec'.isFinite j
    have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Vec3) := by ext p; simp
    rw [hpre, Measure.prod_prod, Measure.smul_apply, smul_eq_mul, mul_comm]
  have hrange : Set.range lam₁ = Set.range lam₂ := by
    have hat : ∀ (x : ℝ) (K : ℕ) (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3),
        IsFiniteMixtureSpec lamMin lamMax V lam vel →
        (((finiteMixture lam vel).map Prod.fst) {x} ≠ 0 ↔ x ∈ Set.range lam) := by
      intro x K lam vel hspec'
      rw [hmarg_atom K lam vel hspec', Measure.finsetSum_apply]
      constructor
      · intro hne
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x)] at hj
        by_cases hx : lam j = x
        · exact ⟨j, hx⟩
        · simp [hx] at hj
      · rintro ⟨j, rfl⟩
        intro h0
        have hle := Finset.single_le_sum (f := fun i : Fin K => (vel i Set.univ • Measure.dirac (lam i)) {lam j})
          (fun _ _ => bot_le) (Finset.mem_univ j)
        rw [h0, nonpos_iff_eq_zero] at hle
        simp [hspec'.nonzero j] at hle
    ext x
    rw [← hat x K₁ lam₁ vel₁ h1, hmarg, hat x K₂ lam₂ vel₂ h2]
  have hK : K₁ = K₂ := by
    have h1' : (Finset.univ.image lam₁).card = K₁ := by
      rw [Finset.card_image_of_injective _ h1.strictMono.injective, Finset.card_univ, Fintype.card_fin]
    have h2' : (Finset.univ.image lam₂).card = K₂ := by
      rw [Finset.card_image_of_injective _ h2.strictMono.injective, Finset.card_univ, Fintype.card_fin]
    have himg : Finset.univ.image lam₁ = Finset.univ.image lam₂ := by
      ext x; simpa [Finset.mem_image] using Set.ext_iff.mp hrange x
    rw [← h1', himg, h2']
  subst hK
  have hlam_eq : lam₁ = lam₂ := by
    have hmono : ∀ n : ℕ, ∀ (i : Fin K₁), i.1 = n → lam₁ i = lam₂ i := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi
        have hlt_lt : ∀ (j : Fin K₁), j < i → lam₁ j = lam₂ j := fun j hj => ih j.1 (by omega) j rfl
        obtain ⟨j2, hj2⟩ : lam₁ i ∈ Set.range lam₂ := hrange ▸ ⟨i, rfl⟩
        obtain ⟨j1, hj1⟩ : lam₂ i ∈ Set.range lam₁ := hrange.symm ▸ ⟨i, rfl⟩
        have hj2_ge : i ≤ j2 := by
          by_contra hlt; push Not at hlt
          exact ne_of_lt hlt (h1.strictMono.injective (hj2 ▸ hlt_lt j2 hlt))
        have hj1_ge : i ≤ j1 := by
          by_contra hlt; push Not at hlt
          exact ne_of_lt hlt (h2.strictMono.injective (hj1 ▸ (hlt_lt j1 hlt).symm))
        exact le_antisymm (hj1 ▸ h1.strictMono.monotone hj1_ge) (hj2 ▸ h2.strictMono.monotone hj2_ge)
    funext i; exact hmono i.1 i rfl
  -- Helper: integral of (x.1)^n * powDeficitCoeff cfg 1 n x.2 (p, q') over finiteMixture
  have hmix_int : ∀ (lam : Fin K₁ → ℝ) (vel : Fin K₁ → Measure Vec3),
      IsFiniteMixtureSpec lamMin lamMax V lam vel → ∀ (n p q' : ℕ),
      ∫ x, (x.1 : ℂ) ^ n * powDeficitCoeff cfg 1 n x.2 (p, q') ∂(finiteMixture lam vel) =
      ∑ j : Fin K₁, (lam j : ℂ) ^ n * ∫ v, powDeficitCoeff cfg 1 n v (p, q') ∂(vel j) := by
    intro lam vel hspec' n p q'
    unfold finiteMixture
    have hint_j : ∀ j : Fin K₁, Integrable (fun x : ℝ × Vec3 =>
        (x.1 : ℂ) ^ n * powDeficitCoeff cfg 1 n x.2 (p, q'))
        ((Measure.dirac (lam j)).prod (vel j)) := by
      intro j
      have : IsFiniteMeasure (vel j) := hspec'.isFinite j
      have hcont : Continuous (fun v : Vec3 => (lam j : ℂ) ^ n * powDeficitCoeff cfg 1 n v (p, q')) :=
        continuous_const.mul (powDeficitCoeff_continuous cfg 1 n (p, q'))
      obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn hcont.continuousOn
      refine Integrable.mono' (integrable_const Mb)
        (((Complex.continuous_ofReal.comp continuous_fst).pow n).mul
          ((powDeficitCoeff_continuous cfg 1 n (p, q')).comp continuous_snd)).aestronglyMeasurable ?_
      have hae1 : ∀ᵐ x ∂((Measure.dirac (lam j)).prod (vel j)), x.1 = lam j :=
        Measure.quasiMeasurePreserving_fst.ae
          ((ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl)
      have hae2 : ∀ᵐ x ∂((Measure.dirac (lam j)).prod (vel j)), x.2 ∈ Metric.closedBall (0 : Vec3) V :=
        Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (hspec'.support_vel j))
      filter_upwards [hae1, hae2] with x hx1 hx2; rw [hx1]; exact hMb x.2 hx2
    rw [integral_finsetSum_measure (fun j _ => hint_j j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : IsFiniteMeasure (vel j) := hspec'.isFinite j
    rw [integral_prod _ (hint_j j), integral_dirac]; dsimp only
    exact integral_const_mul _ _
  -- Induction on m = min p q' to peel all deficit coefficients on channel s = 1!
  have hdef_ind : ∀ (m : ℕ) (p q' : ℕ), min p q' = m → ∀ (j : Fin K₁) (k : ℕ),
      ∫ v, powDeficitCoeff cfg 1 k v (p, q') ∂(vel₁ j) =
      ∫ v, powDeficitCoeff cfg 1 k v (p, q') ∂(vel₂ j) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro p q' hmin
      let Dpoly : Fin K₁ → Polynomial ℂ := fun j =>
        ∑ ℓ ∈ Finset.range (p + q' + 1),
          Polynomial.C (((Nat.factorial ℓ : ℂ)⁻¹) *
            ((∫ v, v0PowCoeff cfg 1 v ℓ (p, q') ∂(vel₁ j)) -
             (∫ v, v0PowCoeff cfg 1 v ℓ (p, q') ∂(vel₂ j)))) *
          fallingPoly ℂ ℓ
      have hD_eval : ∀ (j : Fin K₁) (k : ℕ),
          (channelCoeff cfg 1 : ℂ) ^ k * (Dpoly j).eval (k : ℂ) =
            (∫ v, powDeficitCoeff cfg 1 k v (p, q') ∂(vel₁ j)) -
            (∫ v, powDeficitCoeff cfg 1 k v (p, q') ∂(vel₂ j)) := by
        intro j k
        have : IsFiniteMeasure (vel₁ j) := h1.isFinite j
        have : IsFiniteMeasure (vel₂ j) := h2.isFinite j
        have hint : ∀ (μ : Measure Vec3) [IsFiniteMeasure μ],
            μ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 → ∀ ℓ,
            Integrable (fun v => v0PowCoeff cfg 1 v ℓ (p, q')) μ := by
          intro μ _ hμ ℓ
          obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn
            (v0PowCoeff_continuous cfg 1 ℓ (p, q')).continuousOn
          refine Integrable.mono' (integrable_const Mb)
            (v0PowCoeff_continuous cfg 1 ℓ (p, q')).aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hμ] with v hv; exact hMb v hv
        have hexp : ∀ (μ : Measure Vec3) [IsFiniteMeasure μ],
            μ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
            ∫ v, powDeficitCoeff cfg 1 k v (p, q') ∂μ =
            (channelCoeff cfg 1 : ℂ) ^ k *
              ∑ ℓ ∈ Finset.range (p + q' + 1),
                ((Nat.choose k ℓ : ℕ) : ℂ) * ∫ v, v0PowCoeff cfg 1 v ℓ (p, q') ∂μ := by
          intro μ _ hμ
          unfold powDeficitCoeff
          rw [integral_const_mul, integral_finsetSum _ fun ℓ _ => (hint μ hμ ℓ).const_mul _]
          congr 1; refine Finset.sum_congr rfl fun ℓ _ => integral_const_mul _ _
        rw [hexp (vel₁ j) (h1.support_vel j), hexp (vel₂ j) (h2.support_vel j), ← mul_sub,
          ← Finset.sum_sub_distrib]
        congr 1
        simp only [Dpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [choose_eq_fallingPoly_div ℓ k]; ring
      have hpeel : ∀ k ≥ max p q' + 1,
          ∑ j : Fin K₁, (lam₁ j : ℂ) ^ k * (Dpoly j).eval (k : ℂ) = 0 := by
        intro k hk
        have hk1 : 1 ≤ k := by omega
        let P : Polynomial ℝ := Polynomial.X ^ (k - 1) * (Polynomial.X - Polynomial.C T)
        have hP_eq : P = Polynomial.X ^ k - Polynomial.C T * Polynomial.X ^ (k - 1) := by
          dsimp only [P]; rw [mul_sub, ← pow_succ, Nat.sub_add_cancel hk1, mul_comm (Polynomial.X ^ (k - 1))]
        have hPdeg : P.natDegree ≤ k := by
          calc P.natDegree ≤ (Polynomial.X ^ (k - 1) : Polynomial ℝ).natDegree +
                  (Polynomial.X - Polynomial.C T).natDegree := Polynomial.natDegree_mul_le
            _ ≤ (k - 1) + 1 := by simp
            _ = k := by omega
        have hPT : P.eval T = 0 := by simp [P]
        have hPtop : P.coeff k = 1 := by
          rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          simp [show k ≠ k - 1 by omega]
        have hP_low : ∀ r : ℕ, 2 ≤ r → r ≤ k → P.coeff (k - r) = 0 := by
          intro r hr2 hrk
          rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp [show k - r ≠ k by omega, show k - r ≠ k - 1 by omega]
        have hmode := threshold_poly_mode_eq_of_err_zero hlamMin hlam hV hT hTU hU hM hρ₁ hρ₂ hB₁ hB₂ hspec
          k P hPdeg hPT p q' (by omega) (by omega)
          (fun α δ => ⟨thresholdErrTerm_eq_zero_of_always_visible hvis₁ α δ,
            thresholdErrTerm_eq_zero_of_always_visible hvis₂ α δ⟩)
        -- All r ≥ 1 terms in polyDeficitMode are ALREADY equal by IH!
        have htop_eq : ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 (p, q') ∂(finiteMixture lam₁ vel₁) =
            ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 (p, q') ∂(finiteMixture lam₂ vel₂) := by
          have hsub : polyDeficitMode cfg 1 P (finiteMixture lam₁ vel₁) k p q' -
              polyDeficitMode cfg 1 P (finiteMixture lam₂ vel₂) k p q' = 0 := sub_eq_zero.mpr hmode
          unfold polyDeficitMode at hsub
          rw [← Finset.sum_sub_distrib, Finset.sum_range_succ'] at hsub
          have hrest0 : ∑ r ∈ Finset.range (min p q'),
              ((P.coeff (k - (r + 1)) : ℂ) *
                ∫ x, (x.1 : ℂ) ^ (k - (r + 1)) * powDeficitCoeff cfg 1 (k - (r + 1)) x.2 (p - (r + 1), q' - (r + 1))
                  ∂(finiteMixture lam₁ vel₁) -
               (P.coeff (k - (r + 1)) : ℂ) *
                ∫ x, (x.1 : ℂ) ^ (k - (r + 1)) * powDeficitCoeff cfg 1 (k - (r + 1)) x.2 (p - (r + 1), q' - (r + 1))
                  ∂(finiteMixture lam₂ vel₂)) = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            simp only [Finset.mem_range] at hr
            have hmin' : min (p - (r + 1)) (q' - (r + 1)) < m := by omega
            rw [hmix_int lam₁ vel₁ h1, hmix_int lam₂ vel₂ h2, ← hlam_eq]
            have hsum_eq : ∑ j : Fin K₁, (lam₁ j : ℂ) ^ (k - (r + 1)) *
                ∫ v, powDeficitCoeff cfg 1 (k - (r + 1)) v (p - (r + 1), q' - (r + 1)) ∂(vel₁ j) =
                ∑ j : Fin K₁, (lam₁ j : ℂ) ^ (k - (r + 1)) *
                ∫ v, powDeficitCoeff cfg 1 (k - (r + 1)) v (p - (r + 1), q' - (r + 1)) ∂(vel₂ j) :=
              Finset.sum_congr rfl fun j _ => by
                rw [ih (min (p - (r + 1)) (q' - (r + 1))) hmin' (p - (r + 1)) (q' - (r + 1)) rfl j (k - (r + 1))]
            rw [hsum_eq, sub_self]
          rw [hrest0, zero_add] at hsub
          simp only [Nat.sub_zero, hPtop, Complex.ofReal_one, one_mul] at hsub
          exact sub_eq_zero.mp hsub
        have hCne : (channelCoeff cfg 1 : ℂ) ^ k ≠ 0 :=
          pow_ne_zero k (Complex.ofReal_ne_zero.mpr (ne_of_gt (channelCoeff_pos cfg 1)))
        have hsub0 : ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 (p, q') ∂(finiteMixture lam₁ vel₁) -
            ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 (p, q') ∂(finiteMixture lam₂ vel₂) = 0 :=
          sub_eq_zero.mpr htop_eq
        rw [hmix_int lam₁ vel₁ h1, hmix_int lam₂ vel₂ h2, ← hlam_eq, ← Finset.sum_sub_distrib] at hsub0
        have hrew : ∑ j : Fin K₁,
            ((lam₁ j : ℂ) ^ k * ∫ v, powDeficitCoeff cfg 1 k v (p, q') ∂(vel₁ j) -
             (lam₁ j : ℂ) ^ k * ∫ v, powDeficitCoeff cfg 1 k v (p, q') ∂(vel₂ j)) =
            (channelCoeff cfg 1 : ℂ) ^ k *
              ∑ j : Fin K₁, (lam₁ j : ℂ) ^ k * (Dpoly j).eval (k : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_sub, ← hD_eval j k]; ring
        rw [hrew] at hsub0
        exact (mul_eq_zero.mp hsub0).resolve_left hCne
      have hD0 : ∀ j : Fin K₁, Dpoly j = 0 :=
        exp_poly_peeling (R := 0) (C₀ := 0) (M := 0) (k₀ := max p q' + 1)
          le_rfl le_rfl h1.strictMono.injective (fun j => lt_of_lt_of_le hlamMin (h1.mem_Icc j).1)
          (fun k hk => by rw [hpeel k hk, norm_zero]; simp)
      intro j k
      have h := hD_eval j k
      rw [hD0 j, Polynomial.eval_zero, mul_zero] at h
      exact sub_eq_zero.mp h.symm
  -- Apply harmonic_boundary_inversion to every species j
  have hvel_eq : ∀ j : Fin K₁, vel₁ j = vel₂ j := by
    intro j
    have : IsFiniteMeasure (vel₁ j) := h1.isFinite j
    have : IsFiniteMeasure (vel₂ j) := h2.isFinite j
    refine harmonic_boundary_inversion cfg (h1.support_vel j) (h2.support_vel j) fun k α δ => ?_
    have hint_pq : ∀ (μ : Measure Vec3) [IsFiniteMeasure μ],
        μ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 → ∀ pq : ℕ × ℕ,
        Integrable (fun v => powDeficitCoeff cfg 1 k v pq) μ := by
      intro μ _ hμ pq
      obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn
        (powDeficitCoeff_continuous cfg 1 k pq).continuousOn
      refine Integrable.mono' (integrable_const Mb)
        (powDeficitCoeff_continuous cfg 1 k pq).aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hμ] with v hv; exact hMb v hv
    apply Complex.ofReal_injective
    rw [ofReal_integral, ofReal_integral]
    have hexp_m : ∀ (μ : Measure Vec3) [IsFiniteMeasure μ],
        μ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
        ∫ v, ((‖v - twoCycleVel cfg α δ‖ ^ (2 * k) : ℝ) : ℂ) ∂μ =
        ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
          (∫ v, powDeficitCoeff cfg 1 k v pq ∂μ) *
          Complex.exp (Complex.I * (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) +
            ((k : ℂ) - (pq.2 : ℂ)) * (1 : ℂ) * (δ : ℂ))) := by
      intro μ _ hμ
      have hpt : ∀ v : Vec3, ((‖v - twoCycleVel cfg α δ‖ ^ (2 * k) : ℝ) : ℂ) =
          ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
            powDeficitCoeff cfg 1 k v pq *
            Complex.exp (Complex.I * (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) +
              ((k : ℂ) - (pq.2 : ℂ)) * (1 : ℂ) * (δ : ℂ))) := by
        intro v; rw [pow_mul]
        simpa using norm_sub_twoCycleVel_pow_expand cfg 1 (Or.inr rfl) k v α δ
      simp_rw [hpt]
      rw [integral_finsetSum _ fun pq _ => (hint_pq μ hμ pq).mul_const _]
      refine Finset.sum_congr rfl fun pq _ => integral_mul_const _ _
    rw [hexp_m (vel₁ j) (h1.support_vel j), hexp_m (vel₂ j) (h2.support_vel j)]
    refine Finset.sum_congr rfl fun pq _ => by rw [hdef_ind (min pq.1 pq.2) pq.1 pq.2 rfl j k]
  have hmix_eq : finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂ := by
    unfold finiteMixture
    refine Finset.sum_congr rfl fun j _ => by rw [congr_fun hlam_eq j, hvel_eq j]
  refine ⟨hmix_eq, ?_⟩
  filter_upwards [hspec] with x hx
  unfold recoilSpectrumPhase at hx
  rw [hmix_eq] at hx
  exact add_right_cancel hx

/-- Theorem 4, Conjunct 3: Unrestricted threshold crossings recover the mass marginal on
`(T / (4 C), ∞)` for arbitrary compact joint mixtures. -/
lemma thm4_part3 (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U C : ℝ)
    (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hT : 0 < T) (hTU : T < U)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hM : SmoothDegreeOneLift Mclock)
    (hC : C = cfg.Cminus ∨
      (C = cfg.Cplus ∧ (∃ α₁ α₂, deriv Mclock α₁ ≠ deriv Mclock α₂)) ∨
      (C = cfg.Cplus ∧ (∀ E α δ, B₁ E α δ = B₁ E 0 0 ∧ B₂ E α δ = B₂ E 0 0)))
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hB₁ : AdditivePeriodicBg Mclock T U B₁)
    (hB₂ : AdditivePeriodicBg Mclock T U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure T U),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) :
    (ρ₁.map Prod.fst).restrict (Set.Ioi (T / (4 * C))) =
      (ρ₂.map Prod.fst).restrict (Set.Ioi (T / (4 * C))) := by
  have : IsFiniteMeasure ρ₁ := hρ₁.isFinite
  have : IsFiniteMeasure ρ₂ := hρ₂.isFinite
  obtain ⟨s, C_M, _, hsC, hCM_pos, hbound⟩ :=
    threshold_poly_mode_bound hlamMin hlam hV hT hTU hU hM hC hρ₁ hρ₂ hB₁ hB₂ hspec
  have hC_pos : 0 < C := hsC ▸ channelCoeff_pos cfg s
  have hR_pos : 0 < T / (4 * C) := by positivity
  obtain ⟨k₀, hk₀⟩ := hbound 0
  have hm1_supp : (ρ₁.map Prod.fst) (Set.Icc lamMin lamMax)ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst measurableSet_Icc.compl]
    exact measure_mono_null (fun p hp => by simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or]; exact Or.inl hp)
      hρ₁.support_subset
  have hm2_supp : (ρ₂.map Prod.fst) (Set.Icc lamMin lamMax)ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst measurableSet_Icc.compl]
    exact measure_mono_null (fun p hp => by simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or]; exact Or.inl hp)
      hρ₂.support_subset
  set C₀ : ℝ := C_M * (((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal) * 4)
  refine measure_restrict_Ioi_eq_of_moments_exp_bound (k₀ := max k₀ 1) (C₀ := C₀)
    hlamMin hlam hR_pos (by positivity) hm1_supp hm2_supp fun k hk => ?_
  have hk1 : 1 ≤ k := le_trans (le_max_right k₀ 1) hk
  have hk0 : k₀ ≤ k := le_trans (le_max_left k₀ 1) hk
  have hb := hk₀ k 0 hk0 (by omega) (by omega) (chebPoly T k)
    (((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal) * (4 * (T / 4) ^ k))
    (le_of_eq (chebPoly_natDegree T k)) (chebPoly_eval_T T hk1) (by positivity)
    (fun α δ => thresholdErrTerm_sub_le hlamMin (by positivity)
      (fun x hx => chebPoly_eval_bound_Icc hT hk1 hx) hρ₁ hρ₂ α δ)
  unfold polyDeficitMode at hb
  simp only [Nat.min_self, zero_add, Finset.sum_range_one, Nat.sub_zero, chebPoly_coeff_top,
    Complex.ofReal_one, one_mul, powDeficitCoeff_zero_zero, hsC] at hb
  have hpull : ∀ (ρ : Measure (ℝ × Vec3)) [IsFiniteMeasure ρ],
      ∫ p, (p.1 : ℂ) ^ k * (C : ℂ) ^ k ∂ρ =
      (C : ℂ) ^ k * ((∫ x, x ^ k ∂(ρ.map Prod.fst) : ℝ) : ℂ) := by
    intro ρ _
    rw [integral_map measurable_fst.aemeasurable (continuous_pow k).aestronglyMeasurable,
      ofReal_integral, ← integral_const_mul]
    congr 1; funext p; push_cast; ring
  rw [hpull ρ₁, hpull ρ₂, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt hC_pos), Real.norm_eq_abs] at hb
  have hCpow : 0 < C ^ k := pow_pos hC_pos k
  calc |∫ x, x ^ k ∂(ρ₁.map Prod.fst) - ∫ x, x ^ k ∂(ρ₂.map Prod.fst)|
      = (C ^ k * |∫ x, x ^ k ∂(ρ₁.map Prod.fst) - ∫ x, x ^ k ∂(ρ₂.map Prod.fst)|) / C ^ k := by
        field_simp [ne_of_gt hCpow]
    _ ≤ (C_M * (((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal) * (4 * (T / 4) ^ k))) / C ^ k :=
        div_le_div_of_nonneg_right hb (le_of_lt hCpow)
    _ = C₀ * (T / (4 * C)) ^ k := by
        dsimp only [C₀]
        have hdiv : (T / 4) ^ k / C ^ k = (T / (4 * C)) ^ k := by
          rw [← div_pow, div_div]
        rw [← hdiv]; ring

/-- Theorem 4, Conjunct 4: Unrestricted threshold crossings recover the full joint mixture on
`{ (λ, v) | T / (4 C) < λ }` for finite-species mixtures. -/
lemma thm4_part4 (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U C : ℝ)
    (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
    (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3)
    (B₁ B₂ : ℝ → ℝ → ℝ → ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hT : 0 < T) (hTU : T < U)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hM : SmoothDegreeOneLift Mclock)
    (hC : C = cfg.Cminus ∨
      (C = cfg.Cplus ∧ (∃ α₁ α₂, deriv Mclock α₁ ≠ deriv Mclock α₂)) ∨
      (C = cfg.Cplus ∧ (∀ E α δ, B₁ E α δ = B₁ E 0 0 ∧ B₂ E α δ = B₂ E 0 0)))
    (h1 : IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁)
    (h2 : IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂)
    (hB₁ : AdditivePeriodicBg Mclock T U B₁)
    (hB₂ : AdditivePeriodicBg Mclock T U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure T U),
      recoilSpectrumPhase B₁ (finiteMixture lam₁ vel₁) (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ (finiteMixture lam₂ vel₂) (twoCycleVel cfg) p.1 p.2.1 p.2.2) :
    (finiteMixture lam₁ vel₁).restrict { p : ℝ × Vec3 | T / (4 * C) < p.1 } =
      (finiteMixture lam₂ vel₂).restrict { p : ℝ × Vec3 | T / (4 * C) < p.1 } := by
  have hρ₁ := finiteMixture_isCompactJoint h1
  have hρ₂ := finiteMixture_isCompactJoint h2
  obtain ⟨s, C_M, hs_pm, hsC, hCM_pos, hbound⟩ :=
    threshold_poly_mode_bound hlamMin hlam hV hT hTU hU hM hC hρ₁ hρ₂ hB₁ hB₂ hspec
  have hC_pos : 0 < C := hsC ▸ channelCoeff_pos cfg s
  set R_cut : ℝ := T / (4 * C)
  have hR_pos : 0 < R_cut := by positivity
  -- Step 1: Equal mass marginals on (R_cut, ∞) via thm4_part3!
  have hmarg := thm4_part3 cfg Mclock lamMin lamMax V T U C _ _ B₁ B₂ hlamMin hlam hV hT hTU hU hM hC
    hρ₁ hρ₂ hB₁ hB₂ hspec
  -- Extract identical sets of above-threshold masses!
  have hmarg_atom : ∀ (K : ℕ) (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3),
      IsFiniteMixtureSpec lamMin lamMax V lam vel →
      (finiteMixture lam vel).map Prod.fst =
        ∑ j : Fin K, (vel j Set.univ) • Measure.dirac (lam j) := by
    intro K lam vel hspec'
    unfold finiteMixture
    ext A hA
    rw [Measure.map_apply measurable_fst hA, Measure.finsetSum_apply, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : IsFiniteMeasure (vel j) := hspec'.isFinite j
    have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Vec3) := by ext p; simp
    rw [hpre, Measure.prod_prod, Measure.smul_apply, smul_eq_mul, mul_comm]
  have hat_above : ∀ (x : ℝ) (hx : R_cut < x) (K : ℕ) (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3),
      IsFiniteMixtureSpec lamMin lamMax V lam vel →
      ((((finiteMixture lam vel).map Prod.fst).restrict (Set.Ioi R_cut)) {x} ≠ 0 ↔ x ∈ Set.range lam) := by
    intro x hx K lam vel hspec'
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    have hsing : {x} ∩ Set.Ioi R_cut = {x} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hx)
    rw [hsing, hmarg_atom K lam vel hspec', Measure.finsetSum_apply]
    constructor
    · intro hne
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x)] at hj
      by_cases hxj : lam j = x
      · exact ⟨j, hxj⟩
      · simp [hxj] at hj
    · rintro ⟨j, rfl⟩
      intro h0
      have hle := Finset.single_le_sum (f := fun i : Fin K => (vel i Set.univ • Measure.dirac (lam i)) {lam j})
        (fun _ _ => bot_le) (Finset.mem_univ j)
      rw [h0, nonpos_iff_eq_zero] at hle
      simp [hspec'.nonzero j] at hle
  -- Define finite index subsets of above-threshold species in mixture 1 and mixture 2
  set S₁ : Finset (Fin K₁) := Finset.univ.filter (fun j => R_cut < lam₁ j)
  set S₂ : Finset (Fin K₂) := Finset.univ.filter (fun j => R_cut < lam₂ j)
  -- Bijection between S₁ and S₂ preserving lam!
  have hbij_exists : ∀ j₁ ∈ S₁, ∃! j₂ : Fin K₂, j₂ ∈ S₂ ∧ lam₂ j₂ = lam₁ j₁ := by
    intro j₁ hj₁
    have hgt : R_cut < lam₁ j₁ := (Finset.mem_filter.mp hj₁).2
    have hmem : lam₁ j₁ ∈ Set.range lam₂ := by
      rw [← hat_above (lam₁ j₁) hgt K₂ lam₂ vel₂ h2, ← hmarg, hat_above (lam₁ j₁) hgt K₁ lam₁ vel₁ h1]
      exact ⟨j₁, rfl⟩
    obtain ⟨j₂, hj₂⟩ := hmem
    refine ⟨j₂, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂.symm ▸ hgt⟩, hj₂⟩, ?_⟩
    rintro j₂' ⟨_, hj₂'⟩
    exact h2.strictMono.injective (hj₂'.trans hj₂.symm)
  have hbij_rev : ∀ j₂ ∈ S₂, ∃! j₁ : Fin K₁, j₁ ∈ S₁ ∧ lam₁ j₁ = lam₂ j₂ := by
    intro j₂ hj₂
    have hgt : R_cut < lam₂ j₂ := (Finset.mem_filter.mp hj₂).2
    have hmem : lam₂ j₂ ∈ Set.range lam₁ := by
      rw [← hat_above (lam₂ j₂) hgt K₁ lam₁ vel₁ h1, hmarg, hat_above (lam₂ j₂) hgt K₂ lam₂ vel₂ h2]
      exact ⟨j₂, rfl⟩
    obtain ⟨j₁, hj₁⟩ := hmem
    refine ⟨j₁, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁.symm ▸ hgt⟩, hj₁⟩, ?_⟩
    rintro j₁' ⟨_, hj₁'⟩
    exact h1.strictMono.injective (hj₁'.trans hj₁.symm)
  -- Enumerate S₁ via Fin K_above (equiv S₁ ≃ Fin K_above) and map cleanly to S₂!
  set K_ab : ℕ := S₁.card
  let e₁ : Fin K_ab ≃ S₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
  let idx₁ : Fin K_ab → Fin K₁ := fun i => (e₁ i).1
  let idx₂ : Fin K_ab → Fin K₂ := fun i => Classical.choose (hbij_exists (idx₁ i) (e₁ i).2)
  have hidx₁_mem : ∀ i : Fin K_ab, idx₁ i ∈ S₁ := fun i => (e₁ i).2
  have hidx₂_spec : ∀ i : Fin K_ab, idx₂ i ∈ S₂ ∧ lam₂ (idx₂ i) = lam₁ (idx₁ i) :=
    fun i => (Classical.choose_spec (hbij_exists (idx₁ i) (e₁ i).2)).1
  have hlam_ab_eq : ∀ i : Fin K_ab, lam₂ (idx₂ i) = lam₁ (idx₁ i) := fun i => (hidx₂_spec i).2
  have hlam_ab_gt : ∀ i : Fin K_ab, R_cut < lam₁ (idx₁ i) := fun i => (Finset.mem_filter.mp (hidx₁_mem i)).2
  have hlam_ab_inj : Function.Injective (fun i : Fin K_ab => lam₁ (idx₁ i)) := fun i j hij =>
    e₁.injective (Subtype.ext (h1.strictMono.injective hij))
  have hsum_S₁ : ∀ (f : Fin K₁ → ℂ), ∑ j ∈ S₁, f j = ∑ i : Fin K_ab, f (idx₁ i) := by
    intro f
    symm
    refine Finset.sum_bij (fun i _ => idx₁ i) (fun i _ => hidx₁_mem i)
      (fun i₁ _ i₂ _ h => e₁.injective (Subtype.ext h))
      (fun j hj => ⟨e₁.symm ⟨j, hj⟩, Finset.mem_univ _, by simp [idx₁]⟩)
      (fun _ _ => rfl)
  have hsum_S₂ : ∀ (f : Fin K₂ → ℂ), ∑ j ∈ S₂, f j = ∑ i : Fin K_ab, f (idx₂ i) := by
    intro f
    symm
    refine Finset.sum_bij (fun i _ => idx₂ i) (fun i _ => (hidx₂_spec i).1)
      (fun i₁ _ i₂ _ h => by
        have hl : lam₁ (idx₁ i₁) = lam₁ (idx₁ i₂) := by
          rw [← hlam_ab_eq i₁, ← hlam_ab_eq i₂, h]
        exact hlam_ab_inj hl)
      (fun j₂ hj₂ => by
        obtain ⟨j₁, ⟨hj₁, hlam12⟩, _⟩ := hbij_rev j₂ hj₂
        refine ⟨e₁.symm ⟨j₁, hj₁⟩, Finset.mem_univ _, ?_⟩
        have hspec2 := hidx₂_spec (e₁.symm ⟨j₁, hj₁⟩)
        have h1eq : idx₁ (e₁.symm ⟨j₁, hj₁⟩) = j₁ := by simp [idx₁]
        rw [h1eq] at hspec2
        exact h2.strictMono.injective (hspec2.2.trans hlam12))
      (fun _ _ => rfl)
  -- Helper: integral of (x.1)^n * powDeficitCoeff cfg s n x.2 (a, b) over finiteMixture
  have hmix_int : ∀ (K : ℕ) (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3),
      IsFiniteMixtureSpec lamMin lamMax V lam vel → ∀ (n a b : ℕ),
      ∫ x, (x.1 : ℂ) ^ n * powDeficitCoeff cfg s n x.2 (a, b) ∂(finiteMixture lam vel) =
      ∑ j : Fin K, (lam j : ℂ) ^ n * ∫ v, powDeficitCoeff cfg s n v (a, b) ∂(vel j) := by
    intro K lam vel hspec' n a b
    unfold finiteMixture
    have hint_j : ∀ j : Fin K, Integrable (fun x : ℝ × Vec3 =>
        (x.1 : ℂ) ^ n * powDeficitCoeff cfg s n x.2 (a, b))
        ((Measure.dirac (lam j)).prod (vel j)) := by
      intro j
      have : IsFiniteMeasure (vel j) := hspec'.isFinite j
      have hcont : Continuous (fun v : Vec3 => (lam j : ℂ) ^ n * powDeficitCoeff cfg s n v (a, b)) :=
        continuous_const.mul (powDeficitCoeff_continuous cfg s n (a, b))
      obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn hcont.continuousOn
      refine Integrable.mono' (integrable_const Mb)
        (((Complex.continuous_ofReal.comp continuous_fst).pow n).mul
          ((powDeficitCoeff_continuous cfg s n (a, b)).comp continuous_snd)).aestronglyMeasurable ?_
      have hae1 : ∀ᵐ x ∂((Measure.dirac (lam j)).prod (vel j)), x.1 = lam j :=
        Measure.quasiMeasurePreserving_fst.ae
          ((ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl)
      have hae2 : ∀ᵐ x ∂((Measure.dirac (lam j)).prod (vel j)), x.2 ∈ Metric.closedBall (0 : Vec3) V :=
        Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (hspec'.support_vel j))
      filter_upwards [hae1, hae2] with x hx1 hx2; rw [hx1]; exact hMb x.2 hx2
    rw [integral_finsetSum_measure (fun j _ => hint_j j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : IsFiniteMeasure (vel j) := hspec'.isFinite j
    rw [integral_prod _ (hint_j j), integral_dirac]; dsimp only
    exact integral_const_mul _ _
  -- Helper: uniform polynomial bound on ‖∫ v, powDeficitCoeff cfg s n v (a, b) ∂μ‖ ≤ B * C^n * (n + 1)^(a + b)
  have hpowDef_bound : ∀ (a b : ℕ) (μ : Measure Vec3) [IsFiniteMeasure μ],
      μ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
        ‖∫ v, powDeficitCoeff cfg s n v (a, b) ∂μ‖ ≤ B * C ^ n * ((n : ℝ) + 1) ^ (a + b) := by
    intro a b μ _ hμ
    have hex' : ∀ ℓ : ℕ, ∃ Mℓ : ℝ, 0 ≤ Mℓ ∧
        ∀ v ∈ Metric.closedBall (0 : Vec3) V, ‖v0PowCoeff cfg s v ℓ (a, b)‖ ≤ Mℓ := by
      intro ℓ
      obtain ⟨Mℓ, hMℓ⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn
        (v0PowCoeff_continuous cfg s ℓ (a, b)).continuousOn
      exact ⟨max 0 Mℓ, le_max_left _ _, fun v hv => le_trans (hMℓ v hv) (le_max_right _ _)⟩
    choose Mf hMf0 hMf using hex'
    set B : ℝ := (μ Set.univ).toReal * ∑ ℓ ∈ Finset.range (a + b + 1), Mf ℓ
    refine ⟨B, mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun ℓ _ => hMf0 ℓ), fun n => ?_⟩
    have hpt : ∀ v ∈ Metric.closedBall (0 : Vec3) V,
        ‖powDeficitCoeff cfg s n v (a, b)‖ ≤
          C ^ n * ((n : ℝ) + 1) ^ (a + b) * ∑ ℓ ∈ Finset.range (a + b + 1), Mf ℓ := by
      intro v hv
      unfold powDeficitCoeff
      rw [hsC, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hC_pos)]
      have hsum_le : ‖∑ ℓ ∈ Finset.range (a + b + 1), ((Nat.choose n ℓ : ℕ) : ℂ) * v0PowCoeff cfg s v ℓ (a, b)‖ ≤
          ((n : ℝ) + 1) ^ (a + b) * ∑ ℓ ∈ Finset.range (a + b + 1), Mf ℓ := by
        calc ‖∑ ℓ ∈ Finset.range (a + b + 1), ((Nat.choose n ℓ : ℕ) : ℂ) * v0PowCoeff cfg s v ℓ (a, b)‖
            ≤ ∑ ℓ ∈ Finset.range (a + b + 1), ‖((Nat.choose n ℓ : ℕ) : ℂ) * v0PowCoeff cfg s v ℓ (a, b)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ ℓ ∈ Finset.range (a + b + 1), ((n : ℝ) + 1) ^ (a + b) * Mf ℓ := by
              refine Finset.sum_le_sum fun ℓ hℓ => ?_
              have hℓ_le : ℓ ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
              rw [norm_mul, Complex.norm_natCast]
              have hch : (Nat.choose n ℓ : ℝ) ≤ ((n : ℝ) + 1) ^ (a + b) := by
                have h1 : (Nat.choose n ℓ : ℝ) ≤ (n : ℝ) ^ ℓ := by exact_mod_cast Nat.choose_le_pow n ℓ
                have h2 : (n : ℝ) ^ ℓ ≤ ((n : ℝ) + 1) ^ ℓ := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) ℓ
                have h3 : ((n : ℝ) + 1) ^ ℓ ≤ ((n : ℝ) + 1) ^ (a + b) :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hℓ_le
                exact le_trans h1 (le_trans h2 h3)
              exact mul_le_mul hch (hMf ℓ v hv) (norm_nonneg _) (by positivity)
          _ = ((n : ℝ) + 1) ^ (a + b) * ∑ ℓ ∈ Finset.range (a + b + 1), Mf ℓ := by rw [← Finset.mul_sum]
      calc C ^ n * ‖∑ ℓ ∈ Finset.range (a + b + 1), ((Nat.choose n ℓ : ℕ) : ℂ) * v0PowCoeff cfg s v ℓ (a, b)‖
          ≤ C ^ n * (((n : ℝ) + 1) ^ (a + b) * ∑ ℓ ∈ Finset.range (a + b + 1), Mf ℓ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = C ^ n * ((n : ℝ) + 1) ^ (a + b) * ∑ ℓ ∈ Finset.range (a + b + 1), Mf ℓ := by ring
    calc ‖∫ v, powDeficitCoeff cfg s n v (a, b) ∂μ‖
        ≤ ∫ v, ‖powDeficitCoeff cfg s n v (a, b)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, C ^ n * ((n : ℝ) + 1) ^ (a + b) * ∑ ℓ ∈ Finset.range (a + b + 1), Mf ℓ ∂μ := by
          refine integral_mono_ae ?_ (integrable_const _) ?_
          · refine Integrable.mono' (integrable_const (C ^ n * ((n : ℝ) + 1) ^ (a + b) * ∑ ℓ ∈ Finset.range (a + b + 1), Mf ℓ))
              (powDeficitCoeff_continuous cfg s n (a, b)).norm.aestronglyMeasurable ?_
            filter_upwards [ae_iff.mpr hμ] with v hv
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt v hv
          · filter_upwards [ae_iff.mpr hμ] with v hv; exact hpt v hv
      _ = B * C ^ n * ((n : ℝ) + 1) ^ (a + b) := by
          simp only [integral_const, smul_eq_mul, Measure.real, B]; ring
  -- Step 2: Strong induction on m = min p q' to prove equal deficit moments for EVERY above-threshold species!
  have hdef_ind : ∀ (m : ℕ) (p q' : ℕ), min p q' = m → ∀ (i : Fin K_ab) (k : ℕ),
      ∫ v, powDeficitCoeff cfg s k v (p, q') ∂(vel₁ (idx₁ i)) =
      ∫ v, powDeficitCoeff cfg s k v (p, q') ∂(vel₂ (idx₂ i)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro p q' hmin
      let Dpoly : Fin K_ab → Polynomial ℂ := fun i =>
        ∑ ℓ ∈ Finset.range (p + q' + 1),
          Polynomial.C (((Nat.factorial ℓ : ℂ)⁻¹) *
            ((∫ v, v0PowCoeff cfg s v ℓ (p, q') ∂(vel₁ (idx₁ i))) -
             (∫ v, v0PowCoeff cfg s v ℓ (p, q') ∂(vel₂ (idx₂ i))))) *
          fallingPoly ℂ ℓ
      have hD_eval : ∀ (i : Fin K_ab) (k : ℕ),
          (C : ℂ) ^ k * (Dpoly i).eval (k : ℂ) =
            (∫ v, powDeficitCoeff cfg s k v (p, q') ∂(vel₁ (idx₁ i))) -
            (∫ v, powDeficitCoeff cfg s k v (p, q') ∂(vel₂ (idx₂ i))) := by
        intro i k
        have : IsFiniteMeasure (vel₁ (idx₁ i)) := h1.isFinite (idx₁ i)
        have : IsFiniteMeasure (vel₂ (idx₂ i)) := h2.isFinite (idx₂ i)
        have hint : ∀ (μ : Measure Vec3) [IsFiniteMeasure μ],
            μ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 → ∀ ℓ,
            Integrable (fun v => v0PowCoeff cfg s v ℓ (p, q')) μ := by
          intro μ _ hμ ℓ
          obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn
            (v0PowCoeff_continuous cfg s ℓ (p, q')).continuousOn
          refine Integrable.mono' (integrable_const Mb)
            (v0PowCoeff_continuous cfg s ℓ (p, q')).aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hμ] with v hv; exact hMb v hv
        have hexp : ∀ (μ : Measure Vec3) [IsFiniteMeasure μ],
            μ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
            ∫ v, powDeficitCoeff cfg s k v (p, q') ∂μ =
            (C : ℂ) ^ k *
              ∑ ℓ ∈ Finset.range (p + q' + 1),
                ((Nat.choose k ℓ : ℕ) : ℂ) * ∫ v, v0PowCoeff cfg s v ℓ (p, q') ∂μ := by
          intro μ _ hμ
          unfold powDeficitCoeff
          rw [hsC, integral_const_mul, integral_finsetSum _ fun ℓ _ => (hint μ hμ ℓ).const_mul _]
          congr 1; refine Finset.sum_congr rfl fun ℓ _ => integral_const_mul _ _
        rw [hexp (vel₁ (idx₁ i)) (h1.support_vel (idx₁ i)),
          hexp (vel₂ (idx₂ i)) (h2.support_vel (idx₂ i)), ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        simp only [Dpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [choose_eq_fallingPoly_div ℓ k]; ring
      -- Bound every r-term (0 ≤ r ≤ min p q') of at-or-below-threshold species!
      have hbelow_bound : ∀ r : ℕ, ∃ B_r : ℝ, 0 ≤ B_r ∧ ∀ k : ℕ, r ≤ k →
          ‖((chebPoly T k).coeff (k - r) : ℂ) *
            ((∑ j ∈ S₁ᶜ, (lam₁ j : ℂ) ^ (k - r) *
                ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₁ j)) -
             (∑ j ∈ S₂ᶜ, (lam₂ j : ℂ) ^ (k - r) *
                ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₂ j)))‖ ≤
          B_r * C ^ k * ((k : ℝ) + 1) ^ (p + q' + r) * R_cut ^ k := by
        intro r
        have hb1 : ∀ j : Fin K₁, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
            ‖∫ v, powDeficitCoeff cfg s n v (p - r, q' - r) ∂(vel₁ j)‖ ≤
              B * C ^ n * ((n : ℝ) + 1) ^ ((p - r) + (q' - r)) := fun j =>
          haveI := h1.isFinite j
          hpowDef_bound (p - r) (q' - r) (vel₁ j) (h1.support_vel j)
        have hb2 : ∀ j : Fin K₂, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
            ‖∫ v, powDeficitCoeff cfg s n v (p - r, q' - r) ∂(vel₂ j)‖ ≤
              B * C ^ n * ((n : ℝ) + 1) ^ ((p - r) + (q' - r)) := fun j =>
          haveI := h2.isFinite j
          hpowDef_bound (p - r) (q' - r) (vel₂ j) (h2.support_vel j)
        choose B1 hB10 hB1 using hb1
        choose B2 hB20 hB2 using hb2
        set Bsum : ℝ := (∑ j ∈ S₁ᶜ, B1 j) + (∑ j ∈ S₂ᶜ, B2 j)
        refine ⟨4 ^ r * Bsum, mul_nonneg (by positivity)
          (add_nonneg (Finset.sum_nonneg fun j _ => hB10 j) (Finset.sum_nonneg fun j _ => hB20 j)),
          fun k hrk => ?_⟩
        have hch : |(chebPoly T k).coeff (k - r)| ≤ ((k : ℝ) + 1) ^ r * T ^ r := by
          calc |(chebPoly T k).coeff (k - r)|
              ≤ ((k.choose r : ℕ) : ℝ) * T ^ r := chebPoly_coeff_bound (le_of_lt hT) k r hrk
            _ ≤ ((k : ℝ) + 1) ^ r * T ^ r := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have h1' : (k.choose r : ℝ) ≤ (k : ℝ) ^ r := by exact_mod_cast Nat.choose_le_pow k r
                exact le_trans h1' (pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) r)
        have hterm1 : ∀ j ∈ S₁ᶜ,
            ‖(lam₁ j : ℂ) ^ (k - r) * ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₁ j)‖ ≤
            B1 j * (C * R_cut) ^ (k - r) * ((k : ℝ) + 1) ^ (p + q') := by
          intro j hj
          have hle_R : lam₁ j ≤ R_cut := by
            simp only [S₁, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
            exact hj
          have hpos_j : 0 < lam₁ j := lt_of_lt_of_le hlamMin (h1.mem_Icc j).1
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos_j)]
          have hp1 : (lam₁ j) ^ (k - r) ≤ R_cut ^ (k - r) :=
            pow_le_pow_left₀ (le_of_lt hpos_j) hle_R (k - r)
          have hp2 : (((k - r : ℕ) : ℝ) + 1) ^ ((p - r) + (q' - r)) ≤ ((k : ℝ) + 1) ^ (p + q') := by
            have ha : (((k - r : ℕ) : ℝ) + 1) ≤ (k : ℝ) + 1 := by
              have : ((k - r : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k r)
              linarith
            calc (((k - r : ℕ) : ℝ) + 1) ^ ((p - r) + (q' - r))
                ≤ ((k : ℝ) + 1) ^ ((p - r) + (q' - r)) := pow_le_pow_left₀ (by positivity) ha _
              _ ≤ ((k : ℝ) + 1) ^ (p + q') :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by omega)
          calc (lam₁ j) ^ (k - r) * ‖∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₁ j)‖
              ≤ R_cut ^ (k - r) * (B1 j * C ^ (k - r) * (((k - r : ℕ) : ℝ) + 1) ^ ((p - r) + (q' - r))) :=
                mul_le_mul hp1 (hB1 j (k - r)) (norm_nonneg _) (by positivity)
            _ ≤ R_cut ^ (k - r) * (B1 j * C ^ (k - r) * ((k : ℝ) + 1) ^ (p + q')) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp2 (mul_nonneg (hB10 j) (by positivity))) (by positivity)
            _ = B1 j * (C * R_cut) ^ (k - r) * ((k : ℝ) + 1) ^ (p + q') := by rw [mul_pow]; ring
        have hterm2 : ∀ j ∈ S₂ᶜ,
            ‖(lam₂ j : ℂ) ^ (k - r) * ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₂ j)‖ ≤
            B2 j * (C * R_cut) ^ (k - r) * ((k : ℝ) + 1) ^ (p + q') := by
          intro j hj
          have hle_R : lam₂ j ≤ R_cut := by
            simp only [S₂, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
            exact hj
          have hpos_j : 0 < lam₂ j := lt_of_lt_of_le hlamMin (h2.mem_Icc j).1
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos_j)]
          have hp1 : (lam₂ j) ^ (k - r) ≤ R_cut ^ (k - r) :=
            pow_le_pow_left₀ (le_of_lt hpos_j) hle_R (k - r)
          have hp2 : (((k - r : ℕ) : ℝ) + 1) ^ ((p - r) + (q' - r)) ≤ ((k : ℝ) + 1) ^ (p + q') := by
            have ha : (((k - r : ℕ) : ℝ) + 1) ≤ (k : ℝ) + 1 := by
              have : ((k - r : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k r)
              linarith
            calc (((k - r : ℕ) : ℝ) + 1) ^ ((p - r) + (q' - r))
                ≤ ((k : ℝ) + 1) ^ ((p - r) + (q' - r)) := pow_le_pow_left₀ (by positivity) ha _
              _ ≤ ((k : ℝ) + 1) ^ (p + q') :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by omega)
          calc (lam₂ j) ^ (k - r) * ‖∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₂ j)‖
              ≤ R_cut ^ (k - r) * (B2 j * C ^ (k - r) * (((k - r : ℕ) : ℝ) + 1) ^ ((p - r) + (q' - r))) :=
                mul_le_mul hp1 (hB2 j (k - r)) (norm_nonneg _) (by positivity)
            _ ≤ R_cut ^ (k - r) * (B2 j * C ^ (k - r) * ((k : ℝ) + 1) ^ (p + q')) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp2 (mul_nonneg (hB20 j) (by positivity))) (by positivity)
            _ = B2 j * (C * R_cut) ^ (k - r) * ((k : ℝ) + 1) ^ (p + q') := by rw [mul_pow]; ring
        have hdiff_le : ‖(∑ j ∈ S₁ᶜ, (lam₁ j : ℂ) ^ (k - r) *
                ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₁ j)) -
             (∑ j ∈ S₂ᶜ, (lam₂ j : ℂ) ^ (k - r) *
                ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₂ j))‖ ≤
            Bsum * (C * R_cut) ^ (k - r) * ((k : ℝ) + 1) ^ (p + q') := by
          calc ‖(∑ j ∈ S₁ᶜ, _) - (∑ j ∈ S₂ᶜ, _)‖
              ≤ ‖∑ j ∈ S₁ᶜ, _‖ + ‖∑ j ∈ S₂ᶜ, _‖ := norm_sub_le _ _
            _ ≤ (∑ j ∈ S₁ᶜ, B1 j * (C * R_cut) ^ (k - r) * ((k : ℝ) + 1) ^ (p + q')) +
                (∑ j ∈ S₂ᶜ, B2 j * (C * R_cut) ^ (k - r) * ((k : ℝ) + 1) ^ (p + q')) :=
                add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm1))
                  ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm2))
            _ = Bsum * (C * R_cut) ^ (k - r) * ((k : ℝ) + 1) ^ (p + q') := by
                dsimp only [Bsum]; rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; ring
        have hCR_eq : C * R_cut = T / 4 := by dsimp only [R_cut]; field_simp [ne_of_gt hC_pos]
        have hpow_comb : T ^ r * (C * R_cut) ^ (k - r) = 4 ^ r * (C * R_cut) ^ k := by
          rw [hCR_eq]
          have hTr : T ^ r = 4 ^ r * (T / 4) ^ r := by rw [← mul_pow]; congr 1; ring
          rw [hTr, mul_assoc, ← pow_add, Nat.add_sub_of_le hrk]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |(chebPoly T k).coeff (k - r)| * ‖(∑ j ∈ S₁ᶜ, _) - (∑ j ∈ S₂ᶜ, _)‖
            ≤ (((k : ℝ) + 1) ^ r * T ^ r) * (Bsum * (C * R_cut) ^ (k - r) * ((k : ℝ) + 1) ^ (p + q')) :=
              mul_le_mul hch hdiff_le (norm_nonneg _) (by positivity)
          _ = Bsum * (T ^ r * (C * R_cut) ^ (k - r)) * (((k : ℝ) + 1) ^ (p + q') * ((k : ℝ) + 1) ^ r) := by ring
          _ = Bsum * (4 ^ r * (C * R_cut) ^ k) * ((k : ℝ) + 1) ^ (p + q' + r) := by
              rw [hpow_comb, ← pow_add]
          _ = (4 ^ r * Bsum) * C ^ k * ((k : ℝ) + 1) ^ (p + q' + r) * R_cut ^ k := by
              rw [mul_pow]; ring
      choose Br hBr0 hBr using hbelow_bound
      obtain ⟨k₀, hk₀⟩ := hbound q'
      set C_tot : ℝ :=
        C_M * (((finiteMixture lam₁ vel₁ Set.univ).toReal + (finiteMixture lam₂ vel₂ Set.univ).toReal) * 4) +
        ∑ r ∈ Finset.range (min p q' + 1), Br r
      set M_exp : ℕ := p + q' + min p q'
      have hpeel_bound : ∀ k ≥ max k₀ (max p q' + 1),
          ‖∑ i : Fin K_ab, (lam₁ (idx₁ i) : ℂ) ^ k * (Dpoly i).eval (k : ℂ)‖ ≤
            C_tot * ((k : ℝ) + 1) ^ M_exp * R_cut ^ k := by
        intro k hk
        have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) hk
        have hkp : p < k := by have := le_trans (le_max_right _ _) hk; omega
        have hkq : q' < k := by have := le_trans (le_max_right _ _) hk; omega
        have hk1 : 1 ≤ k := by omega
        have hb := hk₀ k p hk0 hkp hkq (chebPoly T k)
          (((finiteMixture lam₁ vel₁ Set.univ).toReal + (finiteMixture lam₂ vel₂ Set.univ).toReal) * (4 * (T / 4) ^ k))
          (le_of_eq (chebPoly_natDegree T k)) (chebPoly_eval_T T hk1) (by positivity)
          (fun α δ => thresholdErrTerm_sub_le hlamMin (by positivity)
            (fun x hx => chebPoly_eval_bound_Icc hT hk1 hx) hρ₁ hρ₂ α δ)
        -- Split polyDeficitMode ρ₁ - polyDeficitMode ρ₂ into r = 0 above-threshold + all below-threshold terms!
        -- Notice: for r ≥ 1, ALL above-threshold terms CANCEL by IH!
        have hsplit_poly : polyDeficitMode cfg s (chebPoly T k) (finiteMixture lam₁ vel₁) k p q' -
            polyDeficitMode cfg s (chebPoly T k) (finiteMixture lam₂ vel₂) k p q' =
            (C : ℂ) ^ k * (∑ i : Fin K_ab, (lam₁ (idx₁ i) : ℂ) ^ k * (Dpoly i).eval (k : ℂ)) +
            ∑ r ∈ Finset.range (min p q' + 1),
              ((chebPoly T k).coeff (k - r) : ℂ) *
                ((∑ j ∈ S₁ᶜ, (lam₁ j : ℂ) ^ (k - r) *
                    ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₁ j)) -
                 (∑ j ∈ S₂ᶜ, (lam₂ j : ℂ) ^ (k - r) *
                    ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₂ j))) := by
          unfold polyDeficitMode
          rw [← Finset.sum_sub_distrib]
          have hterm_split : ∀ r ∈ Finset.range (min p q' + 1),
              ((chebPoly T k).coeff (k - r) : ℂ) *
                ∫ x, (x.1 : ℂ) ^ (k - r) * powDeficitCoeff cfg s (k - r) x.2 (p - r, q' - r)
                  ∂(finiteMixture lam₁ vel₁) -
              ((chebPoly T k).coeff (k - r) : ℂ) *
                ∫ x, (x.1 : ℂ) ^ (k - r) * powDeficitCoeff cfg s (k - r) x.2 (p - r, q' - r)
                  ∂(finiteMixture lam₂ vel₂) =
              (if r = 0 then (C : ℂ) ^ k * (∑ i : Fin K_ab, (lam₁ (idx₁ i) : ℂ) ^ k * (Dpoly i).eval (k : ℂ))
               else 0) +
              ((chebPoly T k).coeff (k - r) : ℂ) *
                ((∑ j ∈ S₁ᶜ, (lam₁ j : ℂ) ^ (k - r) *
                    ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₁ j)) -
                 (∑ j ∈ S₂ᶜ, (lam₂ j : ℂ) ^ (k - r) *
                    ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₂ j))) := by
            intro r hr
            rw [hmix_int K₁ lam₁ vel₁ h1, hmix_int K₂ lam₂ vel₂ h2, ← mul_sub]
            rw [← Finset.sum_add_sum_compl S₁, ← Finset.sum_add_sum_compl S₂]
            rw [hsum_S₁, hsum_S₂]
            have halg : ∀ (a₁ b₁ a₂ b₂ : ℂ), (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) := fun _ _ _ _ => by ring
            rw [halg, mul_add]
            congr 1
            cases r with
            | zero =>
              simp only [↓reduceIte, Nat.sub_zero, chebPoly_coeff_top, Complex.ofReal_one, one_mul]
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hlam_ab_eq i, ← mul_sub, ← hD_eval i k]; ring
            | succ r' =>
              simp only [Nat.succ_ne_zero, ↓reduceIte]
              have hr_lt : r' < min p q' := by
                have := Finset.mem_range.mp hr; omega
              have hmin' : min (p - (r' + 1)) (q' - (r' + 1)) < m := by omega
              have hzero : (∑ i : Fin K_ab, (lam₁ (idx₁ i) : ℂ) ^ (k - (r' + 1)) *
                    ∫ v, powDeficitCoeff cfg s (k - (r' + 1)) v (p - (r' + 1), q' - (r' + 1)) ∂(vel₁ (idx₁ i))) -
                  (∑ i : Fin K_ab, (lam₂ (idx₂ i) : ℂ) ^ (k - (r' + 1)) *
                    ∫ v, powDeficitCoeff cfg s (k - (r' + 1)) v (p - (r' + 1), q' - (r' + 1)) ∂(vel₂ (idx₂ i))) = 0 := by
                rw [sub_eq_zero]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hlam_ab_eq i,
                  ih (min (p - (r' + 1)) (q' - (r' + 1))) hmin' (p - (r' + 1)) (q' - (r' + 1)) rfl i (k - (r' + 1))]
              rw [hzero, mul_zero]
          rw [Finset.sum_congr rfl hterm_split, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_range.mpr (Nat.succ_pos _)]
        -- Triangle inequality: ‖C^k * sum‖ ≤ ‖polyDeficitMode diff‖ + ∑ ‖below r‖
        have hC_sum : ‖(C : ℂ) ^ k * (∑ i : Fin K_ab, (lam₁ (idx₁ i) : ℂ) ^ k * (Dpoly i).eval (k : ℂ))‖ ≤
            C_tot * C ^ k * ((k : ℝ) + 1) ^ M_exp * R_cut ^ k := by
          have hrearr : (C : ℂ) ^ k * (∑ i : Fin K_ab, (lam₁ (idx₁ i) : ℂ) ^ k * (Dpoly i).eval (k : ℂ)) =
              (polyDeficitMode cfg s (chebPoly T k) (finiteMixture lam₁ vel₁) k p q' -
               polyDeficitMode cfg s (chebPoly T k) (finiteMixture lam₂ vel₂) k p q') -
              ∑ r ∈ Finset.range (min p q' + 1),
                ((chebPoly T k).coeff (k - r) : ℂ) *
                  ((∑ j ∈ S₁ᶜ, (lam₁ j : ℂ) ^ (k - r) *
                      ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₁ j)) -
                   (∑ j ∈ S₂ᶜ, (lam₂ j : ℂ) ^ (k - r) *
                      ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₂ j))) := by
            rw [hsplit_poly]; ring
          rw [hrearr]
          have hbelow_sum : ‖∑ r ∈ Finset.range (min p q' + 1),
              ((chebPoly T k).coeff (k - r) : ℂ) *
                ((∑ j ∈ S₁ᶜ, (lam₁ j : ℂ) ^ (k - r) *
                    ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₁ j)) -
                 (∑ j ∈ S₂ᶜ, (lam₂ j : ℂ) ^ (k - r) *
                    ∫ v, powDeficitCoeff cfg s (k - r) v (p - r, q' - r) ∂(vel₂ j)))‖ ≤
              (∑ r ∈ Finset.range (min p q' + 1), Br r) * C ^ k * ((k : ℝ) + 1) ^ M_exp * R_cut ^ k := by
            calc ‖∑ r ∈ Finset.range (min p q' + 1), _‖
                ≤ ∑ r ∈ Finset.range (min p q' + 1), ‖_‖ := norm_sum_le _ _
              _ ≤ ∑ r ∈ Finset.range (min p q' + 1), Br r * C ^ k * ((k : ℝ) + 1) ^ M_exp * R_cut ^ k := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  have hr_le : r ≤ min p q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                  have hrk : r ≤ k := le_trans hr_le (le_trans (min_le_left p q') (le_of_lt hkp))
                  calc _ ≤ Br r * C ^ k * ((k : ℝ) + 1) ^ (p + q' + r) * R_cut ^ k := hBr r k hrk
                    _ ≤ Br r * C ^ k * ((k : ℝ) + 1) ^ M_exp * R_cut ^ k := by
                        refine mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left
                            (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by dsimp only [M_exp]; omega))
                            (mul_nonneg (hBr0 r) (by positivity))) (by positivity)
              _ = (∑ r ∈ Finset.range (min p q' + 1), Br r) * C ^ k * ((k : ℝ) + 1) ^ M_exp * R_cut ^ k := by
                  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
          have hb_rew : C_M * (((finiteMixture lam₁ vel₁ Set.univ).toReal +
              (finiteMixture lam₂ vel₂ Set.univ).toReal) * (4 * (T / 4) ^ k)) ≤
              (C_M * (((finiteMixture lam₁ vel₁ Set.univ).toReal +
                (finiteMixture lam₂ vel₂ Set.univ).toReal) * 4)) * C ^ k * ((k : ℝ) + 1) ^ M_exp * R_cut ^ k := by
            have hT4 : (T / 4) ^ k = C ^ k * R_cut ^ k := by
              rw [← mul_pow]; congr 1; dsimp only [R_cut]; field_simp [ne_of_gt hC_pos]
            have h1k : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ M_exp :=
              one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
            rw [hT4]
            have hnn : 0 ≤ C_M * (((finiteMixture lam₁ vel₁ Set.univ).toReal +
                (finiteMixture lam₂ vel₂ Set.univ).toReal) * 4) * C ^ k * R_cut ^ k := by positivity
            calc C_M * (((finiteMixture lam₁ vel₁ Set.univ).toReal +
                    (finiteMixture lam₂ vel₂ Set.univ).toReal) * (4 * (C ^ k * R_cut ^ k)))
                = (C_M * (((finiteMixture lam₁ vel₁ Set.univ).toReal +
                    (finiteMixture lam₂ vel₂ Set.univ).toReal) * 4) * C ^ k * R_cut ^ k) * 1 := by ring
              _ ≤ (C_M * (((finiteMixture lam₁ vel₁ Set.univ).toReal +
                    (finiteMixture lam₂ vel₂ Set.univ).toReal) * 4) * C ^ k * R_cut ^ k) * ((k : ℝ) + 1) ^ M_exp :=
                  mul_le_mul_of_nonneg_left h1k hnn
              _ = _ := by ring
          calc ‖_ - _‖ ≤ ‖polyDeficitMode cfg s (chebPoly T k) (finiteMixture lam₁ vel₁) k p q' -
                  polyDeficitMode cfg s (chebPoly T k) (finiteMixture lam₂ vel₂) k p q'‖ +
                ‖∑ r ∈ Finset.range (min p q' + 1), _‖ := norm_sub_le _ _
            _ ≤ _ := add_le_add (le_trans hb hb_rew) hbelow_sum
            _ = C_tot * C ^ k * ((k : ℝ) + 1) ^ M_exp * R_cut ^ k := by dsimp only [C_tot]; ring
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hC_pos)] at hC_sum
        have hCpow : 0 < C ^ k := pow_pos hC_pos k
        calc ‖∑ i : Fin K_ab, (lam₁ (idx₁ i) : ℂ) ^ k * (Dpoly i).eval (k : ℂ)‖
            = (C ^ k * ‖∑ i : Fin K_ab, (lam₁ (idx₁ i) : ℂ) ^ k * (Dpoly i).eval (k : ℂ)‖) / C ^ k := by
              field_simp [ne_of_gt hCpow]
          _ ≤ (C_tot * C ^ k * ((k : ℝ) + 1) ^ M_exp * R_cut ^ k) / C ^ k :=
              div_le_div_of_nonneg_right hC_sum (le_of_lt hCpow)
          _ = C_tot * ((k : ℝ) + 1) ^ M_exp * R_cut ^ k := by field_simp [ne_of_gt hCpow]
      have hC_tot0 : 0 ≤ C_tot := add_nonneg (by positivity) (Finset.sum_nonneg fun r _ => hBr0 r)
      have hD0 : ∀ i : Fin K_ab, Dpoly i = 0 :=
        exp_poly_peeling (R := R_cut) (C₀ := C_tot) (M := M_exp) (k₀ := max k₀ (max p q' + 1))
          (le_of_lt hR_pos) hC_tot0 hlam_ab_inj hlam_ab_gt hpeel_bound
      intro i k
      have h := hD_eval i k
      rw [hD0 i, Polynomial.eval_zero, mul_zero] at h
      exact sub_eq_zero.mp h.symm
  -- Step 3: Harmonic boundary inversion gives vel₁ (idx₁ i) = vel₂ (idx₂ i) for every above-threshold i!
  have hvel_ab_eq : ∀ i : Fin K_ab, vel₁ (idx₁ i) = vel₂ (idx₂ i) := by
    intro i
    have : IsFiniteMeasure (vel₁ (idx₁ i)) := h1.isFinite (idx₁ i)
    have : IsFiniteMeasure (vel₂ (idx₂ i)) := h2.isFinite (idx₂ i)
    refine harmonic_boundary_inversion cfg (h1.support_vel (idx₁ i)) (h2.support_vel (idx₂ i)) fun k α δ => ?_
    have hint_pq : ∀ (μ : Measure Vec3) [IsFiniteMeasure μ],
        μ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 → ∀ pq : ℕ × ℕ,
        Integrable (fun v => powDeficitCoeff cfg s k v pq) μ := by
      intro μ _ hμ pq
      obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn
        (powDeficitCoeff_continuous cfg s k pq).continuousOn
      refine Integrable.mono' (integrable_const Mb)
        (powDeficitCoeff_continuous cfg s k pq).aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hμ] with v hv; exact hMb v hv
    apply Complex.ofReal_injective
    rw [ofReal_integral, ofReal_integral]
    have hexp_m : ∀ (μ : Measure Vec3) [IsFiniteMeasure μ],
        μ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
        ∫ v, ((‖v - twoCycleVel cfg α δ‖ ^ (2 * k) : ℝ) : ℂ) ∂μ =
        ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
          (∫ v, powDeficitCoeff cfg s k v pq ∂μ) *
          Complex.exp (Complex.I * (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) +
            ((k : ℂ) - (pq.2 : ℂ)) * (s : ℂ) * (δ : ℂ))) := by
      intro μ _ hμ
      have hpt : ∀ v : Vec3, ((‖v - twoCycleVel cfg α δ‖ ^ (2 * k) : ℝ) : ℂ) =
          ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
            powDeficitCoeff cfg s k v pq *
            Complex.exp (Complex.I * (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) +
              ((k : ℂ) - (pq.2 : ℂ)) * (s : ℂ) * (δ : ℂ))) := by
        intro v; rw [pow_mul]
        simpa using norm_sub_twoCycleVel_pow_expand cfg s hs_pm k v α δ
      simp_rw [hpt]
      rw [integral_finsetSum _ fun pq _ => (hint_pq μ hμ pq).mul_const _]
      refine Finset.sum_congr rfl fun pq _ => integral_mul_const _ _
    rw [hexp_m (vel₁ (idx₁ i)) (h1.support_vel (idx₁ i)), hexp_m (vel₂ (idx₂ i)) (h2.support_vel (idx₂ i))]
    refine Finset.sum_congr rfl fun pq _ => by rw [hdef_ind (min pq.1 pq.2) pq.1 pq.2 rfl i k]
  -- Step 4: Conclude equality of restricted finite mixtures on {p | R_cut < p.1}!
  have hrestrict_eq : ∀ (K : ℕ) (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3),
      IsFiniteMixtureSpec lamMin lamMax V lam vel →
      (finiteMixture lam vel).restrict { p : ℝ × Vec3 | R_cut < p.1 } =
      ∑ j ∈ Finset.univ.filter (fun j : Fin K => R_cut < lam j), (Measure.dirac (lam j)).prod (vel j) := by
    intro K lam vel hspec'
    have hmeas_S : MeasurableSet { p : ℝ × Vec3 | R_cut < p.1 } :=
      measurableSet_lt measurable_const measurable_fst
    ext A hA
    rw [Measure.restrict_apply hA, Measure.finsetSum_apply]
    unfold finiteMixture
    rw [Measure.finsetSum_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin K => R_cut < lam j)]
    have hbelow0 : ∑ j ∈ Finset.univ.filter (fun j : Fin K => ¬ R_cut < lam j),
        ((Measure.dirac (lam j)).prod (vel j)) (A ∩ { p : ℝ × Vec3 | R_cut < p.1 }) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hle : ¬ R_cut < lam j := (Finset.mem_filter.mp hj).2
      have : IsFiniteMeasure (vel j) := hspec'.isFinite j
      refine measure_mono_null (Set.inter_subset_right) ?_
      have hpre : { p : ℝ × Vec3 | R_cut < p.1 } = Set.Ioi R_cut ×ˢ (Set.univ : Set Vec3) := by ext p; simp
      rw [hpre, Measure.prod_prod, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hle), zero_mul]
    rw [hbelow0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hgt : R_cut < lam j := (Finset.mem_filter.mp hj).2
    have : IsFiniteMeasure (vel j) := hspec'.isFinite j
    have hcompl0 : ((Measure.dirac (lam j)).prod (vel j)) { p : ℝ × Vec3 | R_cut < p.1 }ᶜ = 0 := by
      have hpre : ({ p : ℝ × Vec3 | R_cut < p.1 } : Set (ℝ × Vec3))ᶜ =
          (Set.Ioi R_cut)ᶜ ×ˢ (Set.univ : Set Vec3) := by ext p; simp
      rw [hpre, Measure.prod_prod, Measure.dirac_apply' _ measurableSet_Ioi.compl,
        Set.indicator_of_notMem (by simp [hgt]), zero_mul]
    have hunion : A = (A ∩ { p : ℝ × Vec3 | R_cut < p.1 }) ∪ (A ∩ { p : ℝ × Vec3 | R_cut < p.1 }ᶜ) :=
      (Set.inter_union_compl A _).symm
    have hdisj : Disjoint (A ∩ { p : ℝ × Vec3 | R_cut < p.1 }) (A ∩ { p : ℝ × Vec3 | R_cut < p.1 }ᶜ) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
    have h20 : ((Measure.dirac (lam j)).prod (vel j)) (A ∩ { p : ℝ × Vec3 | R_cut < p.1 }ᶜ) = 0 :=
      measure_mono_null Set.inter_subset_right hcompl0
    conv_rhs => rw [hunion]
    rw [measure_union hdisj (hA.inter hmeas_S.compl), h20, add_zero]
  rw [hrestrict_eq K₁ lam₁ vel₁ h1, hrestrict_eq K₂ lam₂ vel₂ h2]
  change ∑ j ∈ S₁, (Measure.dirac (lam₁ j)).prod (vel₁ j) =
    ∑ j ∈ S₂, (Measure.dirac (lam₂ j)).prod (vel₂ j)
  ext A hA
  rw [Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine Finset.sum_bij (fun j₁ hj₁ => idx₂ (e₁.symm ⟨j₁, hj₁⟩))
    (fun j₁ hj₁ => (hidx₂_spec (e₁.symm ⟨j₁, hj₁⟩)).1)
    (fun j₁ hj₁ j₁' hj₁' heq => by
      have hl1 := hlam_ab_eq (e₁.symm ⟨j₁, hj₁⟩)
      have hl2 := hlam_ab_eq (e₁.symm ⟨j₁', hj₁'⟩)
      have h1e : idx₁ (e₁.symm ⟨j₁, hj₁⟩) = j₁ := by simp [idx₁]
      have h2e : idx₁ (e₁.symm ⟨j₁', hj₁'⟩) = j₁' := by simp [idx₁]
      rw [h1e] at hl1; rw [h2e] at hl2
      exact h1.strictMono.injective (hl1.symm.trans ((congrArg lam₂ heq).trans hl2)))
    (fun j₂ hj₂ => by
      obtain ⟨j₁, ⟨hj₁, hlam12⟩, _⟩ := hbij_rev j₂ hj₂
      refine ⟨j₁, hj₁, ?_⟩
      have hl := hlam_ab_eq (e₁.symm ⟨j₁, hj₁⟩)
      have h1e : idx₁ (e₁.symm ⟨j₁, hj₁⟩) = j₁ := by simp [idx₁]
      rw [h1e] at hl
      exact h2.strictMono.injective (hl.trans hlam12))
    (fun j₁ hj₁ => by
      have hl := hlam_ab_eq (e₁.symm ⟨j₁, hj₁⟩)
      have hv := hvel_ab_eq (e₁.symm ⟨j₁, hj₁⟩)
      have h1e : idx₁ (e₁.symm ⟨j₁, hj₁⟩) = j₁ := by simp [idx₁]
      rw [h1e] at hl hv
      rw [hl, hv])

/-- Theorem 4, Conjunct 5: Hidden-origin barrier. -/
lemma thm4_part5 (cfg : TwoCycleConfig) (lam T U : ℝ)
    (hlam : 0 < lam) (hT : 0 < T) (_hTU : T < U) :
    (lam * (cfg.a + cfg.b) ^ 2 < T →
      ∃ r : ℝ, 0 < r ∧ ∀ v ∈ Metric.ball (0 : Vec3) r, ∀ α δ : ℝ, ∀ E ∈ Set.Icc T U,
        recoilKernel E (lam * ‖v - twoCycleVel cfg α δ‖ ^ 2) = 0) ∧
    (T = lam * (cfg.a + cfg.b) ^ 2 →
      ∀ α δ : ℝ, ∀ E ∈ Set.Ioc T U,
        recoilKernel E (lam * ‖(0 : Vec3) - twoCycleVel cfg α δ‖ ^ 2) = 0) := by
  constructor
  · intro hlt
    have hab_pos : 0 < cfg.a + cfg.b := add_pos cfg.ha cfg.hb
    have hdiv : (cfg.a + cfg.b) ^ 2 < T / lam := (lt_div_iff₀' hlam).mpr (by linarith)
    have hsqrt_gt : cfg.a + cfg.b < Real.sqrt (T / lam) := by
      rw [← Real.sqrt_sq (le_of_lt hab_pos)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hdiv
    refine ⟨Real.sqrt (T / lam) - (cfg.a + cfg.b), sub_pos.mpr hsqrt_gt, fun v hv α δ E hE => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hnorm : ‖v - twoCycleVel cfg α δ‖ < Real.sqrt (T / lam) := by
      calc ‖v - twoCycleVel cfg α δ‖
          ≤ ‖v‖ + ‖twoCycleVel cfg α δ‖ := norm_sub_le _ _
        _ ≤ ‖v‖ + (cfg.a + cfg.b) := by linarith [twoCycleVel_norm_le cfg α δ]
        _ < (Real.sqrt (T / lam) - (cfg.a + cfg.b)) + (cfg.a + cfg.b) := by linarith
        _ = Real.sqrt (T / lam) := sub_add_cancel _ _
    have hsq : ‖v - twoCycleVel cfg α δ‖ ^ 2 < T / lam := by
      calc ‖v - twoCycleVel cfg α δ‖ ^ 2
          < (Real.sqrt (T / lam)) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (v - twoCycleVel cfg α δ)]) hnorm
        _ = T / lam := Real.sq_sqrt (by positivity)
    have hq_lt : lam * ‖v - twoCycleVel cfg α δ‖ ^ 2 < T := by
      have := mul_lt_mul_of_pos_left hsq hlam
      rwa [mul_div_cancel₀ _ (ne_of_gt hlam)] at this
    unfold recoilKernel
    have hnot : ¬ (0 < lam * ‖v - twoCycleVel cfg α δ‖ ^ 2 ∧ 0 < E ∧ E ≤ lam * ‖v - twoCycleVel cfg α δ‖ ^ 2) :=
      fun h => not_lt_of_ge (le_trans hE.1 h.2.2) hq_lt
    simp [hnot]
  · intro hEq α δ E hE
    have hnorm : ‖(0 : Vec3) - twoCycleVel cfg α δ‖ ≤ cfg.a + cfg.b := by
      rw [zero_sub, norm_neg]; exact twoCycleVel_norm_le cfg α δ
    have hq_le : lam * ‖(0 : Vec3) - twoCycleVel cfg α δ‖ ^ 2 ≤ T := by
      rw [hEq]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [norm_nonneg ((0 : Vec3) - twoCycleVel cfg α δ), cfg.ha, cfg.hb]) hnorm)
        (le_of_lt hlam)
    unfold recoilKernel
    have hnot : ¬ (0 < lam * ‖(0 : Vec3) - twoCycleVel cfg α δ‖ ^ 2 ∧ 0 < E ∧ E ≤ lam * ‖(0 : Vec3) - twoCycleVel cfg α δ‖ ^ 2) :=
      fun h => not_lt_of_ge (le_trans h.2.2 hq_le) hE.1
    simp only [hnot, ↓reduceIte]

/-- Main Theorem 4 declaration (`thm4_positive_threshold_recovery`, Section 3.5 of `v1.12`). -/
theorem thm4_positive_threshold_recovery :
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U : ℝ)
        (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → 0 < T → T < U →
      lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock →
      IsCompactJointMeasure lamMin lamMax V ρ₁ →
      IsCompactJointMeasure lamMin lamMax V ρ₂ →
      (∀ᵐ p ∂ρ₁, ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) →
      (∀ᵐ p ∂ρ₂, ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) →
      AdditivePeriodicBg Mclock T U B₁ →
      AdditivePeriodicBg Mclock T U B₂ →
      (∀ᵐ p ∂(baseObsMeasure T U),
        recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      ρ₁.map Prod.fst = ρ₂.map Prod.fst) ∧
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U : ℝ)
        (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
        (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3)
        (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → 0 < T → T < U →
      lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock →
      IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁ →
      IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂ →
      (∀ᵐ p ∂(finiteMixture lam₁ vel₁), ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) →
      (∀ᵐ p ∂(finiteMixture lam₂ vel₂), ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) →
      AdditivePeriodicBg Mclock T U B₁ →
      AdditivePeriodicBg Mclock T U B₂ →
      (∀ᵐ p ∂(baseObsMeasure T U),
        recoilSpectrumPhase B₁ (finiteMixture lam₁ vel₁) (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ (finiteMixture lam₂ vel₂) (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂ ∧
      (∀ᵐ p ∂(baseObsMeasure T U), B₁ p.1 p.2.1 p.2.2 = B₂ p.1 p.2.1 p.2.2)) ∧
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U C : ℝ)
        (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → 0 < T → T < U →
      lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock →
      (C = cfg.Cminus ∨
        (C = cfg.Cplus ∧ (∃ α₁ α₂, deriv Mclock α₁ ≠ deriv Mclock α₂)) ∨
        (C = cfg.Cplus ∧ (∀ E α δ, B₁ E α δ = B₁ E 0 0 ∧ B₂ E α δ = B₂ E 0 0))) →
      IsCompactJointMeasure lamMin lamMax V ρ₁ →
      IsCompactJointMeasure lamMin lamMax V ρ₂ →
      AdditivePeriodicBg Mclock T U B₁ →
      AdditivePeriodicBg Mclock T U B₂ →
      (∀ᵐ p ∂(baseObsMeasure T U),
        recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      (ρ₁.map Prod.fst).restrict (Set.Ioi (T / (4 * C))) =
        (ρ₂.map Prod.fst).restrict (Set.Ioi (T / (4 * C)))) ∧
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U C : ℝ)
        (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
        (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3)
        (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → 0 < T → T < U →
      lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock →
      (C = cfg.Cminus ∨
        (C = cfg.Cplus ∧ (∃ α₁ α₂, deriv Mclock α₁ ≠ deriv Mclock α₂)) ∨
        (C = cfg.Cplus ∧ (∀ E α δ, B₁ E α δ = B₁ E 0 0 ∧ B₂ E α δ = B₂ E 0 0))) →
      IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁ →
      IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂ →
      AdditivePeriodicBg Mclock T U B₁ →
      AdditivePeriodicBg Mclock T U B₂ →
      (∀ᵐ p ∂(baseObsMeasure T U),
        recoilSpectrumPhase B₁ (finiteMixture lam₁ vel₁) (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ (finiteMixture lam₂ vel₂) (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      (finiteMixture lam₁ vel₁).restrict { p : ℝ × Vec3 | T / (4 * C) < p.1 } =
        (finiteMixture lam₂ vel₂).restrict { p : ℝ × Vec3 | T / (4 * C) < p.1 }) ∧
    (∀ (cfg : TwoCycleConfig) (lam T U : ℝ),
      0 < lam → 0 < T → T < U →
      (lam * (cfg.a + cfg.b) ^ 2 < T →
        ∃ r : ℝ, 0 < r ∧ ∀ v ∈ Metric.ball (0 : Vec3) r, ∀ α δ : ℝ, ∀ E ∈ Set.Icc T U,
          recoilKernel E (lam * ‖v - twoCycleVel cfg α δ‖ ^ 2) = 0) ∧
      (T = lam * (cfg.a + cfg.b) ^ 2 →
        ∀ α δ : ℝ, ∀ E ∈ Set.Ioc T U,
          recoilKernel E (lam * ‖(0 : Vec3) - twoCycleVel cfg α δ‖ ^ 2) = 0)) :=
  ⟨thm4_part1, thm4_part2, thm4_part3, thm4_part4, thm4_part5⟩

end DarkMatterRotation
