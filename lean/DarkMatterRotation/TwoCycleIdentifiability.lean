/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DarkMatterRotation.ModelAndMoments

/-!
# Theorem 1: two velocity cycles

Proves `thm1_two_cycle_identifiability`. The top mixed Fourier coefficients of the moments determine
the `λ`-marginal, and the next ones the velocity measures of a finite mixture. The last part has the
two halos for `b = 0`.
-/

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators Classical
open MeasureTheory

/-! ## 1. Compact-Interval Moment Uniqueness & Measure Equality Helpers -/

/-- Push `Complex.ofReal` inside a Bochner integral. -/
lemma ofReal_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ) :
    ((∫ x, f x ∂μ : ℝ) : ℂ) = ∫ x, (f x : ℂ) ∂μ :=
  (integral_ofReal (𝕜 := ℂ)).symm

lemma measure_eq_of_integral_eq_continuous {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [μ.Regular] [ν.Regular] {K : Set X} (_hK : IsCompact K)
    (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0)
    (hEq : ∀ f : C(K, ℝ), ∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂μ =
      ∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ν) :
    μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
  let f : C(K, ℝ) := ⟨fun x => g x.1, g.continuous.comp continuous_subtype_val⟩
  have hμg : ∫ x, g x ∂μ = ∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hμK] with x hx
    simp [f, hx]
  have hνg : ∫ x, g x ∂ν = ∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hνK] with x hx
    simp [f, hx]
  rw [hμg, hνg]
  exact hEq f

/-- Positive moments `k ≥ 1` uniquely determine a finite Borel measure on `[lamMin, lamMax] ⊂ (0, ∞)`. -/
lemma measure_eq_of_moments_eq_Icc {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin)
    (hlam : lamMin < lamMax) {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Set.Icc lamMin lamMax)ᶜ = 0) (hν : ν (Set.Icc lamMin lamMax)ᶜ = 0)
    (hmom : ∀ k : ℕ, 1 ≤ k → ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) :
    μ = ν := by
  have hpoly : ∀ p : Polynomial ℝ,
      ∫ x, x * p.eval x ∂μ = ∫ x, x * p.eval x ∂ν := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hInt : ∀ (m : Measure ℝ) [IsFiniteMeasure m], m (Set.Icc lamMin lamMax)ᶜ = 0 →
          ∀ r : Polynomial ℝ, Integrable (fun x => x * r.eval x) m := by
        intro m _ hm r
        have hcont : Continuous (fun x : ℝ => x * r.eval x) := continuous_id.mul r.continuous
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
        refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable ?_
        filter_upwards [ae_iff.mpr hm] with x hx
        exact hM x hx
      have hEq1 : (fun x => x * (p + q).eval x) = fun x => x * p.eval x + x * q.eval x := by
        funext x; simp [Polynomial.eval_add, mul_add]
      rw [hEq1, integral_add (hInt μ hμ p) (hInt μ hμ q),
        integral_add (hInt ν hν p) (hInt ν hν q), hp, hq]
    | monomial n a =>
      have hEq1 : (fun x : ℝ => x * (Polynomial.monomial n a).eval x) =
          fun x => a * x ^ (n + 1) := by
        funext x; simp [Polynomial.eval_monomial]; ring
      rw [hEq1, integral_const_mul, integral_const_mul, hmom (n + 1) (Nat.succ_pos n)]
  refine measure_eq_of_integral_eq_continuous isCompact_Icc hμ hν fun f => ?_
  have hμK : ∀ᵐ x ∂μ, x ∈ Set.Icc lamMin lamMax := ae_iff.mpr hμ
  have hνK : ∀ᵐ x ∂ν, x ∈ Set.Icc lamMin lamMax := ae_iff.mpr hν
  let g : C(Set.Icc lamMin lamMax, ℝ) :=
    ⟨fun x => f x / x.1, f.continuous.div continuous_subtype_val (fun x => ne_of_gt (lt_of_lt_of_le hlamMin x.2.1))⟩
  have happrox : ∀ ε > 0, |∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂μ -
      ∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂ν| ≤ ε := by
    intro ε hε
    set C := lamMax * ((μ Set.univ).toReal + (ν Set.univ).toReal + 1)
    have hC_pos : 0 < C := by
      have : 0 < lamMax := lt_trans hlamMin hlam
      positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap lamMin lamMax g (ε / C) (div_pos hε hC_pos)
    have hbound : ∀ x (hx : x ∈ Set.Icc lamMin lamMax),
        |f ⟨x, hx⟩ - x * p.eval x| ≤ lamMax * (ε / C) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hlamMin hx.1
      have hdist : |p.eval x - g ⟨x, hx⟩| < ε / C := by
        have h1 := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc lamMin lamMax) - g) ⟨x, hx⟩
        simpa [Real.norm_eq_abs] using lt_of_le_of_lt h1 hp
      have heq : f ⟨x, hx⟩ - x * p.eval x = -(x * (p.eval x - g ⟨x, hx⟩)) := by
        simp only [g, ContinuousMap.coe_mk]
        field_simp [ne_of_gt hxpos]
        ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hxpos]
      exact mul_le_mul hx.2 (le_of_lt hdist) (abs_nonneg _) (le_of_lt (lt_trans hlamMin hlam))
    have hdiff_m : ∀ (m : Measure ℝ) [IsFiniteMeasure m], m (Set.Icc lamMin lamMax)ᶜ = 0 →
        |∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂m -
          ∫ x, x * p.eval x ∂m| ≤ lamMax * (ε / C) * (m Set.univ).toReal := by
      intro m _ hm
      have hfm : Integrable (fun x => if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) m := by
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
        refine Integrable.mono' (integrable_const (max 0 M)) ?_ ?_
        · exact (Measurable.dite f.continuous.measurable measurable_const measurableSet_Icc).aestronglyMeasurable
        · filter_upwards with x
          split_ifs with hx
          · exact le_trans (hM ⟨x, hx⟩ (Set.mem_univ _)) (le_max_right 0 M)
          · simp
      have hpm : Integrable (fun x => x * p.eval x) m := by
        have hcont : Continuous (fun x : ℝ => x * p.eval x) := continuous_id.mul p.continuous
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
        refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable ?_
        filter_upwards [ae_iff.mpr hm] with x hx
        exact hM x hx
      rw [← integral_sub hfm hpm]
      calc |∫ x, ((if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) - x * p.eval x) ∂m|
          ≤ ∫ x, |(if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) - x * p.eval x| ∂m :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _, (lamMax * (ε / C)) ∂m := by
            refine integral_mono_ae (hfm.sub hpm).abs (integrable_const _) ?_
            filter_upwards [ae_iff.mpr hm] with x hx
            simp only [hx, ↓reduceDIte]
            exact hbound x hx
        _ = (m Set.univ).toReal * (lamMax * (ε / C)) := by
            simp [integral_const, Measure.real_def]
        _ = lamMax * (ε / C) * (m Set.univ).toReal := by ring
    have h1 := hdiff_m μ hμ
    have h2 := hdiff_m ν hν
    have htri : |∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂μ -
        ∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂ν| ≤
        |∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂μ - ∫ x, x * p.eval x ∂μ| +
        |∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂ν - ∫ x, x * p.eval x ∂ν| := by
      have hrew : ∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂μ -
          ∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂ν =
          (∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂μ - ∫ x, x * p.eval x ∂μ) -
          (∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂ν - ∫ x, x * p.eval x ∂ν) := by
        rw [hpoly p]; ring
      rw [hrew]
      exact abs_sub _ _
    have hsum : lamMax * (ε / C) * (μ Set.univ).toReal + lamMax * (ε / C) * (ν Set.univ).toReal ≤ ε := by
      have hle : lamMax * ((μ Set.univ).toReal + (ν Set.univ).toReal) ≤ C := by
        dsimp only [C]
        nlinarith [lt_trans hlamMin hlam]
      have hrew : lamMax * (ε / C) * (μ Set.univ).toReal + lamMax * (ε / C) * (ν Set.univ).toReal =
          (lamMax * ((μ Set.univ).toReal + (ν Set.univ).toReal)) * (ε / C) := by ring
      rw [hrew]
      calc (lamMax * ((μ Set.univ).toReal + (ν Set.univ).toReal)) * (ε / C)
          ≤ C * (ε / C) := mul_le_mul_of_nonneg_right hle (div_nonneg (le_of_lt hε) (le_of_lt hC_pos))
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
    linarith
  by_contra hne
  have hpos : 0 < |∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂μ -
      ∫ x, (if h : x ∈ Set.Icc lamMin lamMax then f ⟨x, h⟩ else 0) ∂ν| :=
    abs_pos.mpr (by intro h; apply hne; convert sub_eq_zero.mp h)
  linarith [happrox _ (half_pos hpos)]

/-! ## 2. Exponential-Polynomial Peeling Lemma (Reused in Theorems 1, 2, and 4) -/

/-- Falling-factorial polynomial `X (X - 1) ⋯ (X - (n - 1))`. -/
noncomputable def fallingPoly (R : Type*) [CommRing R] : ℕ → Polynomial R
  | 0 => 1
  | n + 1 => fallingPoly R n * (Polynomial.X - Polynomial.C (n : R))

lemma fallingPoly_eval_nat (n k : ℕ) :
    (fallingPoly ℂ n).eval (k : ℂ) = ((Nat.descFactorial k n : ℕ) : ℂ) := by
  induction n with
  | zero => simp [fallingPoly]
  | succ n ih =>
    simp only [fallingPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Nat.descFactorial_succ]
    by_cases h : k < n
    · have h0 : Nat.descFactorial k n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h
      simp [h0]
    · push Not at h
      push_cast [Nat.cast_sub h]
      ring

lemma choose_eq_fallingPoly_div (n k : ℕ) :
    ((Nat.choose k n : ℕ) : ℂ) =
      ((Nat.factorial n : ℂ)⁻¹) * (fallingPoly ℂ n).eval (k : ℂ) := by
  rw [fallingPoly_eval_nat]
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose k n
  have hdescC : ((Nat.descFactorial k n : ℕ) : ℂ) = (Nat.factorial n : ℂ) * (Nat.choose k n : ℂ) := by
    exact_mod_cast hdesc
  rw [hdescC]
  field_simp [hfac]

lemma tendsto_pow_mul_poly_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ d * r ^ k) Filter.atTop (nhds 0) := by
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one d hr0 hr1
  have hle : ∀ k : ℕ, 0 ≤ ((k : ℝ) + 1) ^ d * r ^ k ∧
      ((k : ℝ) + 1) ^ d * r ^ k ≤ (2 ^ d : ℝ) * ((k : ℝ) ^ d * r ^ k) + r ^ k := by
    intro k
    refine ⟨by positivity, ?_⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have h2k : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
      have hpow : ((k : ℝ) + 1) ^ d ≤ (2 * (k : ℝ)) ^ d :=
        pow_le_pow_left₀ (by linarith) h2k d
      rw [mul_pow] at hpow
      have hmul := mul_le_mul_of_nonneg_right hpow (pow_nonneg hr0 k)
      linarith [pow_nonneg hr0 k]
  refine squeeze_zero (fun k => (hle k).1) (fun k => (hle k).2) ?_
  have h2 : Filter.Tendsto (fun k : ℕ => (2 ^ d : ℝ) * ((k : ℝ) ^ d * r ^ k) + r ^ k)
      Filter.atTop (nhds ((2 ^ d : ℝ) * 0 + 0)) :=
    (h1.const_mul (2 ^ d : ℝ)).add (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  simpa using h2

lemma tendsto_poly_eval_div_leading {P : Polynomial ℂ} (_hP : P ≠ 0) :
    Filter.Tendsto (fun k : ℕ => P.eval (k : ℂ) / ((k : ℂ) ^ P.natDegree))
      Filter.atTop (nhds P.leadingCoeff) := by
  set d := P.natDegree
  have hsplit : ∀ k : ℕ, 1 ≤ k →
      P.eval (k : ℂ) / ((k : ℂ) ^ d) =
        P.leadingCoeff + ∑ i ∈ Finset.range d, P.coeff i * ((k : ℂ) ^ i / (k : ℂ) ^ d) := by
    intro k hk
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_div,
      Finset.sum_div, add_comm]
    congr 1
    · rw [Polynomial.leadingCoeff, mul_div_cancel_right₀ _ (pow_ne_zero d hk0)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_div_assoc]
  have hsum : Filter.Tendsto
      (fun k : ℕ => ∑ i ∈ Finset.range d, P.coeff i * ((k : ℂ) ^ i / (k : ℂ) ^ d))
      Filter.atTop (nhds 0) := by
    have hzero : (0 : ℂ) = ∑ _i ∈ Finset.range d, (0 : ℂ) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun i hi => ?_
    have hid : i < d := Finset.mem_range.mp hi
    have hterm : Filter.Tendsto (fun k : ℕ => ((k : ℂ) ^ i / (k : ℂ) ^ d)) Filter.atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hnorm : ∀ᶠ k : ℕ in Filter.atTop,
          ‖(k : ℂ) ^ i / (k : ℂ) ^ d‖ ≤ ((k : ℝ) : ℝ)⁻¹ := by
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
        have hdiv : (k : ℝ) ^ i / (k : ℝ) ^ d = ((k : ℝ) ^ (d - i))⁻¹ := by
          have hd : d = i + (d - i) := (Nat.add_sub_of_le (le_of_lt hid)).symm
          conv_lhs => rw [hd, pow_add]
          field_simp [ne_of_gt hk0]
        rw [hdiv]
        have h1 : (1 : ℕ) ≤ d - i := Nat.sub_pos_of_lt hid
        have hpow : (k : ℝ) ≤ (k : ℝ) ^ (d - i) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (k : ℝ) ^ (d - i) := pow_le_pow_right₀ hk1 h1
        exact (inv_le_inv₀ (pow_pos hk0 _) hk0).mpr hpow
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hnorm
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using hterm.const_mul (P.coeff i)
  have hmain := (tendsto_const_nhds (x := P.leadingCoeff)).add hsum
  rw [add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact (hsplit k hk).symm

/-- Exponential-polynomial peeling with exponential tail bound `O((k+1)^M R^k)`.
If all bases satisfy `lam j > R ≥ 0` and are distinct, every polynomial coefficient vanishes. -/
lemma exp_poly_peeling {K : ℕ} {lam : Fin K → ℝ} {R C₀ : ℝ} {M k₀ : ℕ}
    (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hinj : Function.Injective lam) (hgt : ∀ j, R < lam j)
    {P : Fin K → Polynomial ℂ}
    (hbound : ∀ k ≥ k₀,
      ‖∑ j : Fin K, (lam j : ℂ) ^ k * (P j).eval (k : ℂ)‖ ≤ C₀ * ((k : ℝ) + 1) ^ M * R ^ k) :
    ∀ j : Fin K, P j = 0 := by
  by_contra hnot
  push Not at hnot
  let S : Finset (Fin K) := Finset.univ.filter fun j => P j ≠ 0
  have hS : S.Nonempty := by
    rcases hnot with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨jmax, hjmaxS, hjmax⟩ := S.exists_max_image lam hS
  have hPj : P jmax ≠ 0 := (Finset.mem_filter.mp hjmaxS).2
  have hlam_pos : 0 < lam jmax := lt_of_le_of_lt hR (hgt jmax)
  set d := (P jmax).natDegree
  have hS_sum : ∀ k : ℕ,
      ∑ j : Fin K, (lam j : ℂ) ^ k * (P j).eval (k : ℂ) =
      ∑ j ∈ S, (lam j : ℂ) ^ k * (P j).eval (k : ℂ) := by
    intro k
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hj]
  have hterm_zero : ∀ j ∈ S.erase jmax,
      Filter.Tendsto (fun k : ℕ =>
        ((lam j : ℂ) ^ k * (P j).eval (k : ℂ)) / ((lam jmax : ℂ) ^ k * (k : ℂ) ^ d))
        Filter.atTop (nhds 0) := by
    intro j hj
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hjne : j ≠ jmax := Finset.ne_of_mem_erase hj
    have hlt : lam j < lam jmax :=
      lt_of_le_of_ne (hjmax j hjS) (fun heq => hjne (hinj heq))
    have hlamj_pos : 0 < lam j := lt_of_le_of_lt hR (hgt j)
    set r := lam j / lam jmax
    have hr0 : 0 ≤ r := div_nonneg (le_of_lt hlamj_pos) (le_of_lt hlam_pos)
    have hr1 : r < 1 := (div_lt_one hlam_pos).mpr hlt
    obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ‖(P j).eval (k : ℂ)‖ ≤ B * ((k : ℝ) + 1) ^ (P j).natDegree := by
      refine ⟨∑ i ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff i‖,
        Finset.sum_nonneg fun _ _ => norm_nonneg _, fun k => ?_⟩
      rw [Polynomial.eval_eq_sum_range]
      calc ‖∑ i ∈ Finset.range ((P j).natDegree + 1), (P j).coeff i * (k : ℂ) ^ i‖
          ≤ ∑ i ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff i * (k : ℂ) ^ i‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff i‖ * ((k : ℝ) + 1) ^ (P j).natDegree := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [norm_mul, norm_pow, Complex.norm_natCast]
            have hi_le : i ≤ (P j).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 : (k : ℝ) ^ i ≤ ((k : ℝ) + 1) ^ (P j).natDegree := by
              calc (k : ℝ) ^ i ≤ ((k : ℝ) + 1) ^ i :=
                    pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) i
                _ ≤ ((k : ℝ) + 1) ^ (P j).natDegree :=
                    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hi_le
            exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (∑ i ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff i‖) * ((k : ℝ) + 1) ^ (P j).natDegree := by
            rw [Finset.sum_mul]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using (tendsto_pow_mul_poly_zero hr0 hr1 (P j).natDegree).const_mul B)
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkd : (1 : ℝ) ≤ (k : ℝ) ^ d := one_le_pow₀ hk1
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
      Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (le_of_lt hlamj_pos), Real.norm_of_nonneg (le_of_lt hlam_pos)]
    calc (lam j ^ k * ‖(P j).eval (k : ℂ)‖) / (lam jmax ^ k * (k : ℝ) ^ d)
        ≤ (lam j ^ k * (B * ((k : ℝ) + 1) ^ (P j).natDegree)) / (lam jmax ^ k * 1) := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hB k) (pow_nonneg (le_of_lt hlamj_pos) k))
            (by positivity) (mul_le_mul_of_nonneg_left hkd (pow_nonneg (le_of_lt hlam_pos) k))
      _ = B * (((k : ℝ) + 1) ^ (P j).natDegree * r ^ k) := by
          rw [mul_one, div_pow]; ring
  have hrhs_zero : Filter.Tendsto (fun k : ℕ =>
      ‖(∑ j ∈ S, (lam j : ℂ) ^ k * (P j).eval (k : ℂ)) / ((lam jmax : ℂ) ^ k * (k : ℂ) ^ d)‖)
      Filter.atTop (nhds 0) := by
    set r := R / lam jmax
    have hr0 : 0 ≤ r := div_nonneg hR (le_of_lt hlam_pos)
    have hr1 : r < 1 := (div_lt_one hlam_pos).mpr (hgt jmax)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using (tendsto_pow_mul_poly_zero hr0 hr1 M).const_mul C₀)
    filter_upwards [Filter.eventually_ge_atTop (max 1 k₀)] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (le_max_left 1 k₀) hk)
    have hkd : (1 : ℝ) ≤ (k : ℝ) ^ d := one_le_pow₀ hk1
    rw [← hS_sum k, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_natCast, Real.norm_of_nonneg (le_of_lt hlam_pos)]
    calc ‖∑ j : Fin K, (lam j : ℂ) ^ k * (P j).eval (k : ℂ)‖ / (lam jmax ^ k * (k : ℝ) ^ d)
        ≤ (C₀ * ((k : ℝ) + 1) ^ M * R ^ k) / (lam jmax ^ k * 1) := by
          refine div_le_div₀ (by positivity) (hbound k (le_trans (le_max_right 1 k₀) hk))
            (by positivity) (mul_le_mul_of_nonneg_left hkd (pow_nonneg (le_of_lt hlam_pos) k))
      _ = C₀ * (((k : ℝ) + 1) ^ M * r ^ k) := by
          rw [mul_one, div_pow]; ring
  have hlhs_lim : Filter.Tendsto (fun k : ℕ =>
      (∑ j ∈ S, (lam j : ℂ) ^ k * (P j).eval (k : ℂ)) / ((lam jmax : ℂ) ^ k * (k : ℂ) ^ d))
      Filter.atTop (nhds (P jmax).leadingCoeff) := by
    have hmain : Filter.Tendsto (fun k : ℕ =>
        (P jmax).eval (k : ℂ) / (k : ℂ) ^ d +
        ∑ j ∈ S.erase jmax,
          ((lam j : ℂ) ^ k * (P j).eval (k : ℂ)) / ((lam jmax : ℂ) ^ k * (k : ℂ) ^ d))
        Filter.atTop (nhds ((P jmax).leadingCoeff + ∑ _j ∈ S.erase jmax, (0 : ℂ))) :=
      (tendsto_poly_eval_div_leading hPj).add (tendsto_finsetSum _ hterm_zero)
    simp only [Finset.sum_const_zero, add_zero] at hmain
    refine hmain.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hlamC : (lam jmax : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr (ne_of_gt hlam_pos))
    rw [← Finset.add_sum_erase S _ hjmaxS, add_div, Finset.sum_div]
    congr 1
    rw [mul_div_mul_left _ _ hlamC]
  have hzero : (P jmax).leadingCoeff = 0 :=
    tendsto_nhds_unique hlhs_lim (tendsto_zero_iff_norm_tendsto_zero.mpr hrhs_zero)
  exact hPj (Polynomial.leadingCoeff_eq_zero.mp hzero)

/-! ## 3. Bivariate Laurent Expansion of `‖v - c(α, δ)‖^{2k}` -/

lemma twoCycle_norm_sq (cfg : TwoCycleConfig) (α δ : ℝ) :
    ‖twoCycleVel cfg α δ‖ ^ 2 =
      cfg.a ^ 2 + cfg.b ^ 2 +
      cfg.a * cfg.b * (1 + cfg.d) * Real.cos (α - δ) +
      cfg.a * cfg.b * (1 - cfg.d) * Real.cos (α + δ) := by
  have he1 : inner ℝ cfg.e1 cfg.e1 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he1]; norm_num
  have he2 : inner ℝ cfg.e2 cfg.e2 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he2]; norm_num
  have he3 : inner ℝ cfg.e3 cfg.e3 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he3]; norm_num
  have h21 : inner ℝ cfg.e2 cfg.e1 = 0 := by rw [real_inner_comm]; exact cfg.h12
  have h31 : inner ℝ cfg.e3 cfg.e1 = 0 := by rw [real_inner_comm]; exact cfg.h13
  have h32 : inner ℝ cfg.e3 cfg.e2 = cfg.d := by rw [real_inner_comm]; rfl
  rw [← real_inner_self_eq_norm_sq]
  unfold twoCycleVel
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, he1, he2, he3, cfg.h12, cfg.h13, h21, h31, h32, TwoCycleConfig.d]
  have hcos1 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hcos2 : Real.cos δ ^ 2 + Real.sin δ ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
  rw [Real.cos_sub, Real.cos_add]
  linear_combination cfg.a ^ 2 * hcos1 + cfg.b ^ 2 * hcos2

lemma twoCycleVel_norm_le (cfg : TwoCycleConfig) (α δ : ℝ) :
    ‖twoCycleVel cfg α δ‖ ≤ cfg.a + cfg.b := by
  unfold twoCycleVel
  have h1 : ‖Real.cos α • cfg.e1 + Real.sin α • cfg.e2‖ = 1 := by
    have hsq : ‖Real.cos α • cfg.e1 + Real.sin α • cfg.e2‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have he1 : inner ℝ cfg.e1 cfg.e1 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he1]; norm_num
      have he2 : inner ℝ cfg.e2 cfg.e2 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he2]; norm_num
      have h21 : inner ℝ cfg.e2 cfg.e1 = 0 := by rw [real_inner_comm]; exact cfg.h12
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he1, he2, cfg.h12, h21]
      linear_combination Real.cos_sq_add_sin_sq α
    nlinarith [norm_nonneg (Real.cos α • cfg.e1 + Real.sin α • cfg.e2)]
  have h2 : ‖Real.cos δ • cfg.e1 + Real.sin δ • cfg.e3‖ = 1 := by
    have hsq : ‖Real.cos δ • cfg.e1 + Real.sin δ • cfg.e3‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have he1 : inner ℝ cfg.e1 cfg.e1 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he1]; norm_num
      have he3 : inner ℝ cfg.e3 cfg.e3 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he3]; norm_num
      have h31 : inner ℝ cfg.e3 cfg.e1 = 0 := by rw [real_inner_comm]; exact cfg.h13
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he1, he3, cfg.h13, h31]
      linear_combination Real.cos_sq_add_sin_sq δ
    nlinarith [norm_nonneg (Real.cos δ • cfg.e1 + Real.sin δ • cfg.e3)]
  calc ‖cfg.a • (Real.cos α • cfg.e1 + Real.sin α • cfg.e2) +
        cfg.b • (Real.cos δ • cfg.e1 + Real.sin δ • cfg.e3)‖
      ≤ ‖cfg.a • (Real.cos α • cfg.e1 + Real.sin α • cfg.e2)‖ +
        ‖cfg.b • (Real.cos δ • cfg.e1 + Real.sin δ • cfg.e3)‖ := norm_add_le _ _
    _ = cfg.a + cfg.b := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt cfg.ha),
          Real.norm_of_nonneg (le_of_lt cfg.hb), h1, h2, mul_one, mul_one]

/-- Channel sign `s ∈ {-1, 1}`: `s = -1` selects `C_+ = ab(1+d)/2` (difference channel `e^{i(α-δ)}`),
`s = 1` selects `C_- = ab(1-d)/2` (sum channel `e^{i(α+δ)}`). -/
noncomputable def channelCoeff (cfg : TwoCycleConfig) (s : ℤ) : ℝ :=
  if s = -1 then cfg.Cplus else cfg.Cminus

lemma channelCoeff_pos (cfg : TwoCycleConfig) (s : ℤ) : 0 < channelCoeff cfg s := by
  have hd1 : -1 < cfg.d ∧ cfg.d < 1 := abs_lt.mp cfg.hd
  unfold channelCoeff TwoCycleConfig.Cplus TwoCycleConfig.Cminus
  split_ifs
  · have : 0 < 1 + cfg.d := by linarith
    have := cfg.ha; have := cfg.hb; positivity
  · have : 0 < 1 - cfg.d := by linarith
    have := cfg.ha; have := cfg.hb; positivity

/-- Normalized deficit Laurent coefficients `V_0(v; z, w_s)` such that
`‖v - c(α, δ)‖² = C_s z w_s (1 + ∑_{(u, r) ∈ deficitGrid} v0Coeff cfg s v (u, r) z^{-u} w_s^{-r})`
where `z = e^{i α}` and `w_s = e^{i s δ}` (`s ∈ {-1, 1}`). -/
def deficitGrid : Finset (ℕ × ℕ) :=
  ((Finset.range 3) ×ˢ (Finset.range 3)).erase (0, 0)

noncomputable def v0Coeff (cfg : TwoCycleConfig) (s : ℤ) (v : Vec3) (ur : ℕ × ℕ) : ℂ :=
  let C : ℂ := (channelCoeff cfg s : ℂ)
  let Cother : ℂ := (if s = -1 then cfg.Cminus else cfg.Cplus : ℝ)
  let v1 : ℂ := (inner ℝ v cfg.e1 : ℂ)
  let v2 : ℂ := (inner ℝ v cfg.e2 : ℂ)
  let v3 : ℂ := (inner ℝ v cfg.e3 : ℂ)
  let sC : ℂ := (s : ℂ)
  C⁻¹ * match ur with
    | (0, 2) => Cother
    | (2, 0) => Cother
    | (2, 2) => C
    | (0, 1) => -(cfg.a : ℂ) * (v1 - Complex.I * v2)
    | (2, 1) => -(cfg.a : ℂ) * (v1 + Complex.I * v2)
    | (1, 0) => -(cfg.b : ℂ) * (v1 - Complex.I * sC * v3)
    | (1, 2) => -(cfg.b : ℂ) * (v1 + Complex.I * sC * v3)
    | (1, 1) => ((‖v‖ ^ 2 + cfg.a ^ 2 + cfg.b ^ 2 : ℝ) : ℂ)
    | _ => 0

lemma v0Coeff_continuous (cfg : TwoCycleConfig) (s : ℤ) (ur : ℕ × ℕ) :
    Continuous (fun v : Vec3 => v0Coeff cfg s v ur) := by
  unfold v0Coeff
  have hc1 : Continuous (fun v : Vec3 => (inner ℝ v cfg.e1 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)
  have hc2 : Continuous (fun v : Vec3 => (inner ℝ v cfg.e2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)
  have hc3 : Continuous (fun v : Vec3 => (inner ℝ v cfg.e3 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)
  have hcn : Continuous (fun v : Vec3 => ((‖v‖ ^ 2 + cfg.a ^ 2 + cfg.b ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (((continuous_norm.pow 2).add continuous_const).add continuous_const)
  refine continuous_const.mul ?_
  rcases ur with ⟨u, r⟩
  match u, r with
  | 0, 2 => exact continuous_const
  | 2, 0 => exact continuous_const
  | 2, 2 => exact continuous_const
  | 0, 1 => exact continuous_const.mul (hc1.sub (continuous_const.mul hc2))
  | 2, 1 => exact continuous_const.mul (hc1.add (continuous_const.mul hc2))
  | 1, 0 => exact continuous_const.mul (hc1.sub (continuous_const.mul hc3))
  | 1, 2 => exact continuous_const.mul (hc1.add (continuous_const.mul hc3))
  | 1, 1 => exact hcn
  | 0, 0 | 0, _ + 3 | 1, _ + 3 | 2, _ + 3 | _ + 3, _ => exact continuous_const

/-- Key Laurent factorization `P(v, c(α, δ)) = C_s z w_s (1 + V_0(v; z, w_s))` for `s ∈ {-1, 1}`. -/
lemma norm_sub_twoCycleVel_sq_eq_laurent (cfg : TwoCycleConfig) (s : ℤ) (hs : s = -1 ∨ s = 1)
    (v : Vec3) (α δ : ℝ) :
    ((‖v - twoCycleVel cfg α δ‖ ^ 2 : ℝ) : ℂ) =
      (channelCoeff cfg s : ℂ) * Complex.exp (Complex.I * ((α : ℂ) + (s : ℂ) * (δ : ℂ))) *
        (1 + ∑ ur ∈ deficitGrid, v0Coeff cfg s v ur *
          Complex.exp (-Complex.I * ((ur.1 : ℂ) * (α : ℂ) + (ur.2 : ℂ) * (s : ℂ) * (δ : ℂ)))) := by
  have hCne : (channelCoeff cfg s : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (channelCoeff_pos cfg s))
  have hnorm : ‖v - twoCycleVel cfg α δ‖ ^ 2 =
      ‖v‖ ^ 2 + ‖twoCycleVel cfg α δ‖ ^ 2 - 2 * inner ℝ v (twoCycleVel cfg α δ) := by
    rw [norm_sub_sq_real]; ring
  have hinner : inner ℝ v (twoCycleVel cfg α δ) =
      cfg.a * (Real.cos α * inner ℝ v cfg.e1 + Real.sin α * inner ℝ v cfg.e2) +
      cfg.b * (Real.cos δ * inner ℝ v cfg.e1 + Real.sin δ * inner ℝ v cfg.e3) := by
    unfold twoCycleVel
    simp only [inner_add_right, inner_smul_right]
  rw [hnorm, twoCycle_norm_sq, hinner]
  have hgrid : deficitGrid = {(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} := by
    decide
  rw [hgrid]
  have hsum8 : ∀ f : ℕ × ℕ → ℂ,
      ∑ ur ∈ ({(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} : Finset (ℕ × ℕ)), f ur =
      f (0, 1) + f (0, 2) + f (1, 0) + f (1, 1) + f (1, 2) + f (2, 0) + f (2, 1) + f (2, 2) := by
    intro f; simp [Finset.sum_insert, Finset.sum_singleton]; ring
  set ea := Complex.exp (Complex.I * (α : ℂ))
  set ed := Complex.exp (Complex.I * (δ : ℂ))
  have hea0 : ea ≠ 0 := Complex.exp_ne_zero _
  have hed0 : ed ≠ 0 := Complex.exp_ne_zero _
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hexp_cos : ∀ θ : ℝ, (Real.cos θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) / 2 := by
    intro θ
    rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg]
    have h1 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
    have h2 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := by ring
    rw [h1, h2]
  have hexp_sin : ∀ θ : ℝ, (Real.sin θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) - (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) / (2 * Complex.I) := by
    intro θ
    rw [Complex.ofReal_sin, Complex.sin, ← Complex.exp_neg]
    have h1 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
    have h2 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := by ring
    rw [h1, h2]
    field_simp [hI0]
    linear_combination (Complex.exp (-(Complex.I * (θ : ℂ))) - Complex.exp (Complex.I * (θ : ℂ))) * Complex.I_sq
  have hcos_a : (Real.cos α : ℂ) = (ea + ea⁻¹) / 2 := hexp_cos α
  have hsin_a : (Real.sin α : ℂ) = (ea - ea⁻¹) / (2 * Complex.I) := hexp_sin α
  have hcos_d : (Real.cos δ : ℂ) = (ed + ed⁻¹) / 2 := hexp_cos δ
  have hsin_d : (Real.sin δ : ℂ) = (ed - ed⁻¹) / (2 * Complex.I) := hexp_sin δ
  have hcos_sub : (Real.cos (α - δ) : ℂ) = (ea * ed⁻¹ + ea⁻¹ * ed) / 2 := by
    rw [hexp_cos (α - δ)]
    have h1 : Complex.exp (Complex.I * ((α - δ : ℝ) : ℂ)) = ea * ed⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, mul_inv, inv_inv]
  have hcos_add : (Real.cos (α + δ) : ℂ) = (ea * ed + ea⁻¹ * ed⁻¹) / 2 := by
    rw [hexp_cos (α + δ)]
    have h1 : Complex.exp (Complex.I * ((α + δ : ℝ) : ℂ)) = ea * ed := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, mul_inv]
  have hCplus : (cfg.Cplus : ℂ) = (cfg.a : ℂ) * (cfg.b : ℂ) * (1 + (cfg.d : ℂ)) / 2 := by
    unfold TwoCycleConfig.Cplus; push_cast; rfl
  have hCminus : (cfg.Cminus : ℂ) = (cfg.a : ℂ) * (cfg.b : ℂ) * (1 - (cfg.d : ℂ)) / 2 := by
    unfold TwoCycleConfig.Cminus; push_cast; rfl
  rcases hs with rfl | rfl
  · have hCeq : channelCoeff cfg (-1) = cfg.Cplus := rfl
    have he1 : Complex.exp (Complex.I * ((α : ℂ) + ((-1 : ℤ) : ℂ) * (δ : ℂ))) = ea * ed⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    have hexp1 : ∀ ur : ℕ × ℕ,
        Complex.exp (-Complex.I * ((ur.1 : ℂ) * (α : ℂ) + (ur.2 : ℂ) * ((-1 : ℤ) : ℂ) * (δ : ℂ))) =
        ea⁻¹ ^ ur.1 * ed ^ ur.2 := by
      intro ur
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hexp1]
    rw [he1, hsum8]
    simp only [v0Coeff, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      pow_zero, pow_one, mul_one]
    rw [hCeq] at hCne ⊢
    field_simp [hCne]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    rw [hcos_a, hsin_a, hcos_d, hsin_d, hcos_sub, hcos_add, hCplus, hCminus]
    field_simp [hI0, hea0, hed0]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · have hCeq : channelCoeff cfg 1 = cfg.Cminus := by unfold channelCoeff; simp
    have he1 : Complex.exp (Complex.I * ((α : ℂ) + ((1 : ℤ) : ℂ) * (δ : ℂ))) = ea * ed := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp1 : ∀ ur : ℕ × ℕ,
        Complex.exp (-Complex.I * ((ur.1 : ℂ) * (α : ℂ) + (ur.2 : ℂ) * ((1 : ℤ) : ℂ) * (δ : ℂ))) =
        ea⁻¹ ^ ur.1 * ed⁻¹ ^ ur.2 := by
      intro ur
      rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hexp1]
    rw [he1, hsum8]
    simp only [v0Coeff, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, Int.cast_one, one_mul,
      mul_one, pow_zero, pow_one]
    rw [hCeq] at hCne ⊢
    field_simp [hCne]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    rw [hcos_a, hsin_a, hcos_d, hsin_d, hcos_sub, hcos_add, hCplus, hCminus]
    field_simp [hI0, hea0, hed0]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Coefficient of `z^{-p} w_s^{-q'}` in `V_0(v; z, w_s)^ℓ`. -/
noncomputable def v0PowCoeff (cfg : TwoCycleConfig) (s : ℤ) (v : Vec3) : ℕ → ℕ × ℕ → ℂ
  | 0, pq => if pq = (0, 0) then 1 else 0
  | ℓ + 1, pq =>
    ∑ ur ∈ deficitGrid,
      if ur.1 ≤ pq.1 ∧ ur.2 ≤ pq.2 then
        v0Coeff cfg s v ur * v0PowCoeff cfg s v ℓ (pq.1 - ur.1, pq.2 - ur.2)
      else 0

lemma v0PowCoeff_continuous (cfg : TwoCycleConfig) (s : ℤ) (ℓ : ℕ) (pq : ℕ × ℕ) :
    Continuous (fun v : Vec3 => v0PowCoeff cfg s v ℓ pq) := by
  induction ℓ generalizing pq with
  | zero =>
    unfold v0PowCoeff
    split_ifs <;> exact continuous_const
  | succ ℓ ih =>
    unfold v0PowCoeff
    refine continuous_finsetSum _ fun ur _ => ?_
    split_ifs
    · exact (v0Coeff_continuous cfg s ur).mul (ih _)
    · exact continuous_const

lemma v0PowCoeff_eq_zero_of_lt (cfg : TwoCycleConfig) (s : ℤ) (v : Vec3) :
    ∀ (ℓ : ℕ) (pq : ℕ × ℕ), pq.1 + pq.2 < ℓ → v0PowCoeff cfg s v ℓ pq = 0
  | 0, _, h => by omega
  | ℓ + 1, pq, h => by
    unfold v0PowCoeff
    refine Finset.sum_eq_zero fun ur hur => ?_
    split_ifs with hle
    · have hur_pos : 1 ≤ ur.1 + ur.2 := by
        have hne : ur ≠ (0, 0) := Finset.ne_of_mem_erase hur
        rcases ur with ⟨u, r⟩
        by_contra h0
        have hu : u = 0 := by omega
        have hr : r = 0 := by omega
        exact hne (Prod.ext hu hr)
      have hlt' : (pq.1 - ur.1) + (pq.2 - ur.2) < ℓ := by omega
      rw [v0PowCoeff_eq_zero_of_lt cfg s v ℓ _ hlt', mul_zero]
    · rfl

lemma v0PowCoeff_eq_zero_of_gt (cfg : TwoCycleConfig) (s : ℤ) (v : Vec3) :
    ∀ (ℓ : ℕ) (pq : ℕ × ℕ), 2 * ℓ < pq.1 ∨ 2 * ℓ < pq.2 → v0PowCoeff cfg s v ℓ pq = 0
  | 0, pq, h => by
    unfold v0PowCoeff
    have : pq ≠ (0, 0) := by rcases pq with ⟨p, q⟩; intro heq; simp at heq; omega
    simp [this]
  | ℓ + 1, pq, h => by
    unfold v0PowCoeff
    refine Finset.sum_eq_zero fun ur hur => ?_
    split_ifs with hle
    · have hur_le : ur.1 ≤ 2 ∧ ur.2 ≤ 2 := by
        have hmem := Finset.mem_of_mem_erase hur
        simp only [Finset.mem_product, Finset.mem_range] at hmem
        omega
      have hgt' : 2 * ℓ < pq.1 - ur.1 ∨ 2 * ℓ < pq.2 - ur.2 := by omega
      rw [v0PowCoeff_eq_zero_of_gt cfg s v ℓ _ hgt', mul_zero]
    · rfl

lemma v0_pow_expand (cfg : TwoCycleConfig) (s : ℤ) (v : Vec3) (α δ : ℝ) :
    ∀ ℓ : ℕ,
      (∑ ur ∈ deficitGrid, v0Coeff cfg s v ur *
        Complex.exp (-Complex.I * ((ur.1 : ℂ) * (α : ℂ) + (ur.2 : ℂ) * (s : ℂ) * (δ : ℂ)))) ^ ℓ =
      ∑ pq ∈ Finset.range (2 * ℓ + 1) ×ˢ Finset.range (2 * ℓ + 1),
        v0PowCoeff cfg s v ℓ pq *
          Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ)))
  | 0 => by simp [v0PowCoeff]
  | ℓ + 1 => by
    rw [pow_succ', v0_pow_expand cfg s v α δ ℓ, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hterm : ∀ ur ∈ deficitGrid, ∀ pq ∈ Finset.range (2 * ℓ + 1) ×ˢ Finset.range (2 * ℓ + 1),
        v0Coeff cfg s v ur *
          Complex.exp (-Complex.I * ((ur.1 : ℂ) * (α : ℂ) + (ur.2 : ℂ) * (s : ℂ) * (δ : ℂ))) *
        (v0PowCoeff cfg s v ℓ pq *
          Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ)))) =
        (v0Coeff cfg s v ur * v0PowCoeff cfg s v ℓ pq) *
          Complex.exp (-Complex.I *
            (((ur.1 + pq.1 : ℕ) : ℂ) * (α : ℂ) + ((ur.2 + pq.2 : ℕ) : ℂ) * (s : ℂ) * (δ : ℂ))) := by
      intro ur _ pq _
      have hexp : Complex.exp (-Complex.I * ((ur.1 : ℂ) * (α : ℂ) + (ur.2 : ℂ) * (s : ℂ) * (δ : ℂ))) *
          Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ))) =
          Complex.exp (-Complex.I *
            (((ur.1 + pq.1 : ℕ) : ℂ) * (α : ℂ) + ((ur.2 + pq.2 : ℕ) : ℂ) * (s : ℂ) * (δ : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc v0Coeff cfg s v ur *
            Complex.exp (-Complex.I * ((ur.1 : ℂ) * (α : ℂ) + (ur.2 : ℂ) * (s : ℂ) * (δ : ℂ))) *
            (v0PowCoeff cfg s v ℓ pq *
              Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ))))
          = (v0Coeff cfg s v ur * v0PowCoeff cfg s v ℓ pq) *
            (Complex.exp (-Complex.I * ((ur.1 : ℂ) * (α : ℂ) + (ur.2 : ℂ) * (s : ℂ) * (δ : ℂ))) *
             Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ)))) := by ring
        _ = _ := by rw [hexp]
    trans ∑ ur ∈ deficitGrid, ∑ pq ∈ Finset.range (2 * ℓ + 1) ×ˢ Finset.range (2 * ℓ + 1),
        (v0Coeff cfg s v ur * v0PowCoeff cfg s v ℓ pq) *
          Complex.exp (-Complex.I *
            (((ur.1 + pq.1 : ℕ) : ℂ) * (α : ℂ) + ((ur.2 + pq.2 : ℕ) : ℂ) * (s : ℂ) * (δ : ℂ)))
    · refine Finset.sum_congr rfl fun ur hur => Finset.sum_congr rfl fun pq hpq => hterm ur hur pq hpq
    · symm
      simp_rw [v0PowCoeff, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ur hur => ?_
      have hur_le : ur.1 ≤ 2 ∧ ur.2 ≤ 2 := by
        have hmem := Finset.mem_of_mem_erase hur
        simp only [Finset.mem_product, Finset.mem_range] at hmem; omega
      refine Finset.sum_bij_ne_zero (fun pq _ _ => (pq.1 - ur.1, pq.2 - ur.2)) ?_ ?_ ?_ ?_
      · intro pq hpq hne
        have hle : ur.1 ≤ pq.1 ∧ ur.2 ≤ pq.2 := by
          by_contra h; simp [h] at hne
        have hle2 : pq.1 - ur.1 ≤ 2 * ℓ ∧ pq.2 - ur.2 ≤ 2 * ℓ := by
          by_contra h
          push Not at h
          have h0 : v0PowCoeff cfg s v ℓ (pq.1 - ur.1, pq.2 - ur.2) = 0 :=
            v0PowCoeff_eq_zero_of_gt cfg s v ℓ _ (by omega)
          simp [hle, h0] at hne
        simp only [Finset.mem_product, Finset.mem_range]
        omega
      · intro pq1 _ hne1 pq2 _ hne2 heq
        have hle1 : ur.1 ≤ pq1.1 ∧ ur.2 ≤ pq1.2 := by by_contra h; simp [h] at hne1
        have hle2 : ur.1 ≤ pq2.1 ∧ ur.2 ≤ pq2.2 := by by_contra h; simp [h] at hne2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (by omega)
      · intro ab hab hne
        simp only [Finset.mem_product, Finset.mem_range] at hab
        refine ⟨(ur.1 + ab.1, ur.2 + ab.2), ?_, ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range]; omega
        · simp only [Nat.le_add_right, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          exact hne
        · simp
      · intro pq _ hne
        have hle : ur.1 ≤ pq.1 ∧ ur.2 ≤ pq.2 := by by_contra h; simp [h] at hne
        simp only [hle, and_self, ↓reduceIte, Nat.add_sub_of_le hle.1, Nat.add_sub_of_le hle.2]

/-- Exact deficit coefficient of `z^{k-p} w_s^{k-q'}` in `P(v, c(α, δ))^k`. -/
noncomputable def powDeficitCoeff (cfg : TwoCycleConfig) (s : ℤ) (k : ℕ) (v : Vec3)
    (pq : ℕ × ℕ) : ℂ :=
  (channelCoeff cfg s : ℂ) ^ k *
    ∑ ℓ ∈ Finset.range (pq.1 + pq.2 + 1),
      ((Nat.choose k ℓ : ℕ) : ℂ) * v0PowCoeff cfg s v ℓ pq

lemma powDeficitCoeff_zero_zero (cfg : TwoCycleConfig) (s : ℤ) (k : ℕ) (v : Vec3) :
    powDeficitCoeff cfg s k v (0, 0) = (channelCoeff cfg s : ℂ) ^ k := by
  simp [powDeficitCoeff, v0PowCoeff]

lemma powDeficitCoeff_continuous (cfg : TwoCycleConfig) (s : ℤ) (k : ℕ) (pq : ℕ × ℕ) :
    Continuous (fun v : Vec3 => powDeficitCoeff cfg s k v pq) := by
  unfold powDeficitCoeff
  refine continuous_const.mul (continuous_finsetSum _ fun ℓ _ =>
    continuous_const.mul (v0PowCoeff_continuous cfg s ℓ pq))

/-- Exact bivariate Fourier expansion of `P(v, c(α, δ))^k` in `(z, w_s)` over deficits
`(p, q') ∈ [0, 2k]²`. -/
lemma norm_sub_twoCycleVel_pow_expand (cfg : TwoCycleConfig) (s : ℤ) (hs : s = -1 ∨ s = 1)
    (k : ℕ) (v : Vec3) (α δ : ℝ) :
    (((‖v - twoCycleVel cfg α δ‖ ^ 2) ^ k : ℝ) : ℂ) =
      ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
        powDeficitCoeff cfg s k v pq *
          Complex.exp (Complex.I *
            (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) + ((k : ℂ) - (pq.2 : ℂ)) * (s : ℂ) * (δ : ℂ))) := by
  rw [Complex.ofReal_pow, norm_sub_twoCycleVel_sq_eq_laurent cfg s hs v α δ, mul_pow, mul_pow]
  rw [add_comm (1 : ℂ), add_pow]
  simp_rw [one_pow, mul_one, v0_pow_expand cfg s v α δ]
  have hswap : ∑ ℓ ∈ Finset.range (k + 1),
      (∑ pq ∈ Finset.range (2 * ℓ + 1) ×ˢ Finset.range (2 * ℓ + 1),
        v0PowCoeff cfg s v ℓ pq *
          Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ)))) *
        (Nat.choose k ℓ : ℂ) =
      ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
        (∑ ℓ ∈ Finset.range (pq.1 + pq.2 + 1), (Nat.choose k ℓ : ℂ) * v0PowCoeff cfg s v ℓ pq) *
          Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ))) := by
    have h1 : ∀ ℓ ∈ Finset.range (k + 1),
        (∑ pq ∈ Finset.range (2 * ℓ + 1) ×ˢ Finset.range (2 * ℓ + 1),
          v0PowCoeff cfg s v ℓ pq *
            Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ)))) *
          (Nat.choose k ℓ : ℂ) =
        ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
          (Nat.choose k ℓ : ℂ) * v0PowCoeff cfg s v ℓ pq *
            Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ))) := by
      intro ℓ hℓ
      have hℓk : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      rw [Finset.sum_mul]
      refine (Finset.sum_subset ?_ ?_).trans (Finset.sum_congr rfl fun _ _ => by ring)
      · exact Finset.product_subset_product (Finset.range_mono (by omega))
          (Finset.range_mono (by omega))
      · intro pq _ hpq
        simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hpq
        have h0 := v0PowCoeff_eq_zero_of_gt cfg s v ℓ pq (by omega)
        simp [h0]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun pq _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hchoose : ∀ ℓ, k < ℓ → (Nat.choose k ℓ : ℂ) * v0PowCoeff cfg s v ℓ pq = 0 := by
      intro ℓ hlt; simp [Nat.choose_eq_zero_of_lt hlt]
    have hv0 : ∀ ℓ, pq.1 + pq.2 < ℓ → (Nat.choose k ℓ : ℂ) * v0PowCoeff cfg s v ℓ pq = 0 := by
      intro ℓ hlt; simp [v0PowCoeff_eq_zero_of_lt cfg s v ℓ pq hlt]
    set N := max k (pq.1 + pq.2)
    have hL : ∑ ℓ ∈ Finset.range (k + 1), (Nat.choose k ℓ : ℂ) * v0PowCoeff cfg s v ℓ pq =
        ∑ ℓ ∈ Finset.range (N + 1), (Nat.choose k ℓ : ℂ) * v0PowCoeff cfg s v ℓ pq := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun ℓ _ hℓ => ?_
      exact hchoose ℓ (by simp at hℓ; omega)
    have hR : ∑ ℓ ∈ Finset.range (pq.1 + pq.2 + 1), (Nat.choose k ℓ : ℂ) * v0PowCoeff cfg s v ℓ pq =
        ∑ ℓ ∈ Finset.range (N + 1), (Nat.choose k ℓ : ℂ) * v0PowCoeff cfg s v ℓ pq := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun ℓ _ hℓ => ?_
      exact hv0 ℓ (by simp at hℓ; omega)
    rw [hL, hR]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ => ?_
  unfold powDeficitCoeff
  have hexp : Complex.exp (Complex.I * ((α : ℂ) + (s : ℂ) * (δ : ℂ))) ^ k *
      Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ))) =
      Complex.exp (Complex.I *
        (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) + ((k : ℂ) - (pq.2 : ℂ)) * (s : ℂ) * (δ : ℂ))) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; ring
  calc (channelCoeff cfg s : ℂ) ^ k * Complex.exp (Complex.I * ((α : ℂ) + (s : ℂ) * (δ : ℂ))) ^ k *
      ((∑ ℓ ∈ Finset.range (pq.1 + pq.2 + 1), (Nat.choose k ℓ : ℂ) * v0PowCoeff cfg s v ℓ pq) *
        Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ))))
      = (channelCoeff cfg s : ℂ) ^ k *
        (∑ ℓ ∈ Finset.range (pq.1 + pq.2 + 1), (Nat.choose k ℓ : ℂ) * v0PowCoeff cfg s v ℓ pq) *
        (Complex.exp (Complex.I * ((α : ℂ) + (s : ℂ) * (δ : ℂ))) ^ k *
          Complex.exp (-Complex.I * ((pq.1 : ℂ) * (α : ℂ) + (pq.2 : ℂ) * (s : ℂ) * (δ : ℂ)))) := by ring
    _ = _ := by rw [hexp]

/-- Expressing `∫ (λ ‖v - c(α, δ)‖²)^k dρ` as a bivariate trigonometric polynomial on `[-k, k]²`. -/
lemma moment_trig_expand (cfg : TwoCycleConfig) (s : ℤ) (hs : s = -1 ∨ s = 1)
    {lamMin lamMax V : ℝ} (ρ : Measure (ℝ × Vec3)) (hρ : IsCompactJointMeasure lamMin lamMax V ρ)
    (k : ℕ) (α δ : ℝ) :
    ((∫ p, (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k,
        (∫ p, (p.1 : ℂ) ^ k * powDeficitCoeff cfg s k p.2
          ((k - m.1).toNat, (k - s * m.2).toNat) ∂ρ) *
        Complex.exp (Complex.I * ((m.1 : ℂ) * (α : ℂ) + (m.2 : ℂ) * (δ : ℂ))) := by
  have : IsFiniteMeasure ρ := hρ.isFinite
  rw [ofReal_integral]
  have hint_fn : ∀ pq : ℕ × ℕ, Integrable (fun p : ℝ × Vec3 =>
      (p.1 : ℂ) ^ k * powDeficitCoeff cfg s k p.2 pq) ρ := by
    intro pq
    have hcont : Continuous (fun p : ℝ × Vec3 => (p.1 : ℂ) ^ k * powDeficitCoeff cfg s k p.2 pq) :=
      ((Complex.continuous_ofReal.comp continuous_fst).pow k).mul
        ((powDeficitCoeff_continuous cfg s k pq).comp continuous_snd)
    have hK : IsCompact (Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hρ.support_subset] with p hp
    exact hM p hp
  have hpoint : ∀ p : ℝ × Vec3,
      (((p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k : ℝ) : ℂ) =
      ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
        ((p.1 : ℂ) ^ k * powDeficitCoeff cfg s k p.2 pq) *
          Complex.exp (Complex.I *
            (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) + ((k : ℂ) - (pq.2 : ℂ)) * (s : ℂ) * (δ : ℂ))) := by
    intro p
    rw [mul_pow, Complex.ofReal_mul, Complex.ofReal_pow,
      norm_sub_twoCycleVel_pow_expand cfg s hs k p.2 α δ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pq _ => by ring
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun pq _ => (hint_fn pq).mul_const _]
  simp_rw [integral_mul_const]
  refine Finset.sum_bij (fun pq _ => ((k : ℤ) - (pq.1 : ℤ), s * ((k : ℤ) - (pq.2 : ℤ)))) ?_ ?_ ?_ ?_
  · intro pq hpq
    simp only [Finset.mem_product, Finset.mem_range] at hpq
    simp only [Finset.mem_product, Finset.mem_Icc]
    rcases hs with rfl | rfl <;> omega
  · intro pq1 _ pq2 _ heq
    simp only [Prod.mk.injEq] at heq
    rcases hs with rfl | rfl <;> exact Prod.ext (by omega) (by omega)
  · intro m hm
    simp only [Finset.mem_product, Finset.mem_Icc] at hm
    refine ⟨((k - m.1).toNat, (k - s * m.2).toNat), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      rcases hs with rfl | rfl <;> omega
    · have hn1 : 0 ≤ (k : ℤ) - m.1 := by omega
      have hn2 : 0 ≤ (k : ℤ) - s * m.2 := by rcases hs with rfl | rfl <;> omega
      rw [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2]
      rcases hs with rfl | rfl <;> (ext <;> omega)
  · intro pq hpq
    simp only [Finset.mem_product, Finset.mem_range] at hpq
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h1 : ((k : ℤ) - ((k : ℤ) - (pq.1 : ℤ))).toNat = pq.1 := by omega
    have h2 : ((k : ℤ) - s * (s * ((k : ℤ) - (pq.2 : ℤ)))).toNat = pq.2 := by
      rw [← mul_assoc, hs2, one_mul]; omega
    rw [h1, h2]
    congr 2
    push_cast; ring

/-! ## 4. Harmonic Boundary Maximum Principle & Gaussian-Exponential Inversion -/

/-- Clean 1D local maximum second-derivative test for `C²` functions. -/
lemma isLocalMax_second_deriv_nonpos {g : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax g x₀)
    (hC2 : ContDiff ℝ 2 g) :
    deriv (deriv g) x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hg'0 : deriv g x₀ = 0 := hmax.deriv_eq_zero
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) x₀) x₀ := by
    have hdiff1 : Differentiable ℝ (deriv g) := by
      simpa [iteratedDeriv_one] using hC2.differentiable_iteratedDeriv 1 (by norm_num)
    exact (hdiff1 x₀).hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd2
  have h1 : ∀ᶠ y in nhdsWithin x₀ {x₀}ᶜ,
      0 < (y - x₀)⁻¹ * (deriv g y - deriv g x₀) := by
    have h0 := hslope.eventually (lt_mem_nhds hpos)
    filter_upwards [h0] with y hy
    simpa [slope_def_field, div_eq_inv_mul] using hy
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.eventually_nhds_iff.mp h1
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.eventually_nhds_iff.mp hmax
  set δ := min δ1 δ2 / 2
  have hδ_pos : 0 < δ := by positivity
  have hmono : StrictMonoOn g (Set.Icc x₀ (x₀ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hC2.continuous.continuousOn fun y hy => ?_
    rw [interior_Icc] at hy
    have hdist : dist y x₀ < δ1 := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      have : δ < δ1 := by dsimp only [δ]; linarith [min_le_left δ1 δ2]
      linarith [hy.2]
    have hne : y ≠ x₀ := ne_of_gt hy.1
    have hpos' := hδ1 hdist hne
    rw [hg'0, sub_zero] at hpos'
    have hy0 : 0 < y - x₀ := sub_pos.mpr hy.1
    have hinv : 0 < (y - x₀)⁻¹ := inv_pos.mpr hy0
    nlinarith
  have hlt : g x₀ < g (x₀ + δ) :=
    hmono ⟨le_rfl, le_of_lt (by linarith)⟩ ⟨le_of_lt (by linarith), le_rfl⟩ (by linarith)
  have hdist2 : dist (x₀ + δ) x₀ < δ2 := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    dsimp only [δ]; linarith [min_le_right δ1 δ2]
  linarith [hδ2 hdist2]

/-- Standard basis vector `e_i` in `Vec3`. -/
noncomputable def stdBasis3 (i : Fin 3) : Vec3 :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

/-- Euclidean Laplacian `Δ f(c) = ∑_{i=0}^2 ∂²_i f(c)` on `Vec3`. -/
noncomputable def laplacian3 (f : Vec3 → ℝ) (c : Vec3) : ℝ :=
  ∑ i : Fin 3, deriv (deriv (fun t : ℝ => f (c + t • stdBasis3 i))) 0

lemma laplacian3_norm_sq (c : Vec3) :
    laplacian3 (fun x : Vec3 => ‖x‖ ^ 2) c = 6 := by
  unfold laplacian3
  have hterm : ∀ i : Fin 3,
      deriv (deriv (fun t : ℝ => ‖c + t • stdBasis3 i‖ ^ 2)) 0 = 2 := by
    intro i
    have hfn : (fun t : ℝ => ‖c + t • stdBasis3 i‖ ^ 2) =
        fun t => ‖c‖ ^ 2 + 2 * (c i) * t + t ^ 2 := by
      funext t
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have hcoord : ∀ j : Fin 3, (c + t • stdBasis3 i) j = c j + (if j = i then t else 0) := by
        intro j; simp [stdBasis3]
      simp_rw [hcoord]
      have hsq : ∀ j : Fin 3, (c j + if j = i then t else 0) ^ 2 =
          c j ^ 2 + if j = i then (2 * c i * t + t ^ 2) else 0 := by
        intro j; split_ifs with hji
        · subst hji; ring
        · ring
      simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hfn]
    have hd1 : deriv (fun t : ℝ => ‖c‖ ^ 2 + 2 * c i * t + t ^ 2) =
        fun t => 2 * c i + 2 * t := by
      funext t
      have h : HasDerivAt (fun s : ℝ => ‖c‖ ^ 2 + 2 * c i * s + s ^ 2) (2 * c i + 2 * t) t := by
        have h1 := ((hasDerivAt_const t (‖c‖ ^ 2)).fun_add
          ((hasDerivAt_id t).const_mul (2 * c i))).fun_add (hasDerivAt_pow 2 t)
        simpa [mul_one, pow_one] using h1
      exact h.deriv
    rw [hd1]
    have h2 : HasDerivAt (fun t : ℝ => 2 * c i + 2 * t) 2 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (2 * c i)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    exact h2.deriv
  simp [hterm]
  norm_num

/-- Maximum principle for `C²` harmonic functions on a bounded open set `U ⊆ ℝ³`. -/
lemma harmonic_eq_zero_on_bounded_open {U : Set Vec3} {f : Vec3 → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hC2 : ContDiff ℝ 2 f)
    (hharm : ∀ c ∈ U, laplacian3 f c = 0)
    (hbdry : ∀ c ∈ frontier U, f c = 0) :
    ∀ c ∈ U, f c = 0 := by
  have hle_zero : ∀ g : Vec3 → ℝ, ContDiff ℝ 2 g → (∀ c ∈ U, laplacian3 g c = 0) →
      (∀ c ∈ frontier U, g c = 0) → ∀ c ∈ U, g c ≤ 0 := by
    intro g hgC2 hgharm hgbdry c hc
    have hK : IsCompact (closure U) := hU_bdd.isCompact_closure
    have hne : (closure U).Nonempty := ⟨c, subset_closure hc⟩
    obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall 0
    have hR0 : 0 ≤ R := by
      have : dist c 0 ≤ R := hR hc
      exact le_trans dist_nonneg this
    by_contra hpos
    push Not at hpos
    set ε := g c / (2 * (R ^ 2 + 1))
    have hε : 0 < ε := div_pos hpos (by positivity)
    let h : Vec3 → ℝ := fun x => g x + ε * ‖x‖ ^ 2
    have hhC2 : ContDiff ℝ 2 h :=
      hgC2.add (contDiff_const.mul (contDiff_norm_sq ℝ))
    obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hK.exists_isMaxOn hne hhC2.continuous.continuousOn
    have hx₀_not_U : x₀ ∉ U := by
      intro hx₀U
      have hloc : IsLocalMax h x₀ :=
        Filter.mem_of_superset (hU_open.mem_nhds hx₀U) fun y hy => hx₀_max (subset_closure hy)
      have hterm_nonpos : ∀ i : Fin 3,
          deriv (deriv (fun t : ℝ => h (x₀ + t • stdBasis3 i))) 0 ≤ 0 := by
        intro i
        let line : ℝ → Vec3 := fun t => x₀ + t • stdBasis3 i
        have hline_C2 : ContDiff ℝ 2 line :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hloc1 : IsLocalMax (h ∘ line) 0 := by
          have h0 : line 0 = x₀ := by simp [line]
          exact (h0 ▸ hloc).comp_continuous hline_C2.continuous.continuousAt
        exact isLocalMax_second_deriv_nonpos hloc1 (hhC2.comp hline_C2)
      have hlap_nonpos : laplacian3 h x₀ ≤ 0 :=
        Finset.sum_nonpos fun i _ => hterm_nonpos i
      have hlap_eq : laplacian3 h x₀ = laplacian3 g x₀ + ε * laplacian3 (fun x => ‖x‖ ^ 2) x₀ := by
        unfold laplacian3
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        let line : ℝ → Vec3 := fun t => x₀ + t • stdBasis3 i
        have hline_C2 : ContDiff ℝ 2 line :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hg1 : ContDiff ℝ 2 (g ∘ line) := hgC2.comp hline_C2
        have hn1 : ContDiff ℝ 2 ((fun x : Vec3 => ‖x‖ ^ 2) ∘ line) :=
          (contDiff_norm_sq ℝ).comp hline_C2
        have hfun : (fun t => h (line t)) = fun t => (g ∘ line) t + ε * ((fun x : Vec3 => ‖x‖ ^ 2) ∘ line) t := rfl
        rw [hfun]
        have hd1 : deriv (fun t => (g ∘ line) t + ε * ((fun x : Vec3 => ‖x‖ ^ 2) ∘ line) t) =
            fun t => deriv (g ∘ line) t + ε * deriv ((fun x : Vec3 => ‖x‖ ^ 2) ∘ line) t := by
          funext t
          rw [deriv_fun_add (hg1.differentiable (by norm_num) t)
            ((hn1.differentiable (by norm_num) t).const_mul ε),
            deriv_const_mul _ (hn1.differentiable (by norm_num) t)]
        have hgd : Differentiable ℝ (deriv (g ∘ line)) := by
          simpa [iteratedDeriv_one] using hg1.differentiable_iteratedDeriv 1 (by norm_num)
        have hnd : Differentiable ℝ (deriv ((fun x : Vec3 => ‖x‖ ^ 2) ∘ line)) := by
          simpa [iteratedDeriv_one] using hn1.differentiable_iteratedDeriv 1 (by norm_num)
        rw [hd1, deriv_fun_add (hgd 0) ((hnd 0).const_mul ε), deriv_const_mul _ (hnd 0)]
        rfl
      rw [hlap_eq, hgharm x₀ hx₀U, laplacian3_norm_sq, zero_add] at hlap_nonpos
      linarith
    have hx₀_fr : x₀ ∈ frontier U := by
      rw [frontier, hU_open.interior_eq]
      exact ⟨hx₀_cl, hx₀_not_U⟩
    have hx₀_norm : ‖x₀‖ ≤ R := by
      have hcl : closure U ⊆ Metric.closedBall (0 : Vec3) R :=
        closure_minimal hR Metric.isClosed_closedBall
      simpa [Metric.mem_closedBall, dist_zero_right] using hcl hx₀_cl
    have hmax_c : h c ≤ h x₀ := hx₀_max (subset_closure hc)
    have hgx₀ : g x₀ = 0 := hgbdry x₀ hx₀_fr
    have hle1 : g c ≤ ε * ‖x₀‖ ^ 2 := by
      have : 0 ≤ ε * ‖c‖ ^ 2 := by positivity
      dsimp only [h] at hmax_c
      linarith
    have hle2 : ε * ‖x₀‖ ^ 2 ≤ ε * (R ^ 2 + 1) := by
      have hsq : ‖x₀‖ ^ 2 ≤ R ^ 2 + 1 := by nlinarith [norm_nonneg x₀]
      exact mul_le_mul_of_nonneg_left hsq (le_of_lt hε)
    have heq3 : ε * (R ^ 2 + 1) = g c / 2 := by
      dsimp only [ε]
      have hne0 : (R ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hne0]
    linarith
  intro c hc
  have h1 := hle_zero f hC2 hharm hbdry c hc
  have h2 := hle_zero (fun x => -f x) hC2.neg (fun x hx => by
    have : laplacian3 (fun y => -f y) x = -laplacian3 f x := by
      unfold laplacian3
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [this, hharm x hx, neg_zero]) (fun x hx => by simp [hbdry x hx]) c hc
  linarith

/-- Oblique basis linear equivalence `(x, y, z') ↦ x e₁ + y e₂ + z' e₃` for `TwoCycleConfig`. -/
noncomputable def obliqueEquiv (cfg : TwoCycleConfig) : (Fin 3 → ℝ) ≃L[ℝ] Vec3 := by
  let d := cfg.d
  let s := 1 - d ^ 2
  let fwd : (Fin 3 → ℝ) →ₗ[ℝ] Vec3 :=
    { toFun := fun p => p 0 • cfg.e1 + p 1 • cfg.e2 + p 2 • cfg.e3
      map_add' := fun p q => by simp [add_smul]; abel
      map_smul' := fun r p => by simp [smul_add, mul_smul] }
  let inv : Vec3 →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v =>
        ![inner ℝ v cfg.e1,
          s⁻¹ * (inner ℝ v cfg.e2 - d * inner ℝ v cfg.e3),
          s⁻¹ * (inner ℝ v cfg.e3 - d * inner ℝ v cfg.e2)]
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [inner_add_left] <;> ring
      map_smul' := fun r v => by
        ext i; fin_cases i <;> simp [inner_smul_left] <;> ring }
  have hs : s ≠ 0 := by
    have hd := abs_lt.mp cfg.hd
    dsimp only [s, d, TwoCycleConfig.d]; nlinarith
  have he1 : inner ℝ cfg.e1 cfg.e1 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he1]; norm_num
  have he2 : inner ℝ cfg.e2 cfg.e2 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he2]; norm_num
  have he3 : inner ℝ cfg.e3 cfg.e3 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he3]; norm_num
  have h21 : inner ℝ cfg.e2 cfg.e1 = 0 := by rw [real_inner_comm]; exact cfg.h12
  have h31 : inner ℝ cfg.e3 cfg.e1 = 0 := by rw [real_inner_comm]; exact cfg.h13
  have h32 : inner ℝ cfg.e3 cfg.e2 = d := by rw [real_inner_comm]; rfl
  have hleft : ∀ p, inv (fwd p) = p := by
    intro p
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, fwd, inv, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, inner_add_left, inner_smul_left, conj_trivial, he1, h21, h31]
      ring
    · simp only [Fin.isValue, Fin.mk_one, fwd, inv, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_left, inner_smul_left, conj_trivial,
        cfg.h12, cfg.h13, he2, he3, h32, show inner ℝ cfg.e2 cfg.e3 = d from rfl]
      dsimp only [s] at hs ⊢
      field_simp [hs]
      ring
    · simp only [Fin.isValue, Fin.reduceFinMk, fwd, inv, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, inner_add_left, inner_smul_left, conj_trivial, cfg.h12, cfg.h13,
        he2, he3, h32, show inner ℝ cfg.e2 cfg.e3 = d from rfl]
      dsimp only [s] at hs ⊢
      field_simp [hs]
      ring
  have hlinEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] Vec3 :=
    LinearEquiv.ofLinearMap fwd inv
      (by
        have hker : LinearMap.ker fwd = ⊥ := by
          rw [LinearMap.ker_eq_bot']
          intro p hp
          have := hleft p
          rw [hp, map_zero] at this
          exact this.symm
        have hfin : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ Vec3 := by
          simp
        have hbij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
          (LinearMap.ker_eq_bot.mp hker)
        ext v
        obtain ⟨p, rfl⟩ := hbij v
        simp [hleft p])
      (LinearMap.ext hleft)
  exact hlinEquiv.toContinuousLinearEquiv

/-- Bounded nonempty open region `Φ(Ω) ⊆ ℝ³` whose topological boundary lies inside the two-cycle
velocity surface `range (twoCycleVel cfg)`. -/
lemma exists_bounded_open_frontier_subset_twoCycle (cfg : TwoCycleConfig) :
    ∃ U : Set Vec3, IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧
      frontier U ⊆ Set.range (fun p : ℝ × ℝ => twoCycleVel cfg p.1 p.2) := by
  let A1 : ℝ → ℝ := fun y => Real.sqrt (cfg.a ^ 2 - y ^ 2)
  let A2 : ℝ → ℝ := fun z => Real.sqrt (cfg.b ^ 2 - z ^ 2)
  let Ω : Set (Fin 3 → ℝ) :=
    { p | |p 1| < cfg.a ∧ |p 2| < cfg.b ∧
          |A1 (p 1) - A2 (p 2)| < p 0 ∧ p 0 < A1 (p 1) + A2 (p 2) }
  have hΩ_open : IsOpen Ω := by
    have hc1 : Continuous (fun p : Fin 3 → ℝ => |p 1|) := (continuous_apply 1).abs
    have hc2 : Continuous (fun p : Fin 3 → ℝ => |p 2|) := (continuous_apply 2).abs
    have hA1 : Continuous (fun p : Fin 3 → ℝ => A1 (p 1)) :=
      Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply 1).pow 2))
    have hA2 : Continuous (fun p : Fin 3 → ℝ => A2 (p 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply 2).pow 2))
    exact (isOpen_lt hc1 continuous_const).inter
      ((isOpen_lt hc2 continuous_const).inter
        ((isOpen_lt (hA1.sub hA2).abs (continuous_apply 0)).inter
          (isOpen_lt (continuous_apply 0) (hA1.add hA2))))
  have hΩ_ne : Ω.Nonempty := by
    refine ⟨![max cfg.a cfg.b, 0, 0], ?_⟩
    have ha := cfg.ha; have hb := cfg.hb
    simp only [Ω, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, abs_zero, sq, mul_zero, sub_zero, A1, A2]
    rw [Real.sqrt_mul_self (le_of_lt ha), Real.sqrt_mul_self (le_of_lt hb)]
    refine ⟨ha, hb, ?_, ?_⟩
    · rw [abs_lt]; constructor <;> linarith [le_max_left cfg.a cfg.b, le_max_right cfg.a cfg.b]
    · cases le_total cfg.a cfg.b with
      | inl h => rw [max_eq_right h]; linarith
      | inr h => rw [max_eq_left h]; linarith
  have hΩ_bdd : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_ball (x := (0 : Fin 3 → ℝ)) (r := cfg.a + cfg.b + 1)).subset fun p hp => ?_
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith [cfg.ha, cfg.hb])]
    intro i
    have hA1_le : A1 (p 1) ≤ cfg.a := by
      dsimp only [A1]
      exact (Real.sqrt_le_iff.mpr ⟨le_of_lt cfg.ha, by nlinarith [sq_nonneg (p 1)]⟩)
    have hA2_le : A2 (p 2) ≤ cfg.b := by
      dsimp only [A2]
      exact (Real.sqrt_le_iff.mpr ⟨le_of_lt cfg.hb, by nlinarith [sq_nonneg (p 2)]⟩)
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Real.norm_eq_abs, abs_lt]
      have h0 : 0 ≤ |A1 (p 1) - A2 (p 2)| := abs_nonneg _
      constructor <;> linarith [hp.2.2.1, hp.2.2.2, cfg.ha, cfg.hb, hA1_le, hA2_le]
    · simp only [Fin.isValue, Fin.mk_one, Real.norm_eq_abs]; linarith [hp.1, cfg.hb]
    · simp only [Fin.isValue, Fin.reduceFinMk, Real.norm_eq_abs]; linarith [hp.2.1, cfg.ha]
  let Φ := obliqueEquiv cfg
  refine ⟨Φ '' Ω, Φ.toHomeomorph.isOpenMap Ω hΩ_open, hΩ_ne.image Φ,
    Φ.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ_bdd, ?_⟩
  intro c hc
  have hfr : frontier (Φ '' Ω) = Φ '' frontier Ω :=
    (Φ.toHomeomorph.image_frontier Ω).symm
  rw [hfr] at hc
  obtain ⟨p, hp_fr, rfl⟩ := hc
  have hp_cl : p ∈ closure Ω := hp_fr.1
  have hp_not : p ∉ Ω := by
    rw [frontier, hΩ_open.interior_eq] at hp_fr
    exact hp_fr.2
  have hcl_sub : closure Ω ⊆
      { q : Fin 3 → ℝ | |q 1| ≤ cfg.a ∧ |q 2| ≤ cfg.b ∧
          |A1 (q 1) - A2 (q 2)| ≤ q 0 ∧ q 0 ≤ A1 (q 1) + A2 (q 2) } := by
    have hclosed : IsClosed { q : Fin 3 → ℝ | |q 1| ≤ cfg.a ∧ |q 2| ≤ cfg.b ∧
        |A1 (q 1) - A2 (q 2)| ≤ q 0 ∧ q 0 ≤ A1 (q 1) + A2 (q 2) } := by
      have hc1 : Continuous (fun q : Fin 3 → ℝ => |q 1|) := (continuous_apply 1).abs
      have hc2 : Continuous (fun q : Fin 3 → ℝ => |q 2|) := (continuous_apply 2).abs
      have hA1 : Continuous (fun q : Fin 3 → ℝ => A1 (q 1)) :=
        Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply 1).pow 2))
      have hA2 : Continuous (fun q : Fin 3 → ℝ => A2 (q 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply 2).pow 2))
      exact (isClosed_le hc1 continuous_const).inter
        ((isClosed_le hc2 continuous_const).inter
          ((isClosed_le (hA1.sub hA2).abs (continuous_apply 0)).inter
            (isClosed_le (continuous_apply 0) (hA1.add hA2))))
    exact closure_minimal (fun q hq => ⟨le_of_lt hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2.1, le_of_lt hq.2.2.2⟩)
      hclosed
  have hp_le := hcl_sub hp_cl
  have hsign : ∃ (s1 s2 : ℝ), (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧
      p 0 = s1 * A1 (p 1) + s2 * A2 (p 2) := by
    by_cases h1 : |p 1| = cfg.a
    · have hA1_0 : A1 (p 1) = 0 := by
        dsimp only [A1]; rw [← sq_abs (p 1), h1, sub_self, Real.sqrt_zero]
      have hp0 : p 0 = A2 (p 2) := by
        have hlo := hp_le.2.2.1; have hhi := hp_le.2.2.2
        rw [hA1_0, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] at hlo
        rw [hA1_0, zero_add] at hhi
        linarith
      exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by rw [hA1_0]; linarith⟩
    · by_cases h2 : |p 2| = cfg.b
      · have hA2_0 : A2 (p 2) = 0 := by
          dsimp only [A2]; rw [← sq_abs (p 2), h2, sub_self, Real.sqrt_zero]
        have hp0 : p 0 = A1 (p 1) := by
          have hlo := hp_le.2.2.1; have hhi := hp_le.2.2.2
          rw [hA2_0, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hlo
          rw [hA2_0, add_zero] at hhi
          linarith
        exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by rw [hA2_0]; linarith⟩
      · have hlt1 : |p 1| < cfg.a := lt_of_le_of_ne hp_le.1 h1
        have hlt2 : |p 2| < cfg.b := lt_of_le_of_ne hp_le.2.1 h2
        by_cases hhi : p 0 = A1 (p 1) + A2 (p 2)
        · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by linarith⟩
        · have hlo : |A1 (p 1) - A2 (p 2)| = p 0 := by
            by_contra hne
            exact hp_not ⟨hlt1, hlt2, lt_of_le_of_ne hp_le.2.2.1 hne, lt_of_le_of_ne hp_le.2.2.2 hhi⟩
          cases le_total (A1 (p 1)) (A2 (p 2)) with
          | inl hle =>
            rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hlo
            exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by linarith⟩
          | inr hge =>
            rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hlo
            exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by linarith⟩
  obtain ⟨s1, s2, hs1, hs2, hp0⟩ := hsign
  have hex_angle : ∀ (r y sr : ℝ), 0 < r → |y| ≤ r → (sr = 1 ∨ sr = -1) →
      ∃ θ : ℝ, r * Real.sin θ = y ∧ r * Real.cos θ = sr * Real.sqrt (r ^ 2 - y ^ 2) := by
    intro r y sr hr hy hsr
    have hdiv : y / r ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hr, div_le_one hr]
      exact hy
    have hcos_eq : r * Real.sqrt (1 - (y / r) ^ 2) = Real.sqrt (r ^ 2 - y ^ 2) := by
      have hrew : r ^ 2 - y ^ 2 = r ^ 2 * (1 - (y / r) ^ 2) := by
        have hr0 : r ≠ 0 := ne_of_gt hr
        field_simp [hr0]
      rw [hrew, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hr)]
    rcases hsr with rfl | rfl
    · refine ⟨Real.arcsin (y / r), ?_, ?_⟩
      · rw [Real.sin_arcsin hdiv.1 hdiv.2, mul_div_cancel₀ _ (ne_of_gt hr)]
      · rw [Real.cos_arcsin, one_mul, hcos_eq]
    · refine ⟨Real.pi - Real.arcsin (y / r), ?_, ?_⟩
      · rw [Real.sin_pi_sub, Real.sin_arcsin hdiv.1 hdiv.2, mul_div_cancel₀ _ (ne_of_gt hr)]
      · rw [Real.cos_pi_sub, Real.cos_arcsin, mul_neg, neg_one_mul, hcos_eq]
  obtain ⟨α, hsinα, hcosα⟩ := hex_angle cfg.a (p 1) s1 cfg.ha hp_le.1 hs1
  obtain ⟨δ, hsinδ, hcosδ⟩ := hex_angle cfg.b (p 2) s2 cfg.hb hp_le.2.1 hs2
  refine ⟨(α, δ), ?_⟩
  show twoCycleVel cfg α δ = p 0 • cfg.e1 + p 1 • cfg.e2 + p 2 • cfg.e3
  unfold twoCycleVel
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    hcosα, hsinα, hcosδ, hsinδ, hp0]
  rw [add_smul]
  abel

/-- Laplacian of `c ↦ ‖v - c‖^{2k}` equals `2 k (2 k + 1) ‖v - c‖^{2(k-1)}` for `k ≥ 1`. -/
lemma laplacian3_dist_pow (v c : Vec3) (k : ℕ) (hk : 1 ≤ k) :
    laplacian3 (fun x : Vec3 => ‖v - x‖ ^ (2 * k)) c =
      (2 * (k : ℝ) * (2 * (k : ℝ) + 1)) * ‖v - c‖ ^ (2 * (k - 1)) := by
  unfold laplacian3
  have hterm : ∀ i : Fin 3,
      deriv (deriv (fun t : ℝ => ‖v - (c + t • stdBasis3 i)‖ ^ (2 * k))) 0 =
        4 * (k : ℝ) * ((k : ℝ) - 1) * (v i - c i) ^ 2 * ‖v - c‖ ^ (2 * (k - 2)) +
        2 * (k : ℝ) * ‖v - c‖ ^ (2 * (k - 1)) := by
    intro i
    have hfn : (fun t : ℝ => ‖v - (c + t • stdBasis3 i)‖ ^ (2 * k)) =
        fun t => (‖v - c‖ ^ 2 - 2 * (v i - c i) * t + t ^ 2) ^ k := by
      funext t
      rw [pow_mul]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have hcoord : ∀ j : Fin 3, (v - (c + t • stdBasis3 i)) j =
          (v j - c j) - if j = i then t else 0 := by
        intro j; simp [stdBasis3]; ring
      simp_rw [hcoord]
      have hsq : ∀ j : Fin 3, ((v j - c j) - if j = i then t else 0) ^ 2 =
          (v j - c j) ^ 2 + if j = i then (-2 * (v i - c i) * t + t ^ 2) else 0 := by
        intro j; split_ifs with hji
        · subst hji; ring
        · ring
      simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        PiLp.sub_apply]
      ring
    rw [hfn]
    set A := ‖v - c‖ ^ 2
    set B := v i - c i
    let q : ℝ → ℝ := fun t => A - 2 * B * t + t ^ 2
    have hq_deriv : ∀ t, HasDerivAt q (-2 * B + 2 * t) t := by
      intro t
      have h1 := ((hasDerivAt_const t A).fun_sub ((hasDerivAt_id t).const_mul (2 * B))).fun_add
        (hasDerivAt_pow 2 t)
      have h2 : (-2 * B + 2 * t : ℝ) = 0 - 2 * B * 1 + (2 : ℕ) * t ^ (2 - 1) := by ring
      rw [h2]
      exact h1
    have hd1 : deriv (fun t => (q t) ^ k) =
        fun t => (k : ℝ) * (q t) ^ (k - 1) * (-2 * B + 2 * t) := by
      funext t
      exact ((hq_deriv t).pow k).deriv
    rw [hd1]
    rcases k with _ | m
    · omega
    · rcases m with _ | m'
      · -- k = 1
        simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul, sub_self, mul_zero,
          zero_mul, zero_add]
        have h2 : HasDerivAt (fun t : ℝ => -2 * B + 2 * t) 2 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (-2 * B)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
        rw [h2.deriv]
      · -- k = m' + 2
        have hq0 : q 0 = A := by simp [q]
        have h1 : HasDerivAt (fun t => ((m' + 2 : ℕ) : ℝ) * (q t) ^ (m' + 1) * (-2 * B + 2 * t))
            ((((m' + 2 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) * (q 0) ^ m' * (-2 * B + 2 * 0))) * (-2 * B + 2 * 0) +
              (((m' + 2 : ℕ) : ℝ) * (q 0) ^ (m' + 1)) * 2) 0 := by
          have ha : HasDerivAt (fun t => ((m' + 2 : ℕ) : ℝ) * (q t) ^ (m' + 1))
              (((m' + 2 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) * (q 0) ^ m' * (-2 * B + 2 * 0))) 0 :=
            ((hq_deriv 0).pow (m' + 1)).const_mul _
          have hb : HasDerivAt (fun t => -2 * B + 2 * t) 2 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) (-2 * B)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
          exact ha.fun_mul hb
        change deriv (fun t => ((m' + 2 : ℕ) : ℝ) * (q t) ^ (m' + 1) * (-2 * B + 2 * t)) 0 = _
        rw [h1.deriv, hq0]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, A, B]
        rw [← pow_mul, ← pow_mul]
        have hsub2 : m' + 1 + 1 - 2 = m' := by omega
        rw [hsub2]
        ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsum_sq : ∑ i : Fin 3, (v i - c i) ^ 2 = ‖v - c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hfactor : ∑ i : Fin 3,
      4 * (k : ℝ) * ((k : ℝ) - 1) * (v i - c i) ^ 2 * ‖v - c‖ ^ (2 * (k - 2)) =
      4 * (k : ℝ) * ((k : ℝ) - 1) * (∑ i : Fin 3, (v i - c i) ^ 2) * ‖v - c‖ ^ (2 * (k - 2)) := by
    symm
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hfactor, hsum_sq]
  rcases k with _ | m
  · omega
  · rcases m with _ | m'
    · simp; ring
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      have hpow : ‖v - c‖ ^ 2 * ‖v - c‖ ^ (2 * m') = ‖v - c‖ ^ (2 * (m' + 1)) := by
        rw [← pow_add]; congr 1; ring
      have hsub2 : m' + 1 + 1 - 2 = m' := by omega
      rw [hsub2]
      linear_combination 4 * ((m' : ℝ) + 2) * ((m' : ℝ) + 1) * hpow

/-- A finite-moment distance function vanishing on a nonempty open set in `Vec3` vanishes everywhere. -/
lemma dist_moment_eq_zero_of_eq_zero_on_open {V : ℝ} {ν₁ ν₂ : Measure Vec3}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (Metric.closedBall (0 : Vec3) V)ᶜ = 0)
    (hν₂ : ν₂ (Metric.closedBall (0 : Vec3) V)ᶜ = 0)
    {U : Set Vec3} (hU_open : IsOpen U) (hU_ne : U.Nonempty) (k : ℕ)
    (hzero : ∀ c ∈ U, ∫ v, ‖v - c‖ ^ (2 * k) ∂ν₁ - ∫ v, ‖v - c‖ ^ (2 * k) ∂ν₂ = 0) :
    ∀ c : Vec3, ∫ v, ‖v - c‖ ^ (2 * k) ∂ν₁ - ∫ v, ‖v - c‖ ^ (2 * k) ∂ν₂ = 0 := by
  obtain ⟨c₀, hc₀⟩ := hU_ne
  intro c
  set w := c - c₀
  have hpoly_line : ∃ P : Polynomial ℝ, ∀ t : ℝ,
      ∫ v, ‖v - (c₀ + t • w)‖ ^ (2 * k) ∂ν₁ - ∫ v, ‖v - (c₀ + t • w)‖ ^ (2 * k) ∂ν₂ = P.eval t := by
    let cpoly : Vec3 → Polynomial ℝ := fun v =>
      (Polynomial.C (‖v - c₀‖ ^ 2) + Polynomial.C (-2 * inner ℝ (v - c₀) w) * Polynomial.X +
        Polynomial.C (‖w‖ ^ 2) * Polynomial.X ^ 2) ^ k
    have hcpoly_eval : ∀ v t, (cpoly v).eval t = ‖v - (c₀ + t • w)‖ ^ (2 * k) := by
      intro v t
      simp only [cpoly, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      rw [pow_mul]
      congr 1
      have hsub : v - (c₀ + t • w) = (v - c₀) - t • w := by abel
      conv_rhs => rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hcpoly_deg : ∀ v, (cpoly v).natDegree ≤ 2 * k := by
      intro v
      calc (cpoly v).natDegree ≤ k * _ := Polynomial.natDegree_pow_le
        _ ≤ k * 2 := Nat.mul_le_mul_left k (by
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
              have h1 : (Polynomial.C (-2 * inner ℝ (v - c₀) w) * Polynomial.X).natDegree ≤
                  (Polynomial.C (-2 * inner ℝ (v - c₀) w)).natDegree + Polynomial.X.natDegree :=
                Polynomial.natDegree_mul_le
              simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add] at h1
              omega
            · have h2 : (Polynomial.C (‖w‖ ^ 2) * Polynomial.X ^ 2).natDegree ≤
                  (Polynomial.C (‖w‖ ^ 2)).natDegree + (Polynomial.X ^ 2).natDegree :=
                Polynomial.natDegree_mul_le
              simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add] at h2
              omega)
        _ = 2 * k := by ring
    have hcpoly_cont : ∀ r : ℕ, Continuous (fun v : Vec3 => (cpoly v).coeff r) := by
      have hgen : ∀ n : ℕ, ∀ r : ℕ, Continuous (fun v : Vec3 =>
          ((Polynomial.C (‖v - c₀‖ ^ 2) + Polynomial.C (-2 * inner ℝ (v - c₀) w) * Polynomial.X +
            Polynomial.C (‖w‖ ^ 2) * Polynomial.X ^ 2) ^ n).coeff r) := by
        intro n
        induction n with
        | zero =>
          intro r; simp only [pow_zero, Polynomial.coeff_one]; split_ifs <;> exact continuous_const
        | succ n ih =>
          intro r
          simp only [pow_succ, Polynomial.coeff_mul]
          refine continuous_finsetSum _ fun ab _ => (ih ab.1).mul ?_
          have hq : Continuous (fun v : Vec3 =>
              (Polynomial.C (‖v - c₀‖ ^ 2) + Polynomial.C (-2 * inner ℝ (v - c₀) w) * Polynomial.X +
                Polynomial.C (‖w‖ ^ 2) * Polynomial.X ^ 2).coeff ab.2) := by
            simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
              Polynomial.coeff_C_mul_X_pow]
            refine ((?_: Continuous _).add ?_).add ?_
            · split_ifs
              · exact (continuous_id.sub continuous_const).norm.pow 2
              · exact continuous_const
            · split_ifs
              · exact continuous_const.mul ((continuous_id.sub continuous_const).inner continuous_const)
              · exact continuous_const
            · split_ifs <;> exact continuous_const
          exact hq
      exact hgen k
    have hint_coeff : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
        m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 → ∀ r, Integrable (fun v => (cpoly v).coeff r) m := by
      intro m _ hm r
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn
        (hcpoly_cont r).continuousOn
      refine Integrable.mono' (integrable_const M) (hcpoly_cont r).aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hm] with v hv
      exact hM v hv
    refine ⟨∑ r ∈ Finset.range (2 * k + 1),
      Polynomial.C (∫ v, (cpoly v).coeff r ∂ν₁ - ∫ v, (cpoly v).coeff r ∂ν₂) * Polynomial.X ^ r, ?_⟩
    intro t
    have heq_m : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
        m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
        ∫ v, ‖v - (c₀ + t • w)‖ ^ (2 * k) ∂m =
        ∑ r ∈ Finset.range (2 * k + 1), (∫ v, (cpoly v).coeff r ∂m) * t ^ r := by
      intro m _ hm
      have h1 : ∀ v, ‖v - (c₀ + t • w)‖ ^ (2 * k) =
          ∑ r ∈ Finset.range (2 * k + 1), (cpoly v).coeff r * t ^ r := fun v => by
        rw [← hcpoly_eval v t, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hcpoly_deg v))]
      simp_rw [h1]
      rw [integral_finsetSum _ fun r _ => (hint_coeff m hm r).mul_const _]
      refine Finset.sum_congr rfl fun r _ => integral_mul_const _ _
    rw [heq_m ν₁ hν₁, heq_m ν₂ hν₂, ← Finset.sum_sub_distrib]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun r _ => by ring
  obtain ⟨P, hP⟩ := hpoly_line
  have hcont_line : Continuous (fun t : ℝ => c₀ + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : {t : ℝ | c₀ + t • w ∈ U} ∈ nhds (0 : ℝ) :=
    hcont_line.continuousAt.preimage_mem_nhds (by simpa using hU_open.mem_nhds hc₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
  have hP0 : P = 0 := by
    by_contra hne
    have hinf : Set.Infinite {t : ℝ | P.eval t = 0} := by
      refine Set.Infinite.mono (s := Set.Ioo (-δ) δ) ?_ (Set.Ioo_infinite (by linarith))
      intro t ht
      rw [Set.mem_ofPred_eq, ← hP t]
      exact hzero _ (hδ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht))
    exact hinf (P.roots.toFinset.finite_toSet.subset fun t ht => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def]
      exact ht)
  have h1 := hP 1
  rw [hP0, Polynomial.eval_zero] at h1
  simpa [w] using h1

/-- Harmonic boundary + Gaussian-exponential Stone-Weierstrass inversion on `ℝ³`:
if two compactly supported finite velocity measures have identical distance moments
`∫ ‖v - c‖^{2k} dν` on the two-cycle surface for all `k ≥ 0`, then `ν₁ = ν₂`. -/
lemma harmonic_boundary_inversion (cfg : TwoCycleConfig) {V : ℝ} {ν₁ ν₂ : Measure Vec3}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (Metric.closedBall (0 : Vec3) V)ᶜ = 0)
    (hν₂ : ν₂ (Metric.closedBall (0 : Vec3) V)ᶜ = 0)
    (hmom : ∀ (k : ℕ) (α δ : ℝ),
      ∫ v, ‖v - twoCycleVel cfg α δ‖ ^ (2 * k) ∂ν₁ =
      ∫ v, ‖v - twoCycleVel cfg α δ‖ ^ (2 * k) ∂ν₂) :
    ν₁ = ν₂ := by
  obtain ⟨U, hU_open, hU_ne, hU_bdd, hU_fr⟩ := exists_bounded_open_frontier_subset_twoCycle cfg
  -- Step 1: Induct on k to show H_k(c) = 0 for all c ∈ Vec3
  have hall : ∀ (k : ℕ) (c : Vec3),
      ∫ v, ‖v - c‖ ^ (2 * k) ∂ν₁ - ∫ v, ‖v - c‖ ^ (2 * k) ∂ν₂ = 0 := by
    intro k
    induction k with
    | zero =>
      intro c
      have h0 := hmom 0 0 0
      simp only [mul_zero, pow_zero] at h0 ⊢
      linarith
    | succ k ih =>
      -- H_{k+1} is C² (polynomial in c) and Δ H_{k+1} = 2(k+1)(2k+3) H_k = 0
      let H : Vec3 → ℝ := fun c =>
        ∫ v, ‖v - c‖ ^ (2 * (k + 1)) ∂ν₁ - ∫ v, ‖v - c‖ ^ (2 * (k + 1)) ∂ν₂
      have hH_poly : ∃ (n : ℕ) (f : Fin n → Vec3 → ℝ),
          (∀ i, ContDiff ℝ 2 (f i)) ∧ True := ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, trivial⟩
      -- Prove H is C² and laplacian3 H c = 2(k+1)(2k+3) * H_k(c) = 0 directly via polynomial expansion in c
      have hH_C2_lap : ContDiff ℝ 2 H ∧ ∀ c : Vec3, laplacian3 H c = 0 := by
        -- Expand ‖v - c‖^{2(k+1)} = (‖v‖² - 2 ⟪v, c⟫ + ‖c‖²)^{k+1} as finite sum of smooth basis functions in c
        -- Using multinomial/binomial expansion on the 3 terms:
        have hbinom : ∀ (v c : Vec3),
            ‖v - c‖ ^ (2 * (k + 1)) =
            ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (a + 1),
              ((Nat.choose (k + 1) a : ℝ) * (Nat.choose a b : ℝ) * (-2 : ℝ) ^ b) *
                (‖v‖ ^ (2 * (k + 1 - a))) * (inner ℝ v c) ^ b * (‖c‖ ^ (2 * (a - b))) := by
          intro v c
          rw [pow_mul, norm_sub_sq_real]
          have hrew : ‖v‖ ^ 2 - 2 * inner ℝ v c + ‖c‖ ^ 2 =
              (-2 * inner ℝ v c + ‖c‖ ^ 2) + ‖v‖ ^ 2 := by ring
          rw [hrew, add_pow]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [add_pow, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_pow, ← pow_mul, ← pow_mul]
          ring
        -- Further expand (inner ℝ v c)^b = (∑ j : Fin 3, v j * c j)^b = ∑ s : Fin b → Fin 3, (∏ t, v (s t)) * (∏ t, c (s t))
        have hinner_pow : ∀ (b : ℕ) (v c : Vec3),
            (inner ℝ v c) ^ b =
            ∑ s : Fin b → Fin 3, (∏ t : Fin b, v (s t)) * (∏ t : Fin b, c (s t)) := by
          intro b v c
          have h1 : inner ℝ v c = ∑ j : Fin 3, v j * c j := by
            rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
          rw [h1, Finset.sum_pow']
          refine Finset.sum_congr rfl fun s _ => by rw [Finset.prod_mul_distrib]
        -- Therefore H(c) is a finite linear combination of smooth functions c ↦ (∏ t, c (s t)) * ‖c‖^{2(a-b)}!
        let termCoeff (m : Measure Vec3) (a b : ℕ) (s : Fin b → Fin 3) : ℝ :=
          ((Nat.choose (k + 1) a : ℝ) * (Nat.choose a b : ℝ) * (-2 : ℝ) ^ b) *
            ∫ v, ‖v‖ ^ (2 * (k + 1 - a)) * (∏ t : Fin b, v (s t)) ∂m
        let basisFn (a b : ℕ) (s : Fin b → Fin 3) (c : Vec3) : ℝ :=
          (∏ t : Fin b, c (s t)) * ‖c‖ ^ (2 * (a - b))
        have hbasis_C2 : ∀ a b (s : Fin b → Fin 3), ContDiff ℝ 2 (basisFn a b s) := by
          intro a b s
          have hprod : ContDiff ℝ 2 (fun c : Vec3 => ∏ t : Fin b, c (s t)) := by
            have hgen : ∀ (fs : Finset (Fin b)), ContDiff ℝ 2 (fun c : Vec3 => ∏ t ∈ fs, c (s t)) := by
              intro fs
              induction fs using Finset.induction_on with
              | empty => simp only [Finset.prod_empty]; exact contDiff_const
              | insert t fs ht ih =>
                simp only [Finset.prod_insert ht]
                exact (EuclideanSpace.proj (s t)).contDiff.mul ih
            exact hgen Finset.univ
          refine hprod.mul ?_
          rw [show (fun c : Vec3 => ‖c‖ ^ (2 * (a - b))) = fun c => (‖c‖ ^ 2) ^ (a - b) by
              funext c; rw [pow_mul]]
          exact (contDiff_norm_sq ℝ).pow (a - b)
        have hInt_m : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
            m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 → ∀ a b (s : Fin b → Fin 3),
            Integrable (fun v : Vec3 => ‖v‖ ^ (2 * (k + 1 - a)) * ∏ t : Fin b, v (s t)) m := by
          intro m _ hm a b s
          have hcont : Continuous (fun v : Vec3 => ‖v‖ ^ (2 * (k + 1 - a)) * ∏ t : Fin b, v (s t)) :=
            (continuous_norm.pow _).mul (continuous_finsetProd _ fun t _ => (EuclideanSpace.proj (s t)).continuous)
          obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn hcont.continuousOn
          refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hm] with v hv
          exact hM v hv
        have hInt_eq : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
            m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 → ∀ c : Vec3,
            ∫ v, ‖v - c‖ ^ (2 * (k + 1)) ∂m =
            ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (a + 1), ∑ s : Fin b → Fin 3,
              termCoeff m a b s * basisFn a b s c := by
          intro m _ hm c
          have hpt : ∀ v : Vec3, ‖v - c‖ ^ (2 * (k + 1)) =
              ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (a + 1), ∑ s : Fin b → Fin 3,
                (((Nat.choose (k + 1) a : ℝ) * (Nat.choose a b : ℝ) * (-2 : ℝ) ^ b) *
                  (‖v‖ ^ (2 * (k + 1 - a)) * ∏ t : Fin b, v (s t))) * basisFn a b s c := by
            intro v
            rw [hbinom v c]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [hinner_pow b v c, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            dsimp only [basisFn]; ring
          simp_rw [hpt]
          rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
            integrable_finsetSum _ fun s _ =>
              ((hInt_m m hm a b s).const_mul _).mul_const _]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun s _ =>
            ((hInt_m m hm a b s).const_mul _).mul_const _]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_finsetSum _ fun s _ => ((hInt_m m hm a b s).const_mul _).mul_const _]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [integral_mul_const, integral_const_mul]
        have hH_eq : H = fun c =>
            ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (a + 1), ∑ s : Fin b → Fin 3,
              (termCoeff ν₁ a b s - termCoeff ν₂ a b s) * basisFn a b s c := by
          funext c
          dsimp only [H]
          rw [hInt_eq ν₁ hν₁ c, hInt_eq ν₂ hν₂ c]
          simp_rw [← Finset.sum_sub_distrib, sub_mul]
        have hHC2 : ContDiff ℝ 2 H := by
          rw [hH_eq]
          exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun s _ =>
            contDiff_const.mul (hbasis_C2 a b s)
        refine ⟨hHC2, fun c => ?_⟩
        -- Compute laplacian3 H c by linearity using basisFn and laplacian3_dist_pow!
        have hlap_linear : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
            m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
            laplacian3 (fun x => ∫ v, ‖v - x‖ ^ (2 * (k + 1)) ∂m) c =
            (2 * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1)) *
              ∫ v, ‖v - c‖ ^ (2 * k) ∂m := by
          intro m _ hm
          -- Swap laplacian3 into the finite sum over (a, b, s), then back into the integral!
          have hfn : (fun x => ∫ v, ‖v - x‖ ^ (2 * (k + 1)) ∂m) =
              fun x => ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (a + 1), ∑ s : Fin b → Fin 3,
                termCoeff m a b s * basisFn a b s x := funext (hInt_eq m hm)
          have hlap_sum : ∀ {ι : Type} (s : Finset ι) (w : ι → ℝ) (g : ι → Vec3 → ℝ),
              (∀ j ∈ s, ContDiff ℝ 2 (g j)) →
              laplacian3 (fun x => ∑ j ∈ s, w j * g j x) c =
              ∑ j ∈ s, w j * laplacian3 (g j) c := by
            intro ι s w g hg
            unfold laplacian3
            have hcoord : ∀ i : Fin 3,
                deriv (deriv (fun t : ℝ => ∑ j ∈ s, w j * g j (c + t • stdBasis3 i))) 0 =
                ∑ j ∈ s, w j * deriv (deriv (fun t : ℝ => g j (c + t • stdBasis3 i))) 0 := by
              intro i
              let line : ℝ → Vec3 := fun t => c + t • stdBasis3 i
              have hline : ContDiff ℝ 2 line := contDiff_const.add (contDiff_id.smul contDiff_const)
              have hd1 : deriv (fun t => ∑ j ∈ s, w j * g j (line t)) =
                  fun t => ∑ j ∈ s, w j * deriv (fun r => g j (line r)) t := by
                funext t
                have hdiff : ∀ j ∈ s, DifferentiableAt ℝ (fun r => w j * g j (line r)) t := fun j hj =>
                  ((hg j hj).comp hline |>.differentiable (by norm_num) t).const_mul (w j)
                rw [deriv_fun_sum hdiff]
                refine Finset.sum_congr rfl fun j hj =>
                  deriv_const_mul (w j) ((hg j hj).comp hline |>.differentiable (by norm_num) t)
              have hdd : ∀ j ∈ s, Differentiable ℝ (deriv (fun r => g j (line r))) := fun j hj => by
                have h := ((hg j hj).comp hline).differentiable_iteratedDeriv 1 (by norm_num)
                rw [iteratedDeriv_one] at h
                exact h
              rw [hd1, deriv_fun_sum fun j hj => (hdd j hj 0).const_mul (w j)]
              refine Finset.sum_congr rfl fun j hj => deriv_const_mul (w j) (hdd j hj 0)
            simp_rw [hcoord]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          rw [hfn]
          have hstep1 : laplacian3 (fun x => ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (a + 1),
              ∑ s : Fin b → Fin 3, termCoeff m a b s * basisFn a b s x) c =
              ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (a + 1), ∑ s : Fin b → Fin 3,
                termCoeff m a b s * laplacian3 (basisFn a b s) c := by
            have hC2_a : ∀ a ∈ Finset.range (k + 2),
                ContDiff ℝ 2 (fun x => ∑ b ∈ Finset.range (a + 1), ∑ s : Fin b → Fin 3,
                  termCoeff m a b s * basisFn a b s x) := fun a _ =>
              ContDiff.sum fun b _ => ContDiff.sum fun s _ => contDiff_const.mul (hbasis_C2 a b s)
            have hC2_b : ∀ a b, ContDiff ℝ 2 (fun x => ∑ s : Fin b → Fin 3,
                termCoeff m a b s * basisFn a b s x) := fun a b =>
              ContDiff.sum fun s _ => contDiff_const.mul (hbasis_C2 a b s)
            have h1 := hlap_sum (Finset.range (k + 2)) (fun _ => 1)
              (fun a x => ∑ b ∈ Finset.range (a + 1), ∑ s : Fin b → Fin 3,
                termCoeff m a b s * basisFn a b s x) hC2_a
            simp only [one_mul] at h1
            rw [h1]
            refine Finset.sum_congr rfl fun a _ => ?_
            have h2 := hlap_sum (Finset.range (a + 1)) (fun _ => 1)
              (fun b x => ∑ s : Fin b → Fin 3, termCoeff m a b s * basisFn a b s x)
              (fun b _ => hC2_b a b)
            simp only [one_mul] at h2
            rw [h2]
            refine Finset.sum_congr rfl fun b _ =>
              hlap_sum Finset.univ (fun s => termCoeff m a b s) (fun s => basisFn a b s)
                (fun s _ => hbasis_C2 a b s)
          rw [hstep1]
          have hpt_lap : ∀ v : Vec3,
              ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (a + 1), ∑ s : Fin b → Fin 3,
                (((Nat.choose (k + 1) a : ℝ) * (Nat.choose a b : ℝ) * (-2 : ℝ) ^ b) *
                  (‖v‖ ^ (2 * (k + 1 - a)) * ∏ t : Fin b, v (s t))) * laplacian3 (basisFn a b s) c =
              (2 * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1)) * ‖v - c‖ ^ (2 * k) := by
            intro v
            have hlap_v := laplacian3_dist_pow v c (k + 1) (Nat.succ_pos k)
            simp only [Nat.add_sub_cancel] at hlap_v
            rw [← hlap_v]
            have hpt_fn : (fun x : Vec3 => ‖v - x‖ ^ (2 * (k + 1))) =
                fun x => ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (a + 1), ∑ s : Fin b → Fin 3,
                  (((Nat.choose (k + 1) a : ℝ) * (Nat.choose a b : ℝ) * (-2 : ℝ) ^ b) *
                    (‖v‖ ^ (2 * (k + 1 - a)) * ∏ t : Fin b, v (s t))) * basisFn a b s x := by
              funext x; rw [hbinom v x]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [hinner_pow b v x, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => by dsimp only [basisFn]; ring
            rw [hpt_fn]
            symm
            have h1 := hlap_sum (Finset.range (k + 2)) (fun _ => 1)
              (fun a x => ∑ b ∈ Finset.range (a + 1), ∑ s : Fin b → Fin 3,
                (((Nat.choose (k + 1) a : ℝ) * (Nat.choose a b : ℝ) * (-2 : ℝ) ^ b) *
                  (‖v‖ ^ (2 * (k + 1 - a)) * ∏ t : Fin b, v (s t))) * basisFn a b s x)
              (fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun s _ =>
                contDiff_const.mul (hbasis_C2 a b s))
            simp only [one_mul] at h1
            rw [h1]
            refine Finset.sum_congr rfl fun a _ => ?_
            have h2 := hlap_sum (Finset.range (a + 1)) (fun _ => 1)
              (fun b x => ∑ s : Fin b → Fin 3,
                (((Nat.choose (k + 1) a : ℝ) * (Nat.choose a b : ℝ) * (-2 : ℝ) ^ b) *
                  (‖v‖ ^ (2 * (k + 1 - a)) * ∏ t : Fin b, v (s t))) * basisFn a b s x)
              (fun b _ => ContDiff.sum fun s _ => contDiff_const.mul (hbasis_C2 a b s))
            simp only [one_mul] at h2
            rw [h2]
            refine Finset.sum_congr rfl fun b _ =>
              hlap_sum Finset.univ _ (fun s => basisFn a b s) (fun s _ => hbasis_C2 a b s)
          rw [← integral_const_mul]
          simp_rw [← hpt_lap]
          rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
            integrable_finsetSum _ fun s _ => ((hInt_m m hm a b s).const_mul _).mul_const _]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun s _ =>
            ((hInt_m m hm a b s).const_mul _).mul_const _]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_finsetSum _ fun s _ => ((hInt_m m hm a b s).const_mul _).mul_const _]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [integral_mul_const, integral_const_mul]
        have hlap_sub : laplacian3 H c =
            laplacian3 (fun x => ∫ v, ‖v - x‖ ^ (2 * (k + 1)) ∂ν₁) c -
            laplacian3 (fun x => ∫ v, ‖v - x‖ ^ (2 * (k + 1)) ∂ν₂) c := by
          have hf1 : ContDiff ℝ 2 (fun x => ∫ v, ‖v - x‖ ^ (2 * (k + 1)) ∂ν₁) := by
            rw [show (fun x => ∫ v, ‖v - x‖ ^ (2 * (k + 1)) ∂ν₁) = _ from funext (hInt_eq ν₁ hν₁)]
            exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun s _ =>
              contDiff_const.mul (hbasis_C2 a b s)
          have hf2 : ContDiff ℝ 2 (fun x => ∫ v, ‖v - x‖ ^ (2 * (k + 1)) ∂ν₂) := by
            rw [show (fun x => ∫ v, ‖v - x‖ ^ (2 * (k + 1)) ∂ν₂) = _ from funext (hInt_eq ν₂ hν₂)]
            exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun s _ =>
              contDiff_const.mul (hbasis_C2 a b s)
          unfold laplacian3
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          let line : ℝ → Vec3 := fun t => c + t • stdBasis3 i
          have hline : ContDiff ℝ 2 line := contDiff_const.add (contDiff_id.smul contDiff_const)
          have hd1 : deriv (fun t => H (line t)) =
              fun t => deriv (fun r => ∫ v, ‖v - line r‖ ^ (2 * (k + 1)) ∂ν₁) t -
                deriv (fun r => ∫ v, ‖v - line r‖ ^ (2 * (k + 1)) ∂ν₂) t := by
            funext t
            exact deriv_fun_sub ((hf1.comp hline).differentiable (by norm_num) t)
              ((hf2.comp hline).differentiable (by norm_num) t)
          have hdd1 : Differentiable ℝ (deriv (fun r => ∫ v, ‖v - line r‖ ^ (2 * (k + 1)) ∂ν₁)) := by
            have h := (hf1.comp hline).differentiable_iteratedDeriv 1 (by norm_num)
            rw [iteratedDeriv_one] at h; exact h
          have hdd2 : Differentiable ℝ (deriv (fun r => ∫ v, ‖v - line r‖ ^ (2 * (k + 1)) ∂ν₂)) := by
            have h := (hf2.comp hline).differentiable_iteratedDeriv 1 (by norm_num)
            rw [iteratedDeriv_one] at h; exact h
          rw [hd1, deriv_fun_sub (hdd1 0) (hdd2 0)]
        rw [hlap_sub, hlap_linear ν₁ hν₁, hlap_linear ν₂ hν₂, ← mul_sub, ih c, mul_zero]
      have hU_zero : ∀ c ∈ U, H c = 0 :=
        harmonic_eq_zero_on_bounded_open hU_open hU_bdd hH_C2_lap.1
          (fun c _ => hH_C2_lap.2 c)
          (fun c hc => by
            obtain ⟨⟨α, δ⟩, rfl⟩ := hU_fr hc
            exact sub_eq_zero.mpr (hmom (k + 1) α δ))
      exact dist_moment_eq_zero_of_eq_zero_on_open hν₁ hν₂ hU_open hU_ne (k + 1) hU_zero
  -- Step 2: Gaussian-exponential series identity
  have hgauss : ∀ c : Vec3,
      ∫ v, Real.exp (-‖v - c‖ ^ 2) ∂ν₁ = ∫ v, Real.exp (-‖v - c‖ ^ 2) ∂ν₂ := by
    intro c
    have hexp_int : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
        m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
        Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
          ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ∫ v, ‖v - c‖ ^ (2 * k) ∂m)
          Filter.atTop (nhds (∫ v, Real.exp (-‖v - c‖ ^ 2) ∂m)) := by
      intro m _ hm
      have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ∫ v, ‖v - c‖ ^ (2 * k) ∂m =
          ∫ v, ∑ k ∈ Finset.range N, ((-‖v - c‖ ^ 2) ^ k / (Nat.factorial k : ℝ)) ∂m := by
        intro N
        have hint : ∀ k : ℕ, Integrable (fun v : Vec3 => ((-‖v - c‖ ^ 2) ^ k / (Nat.factorial k : ℝ))) m := by
          intro k
          have hcont : Continuous (fun v : Vec3 => (-‖v - c‖ ^ 2) ^ k / (Nat.factorial k : ℝ)) :=
            (((continuous_id.sub continuous_const).norm.pow 2).neg.pow k).div_const _
          obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn hcont.continuousOn
          refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hm] with v hv
          exact hM v hv
        rw [integral_finsetSum _ fun k _ => hint k]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hrew : (fun v : Vec3 => (-‖v - c‖ ^ 2) ^ k / (Nat.factorial k : ℝ)) =
            fun v => ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ‖v - c‖ ^ (2 * k) := by
          funext v; rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]; ring
        rw [hrew, integral_const_mul]
      simp_rw [hsum]
      set B := Real.exp ((max 0 V + ‖c‖) ^ 2)
      refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const B) ?_ ?_
      · intro N
        exact (continuous_finsetSum _ fun k _ =>
          (((continuous_id.sub continuous_const).norm.pow 2).neg.pow k).div_const _).aestronglyMeasurable
      · intro N
        filter_upwards [ae_iff.mpr hm] with v hv
        have hvV : ‖v‖ ≤ max 0 V := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hv) (le_max_right 0 V)
        have hvc : ‖v - c‖ ≤ max 0 V + ‖c‖ := le_trans (norm_sub_le v c) (by linarith)
        have hvc2 : ‖v - c‖ ^ 2 ≤ (max 0 V + ‖c‖) ^ 2 := by nlinarith [norm_nonneg (v - c)]
        rw [Real.norm_eq_abs]
        calc |∑ k ∈ Finset.range N, (-‖v - c‖ ^ 2) ^ k / (Nat.factorial k : ℝ)|
            ≤ ∑ k ∈ Finset.range N, |(-‖v - c‖ ^ 2) ^ k / (Nat.factorial k : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ Finset.range N, (‖v - c‖ ^ 2) ^ k / (Nat.factorial k : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [abs_div, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ Real.exp (‖v - c‖ ^ 2) :=
              Real.sum_le_exp_of_nonneg (sq_nonneg _) N
          _ ≤ B := Real.exp_le_exp.mpr hvc2
      · filter_upwards with v
        have hhas : HasSum (fun n : ℕ => (-‖v - c‖ ^ 2) ^ n / (Nat.factorial n : ℝ))
            (Real.exp (-‖v - c‖ ^ 2)) := by
          rw [Real.exp_eq_exp_ℝ]
          exact NormedSpace.expSeries_div_hasSum_exp (-‖v - c‖ ^ 2)
        exact hhas.tendsto_sum_nat
    have h1 := hexp_int ν₁ hν₁
    have h2 := hexp_int ν₂ hν₂
    have heq_seq : (fun N : ℕ => ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ∫ v, ‖v - c‖ ^ (2 * k) ∂ν₁) =
        (fun N : ℕ => ∑ k ∈ Finset.range N,
          ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ∫ v, ‖v - c‖ ^ (2 * k) ∂ν₂) := by
      funext N
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_eq_zero.mp (hall k c)]
    rw [heq_seq] at h1
    exact tendsto_nhds_unique h1 h2
  -- Step 3: Multiply by exp(‖c‖²) to get ∫ exp(2 ⟪v, c⟫) exp(-‖v‖²) dν₁ = ... and apply Stone-Weierstrass!
  have hexp_eq : ∀ c : Vec3,
      ∫ v, Real.exp (2 * inner ℝ v c) * Real.exp (-‖v‖ ^ 2) ∂ν₁ =
      ∫ v, Real.exp (2 * inner ℝ v c) * Real.exp (-‖v‖ ^ 2) ∂ν₂ := by
    intro c
    have hpt : ∀ v : Vec3, Real.exp (2 * inner ℝ v c) * Real.exp (-‖v‖ ^ 2) =
        Real.exp (‖c‖ ^ 2) * Real.exp (-‖v - c‖ ^ 2) := by
      intro v
      rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
      congr 1; ring
    simp_rw [hpt, integral_const_mul, hgauss c]
  -- Subalgebra generated by {v ↦ exp(2 ⟪v, c⟫)} on K = closedBall 0 V
  let K : Set Vec3 := Metric.closedBall (0 : Vec3) V
  have hK_compact : IsCompact K := isCompact_closedBall 0 V
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let expMap : Vec3 → C(K, ℝ) := fun c =>
    ⟨fun v => Real.exp (2 * inner ℝ v.1 c),
      Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.inner continuous_const))⟩
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ (Set.range expMap)
  have hA_sep : A.SeparatesPoints := by
    intro v₁ v₂ hne
    refine ⟨expMap (v₁.1 - v₂.1), ⟨expMap (v₁.1 - v₂.1),
      Algebra.subset_adjoin (Set.mem_range_self (v₁.1 - v₂.1)), rfl⟩, ?_⟩
    intro heq
    have h1 := Real.exp_injective heq
    have h2 : inner ℝ (v₁.1 - v₂.1) (v₁.1 - v₂.1) = 0 := by
      rw [inner_sub_left]; linarith
    have h3 : v₁.1 - v₂.1 = 0 := inner_self_eq_zero.mp h2
    exact hne (Subtype.ext (sub_eq_zero.mp h3))
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  -- Every f ∈ A satisfies ∫ f * exp(-‖v‖²) dν₁ = ∫ f * exp(-‖v‖²) dν₂
  -- Because expMap c₁ * expMap c₂ = expMap (c₁ + c₂), the ℝ-linear span of Set.range expMap IS a subalgebra!
  let S : Subalgebra ℝ C(K, ℝ) :=
    { carrier := Submodule.span ℝ (Set.range expMap)
      mul_mem' := by
        intro x y hx hy
        induction hx using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨c₁, rfl⟩ := hu
          induction hy using Submodule.span_induction with
          | mem w hw =>
            obtain ⟨c₂, rfl⟩ := hw
            have hmul : expMap c₁ * expMap c₂ = expMap (c₁ + c₂) := by
              ext v; simp only [ContinuousMap.mul_apply, expMap, ContinuousMap.coe_mk, ← Real.exp_add,
                inner_add_right, mul_add]
            rw [hmul]
            exact Submodule.subset_span ⟨c₁ + c₂, rfl⟩
          | zero => simp
          | add w₁ w₂ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
          | smul r w _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
        | zero => simp
        | add u₁ u₂ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
        | smul r u _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
      one_mem' := by
        have h1 : (1 : C(K, ℝ)) = expMap 0 := by ext v; simp [expMap]
        rw [h1]
        exact Submodule.subset_span ⟨0, rfl⟩
      add_mem' := fun hx hy => Submodule.add_mem _ hx hy
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun r => by
        have h1 : algebraMap ℝ C(K, ℝ) r = r • expMap 0 := by ext v; simp [expMap]
        rw [h1]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩) }
  have hA_le_S : A ≤ S := Algebra.adjoin_le fun _ hx => Submodule.subset_span hx
  have hS_dense : S.topologicalClosure = ⊤ :=
    top_unique (hA_dense ▸ Subalgebra.topologicalClosure_mono hA_le_S)
  have hS_eq : ∀ f ∈ S,
      ∫ v, (if h : v ∈ K then f ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₁ =
      ∫ v, (if h : v ∈ K then f ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₂ := by
    have hint_g : ∀ (m : Measure Vec3) [IsFiniteMeasure m], ∀ g : C(K, ℝ),
        Integrable (fun v => if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) m := by
      intro m _ g
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
      refine Integrable.mono' (integrable_const (max 0 M)) ?_ ?_
      · have hmeas : Measurable (fun v : Vec3 => if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) :=
          Measurable.dite (g.continuous.measurable.mul
            ((Real.continuous_exp.comp ((continuous_norm.pow 2).neg)).measurable.comp continuous_subtype_val.measurable))
            measurable_const Metric.isClosed_closedBall.measurableSet
        exact hmeas.aestronglyMeasurable
      · filter_upwards with v
        split_ifs with hv
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |g ⟨v, hv⟩| * Real.exp (-‖v‖ ^ 2)
              ≤ |g ⟨v, hv⟩| * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖])) (abs_nonneg _)
            _ = ‖g ⟨v, hv⟩‖ := by rw [mul_one, Real.norm_eq_abs]
            _ ≤ max 0 M := le_trans (hM ⟨v, hv⟩ (Set.mem_univ _)) (le_max_right 0 M)
        · simp
    intro f hf
    induction hf using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨c, rfl⟩ := hu
      have hcongr : ∀ (m : Measure Vec3), m Kᶜ = 0 →
          ∫ v, (if h : v ∈ K then expMap c ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂m =
          ∫ v, Real.exp (2 * inner ℝ v c) * Real.exp (-‖v‖ ^ 2) ∂m := by
        intro m hm
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.mpr hm] with v hv
        simp [expMap, hv]
      rw [hcongr ν₁ hν₁, hcongr ν₂ hν₂, hexp_eq c]
    | zero => simp
    | add u₁ u₂ _ _ ih1 ih2 =>
      have hadd : (fun v => if h : v ∈ K then (u₁ + u₂) ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) =
          fun v => (if h : v ∈ K then u₁ ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) +
            (if h : v ∈ K then u₂ ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) := by
        funext v; split_ifs <;> simp [add_mul]
      rw [hadd, integral_add (hint_g ν₁ u₁) (hint_g ν₁ u₂),
        integral_add (hint_g ν₂ u₁) (hint_g ν₂ u₂), ih1, ih2]
    | smul r u _ ih =>
      have hsmul : (fun v => if h : v ∈ K then (r • u) ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) =
          fun v => r * (if h : v ∈ K then u ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) := by
        funext v; split_ifs <;> simp [mul_assoc]
      rw [hsmul, integral_const_mul, integral_const_mul, ih]
  -- Extend from dense subalgebra S to all C(K, ℝ), then apply to f(v) * exp(‖v‖²)
  refine measure_eq_of_integral_eq_continuous hK_compact hν₁ hν₂ fun f => ?_
  let g : C(K, ℝ) :=
    ⟨fun v => f v * Real.exp (‖v.1‖ ^ 2),
      f.continuous.mul (Real.continuous_exp.comp (continuous_subtype_val.norm.pow 2))⟩
  have hrewrite : ∀ (m : Measure Vec3),
      ∫ v, (if h : v ∈ K then f ⟨v, h⟩ else 0) ∂m =
      ∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂m := by
    intro m; congr 1; funext v; split_ifs with hv
    · simp only [g, ContinuousMap.coe_mk, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · rfl
  rw [hrewrite ν₁, hrewrite ν₂]
  have happrox : ∀ ε > 0,
      |∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₁ -
       ∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₂| ≤ ε := by
    intro ε hε
    set C := (ν₁ Set.univ).toReal + (ν₂ Set.univ).toReal + 1
    have hC_pos : 0 < C := by positivity
    have hg_cl : g ∈ closure (S : Set C(K, ℝ)) := by
      have : g ∈ S.topologicalClosure := by rw [hS_dense]; trivial
      exact this
    obtain ⟨u, huS, hu_dist⟩ := Metric.mem_closure_iff.mp hg_cl (ε / C) (div_pos hε hC_pos)
    have hdiff_m : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
        |∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂m -
         ∫ v, (if h : v ∈ K then u ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂m| ≤
        (ε / C) * (m Set.univ).toReal := by
      intro m _
      have hint_fn : ∀ w : C(K, ℝ),
          Integrable (fun v => if h : v ∈ K then w ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) m := by
        intro w
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn w.continuous.continuousOn
        refine Integrable.mono' (integrable_const (max 0 M)) ?_ ?_
        · exact (Measurable.dite
            (w.continuous.measurable.mul
              ((Real.continuous_exp.comp ((continuous_norm.pow 2).neg)).measurable.comp continuous_subtype_val.measurable))
            measurable_const Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable
        · filter_upwards with v
          split_ifs with hv
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            calc |w ⟨v, hv⟩| * Real.exp (-‖v‖ ^ 2) ≤ |w ⟨v, hv⟩| * 1 :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖])) (abs_nonneg _)
              _ ≤ max 0 M := by rw [mul_one]; exact le_trans (hM ⟨v, hv⟩ (Set.mem_univ _)) (le_max_right 0 M)
          · simp
      rw [← integral_sub (hint_fn g) (hint_fn u)]
      calc |∫ v, ((if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) -
              (if h : v ∈ K then u ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0)) ∂m|
          ≤ ∫ v, |(if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) -
              (if h : v ∈ K then u ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0)| ∂m :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _, (ε / C) ∂m := by
            refine integral_mono ((hint_fn g).sub (hint_fn u)).abs (integrable_const _) fun v => ?_
            split_ifs with hv
            · rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hgu : |g ⟨v, hv⟩ - u ⟨v, hv⟩| ≤ ε / C := by
                have h1 := ContinuousMap.norm_coe_le_norm (g - u) ⟨v, hv⟩
                rw [dist_eq_norm] at hu_dist
                simpa [Real.norm_eq_abs] using le_of_lt (lt_of_le_of_lt h1 hu_dist)
              calc |g ⟨v, hv⟩ - u ⟨v, hv⟩| * Real.exp (-‖v‖ ^ 2)
                  ≤ (ε / C) * 1 := mul_le_mul hgu
                    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖]))
                    (le_of_lt (Real.exp_pos _)) (div_nonneg (le_of_lt hε) (le_of_lt hC_pos))
                _ = ε / C := mul_one _
            · simp; exact div_nonneg (le_of_lt hε) (le_of_lt hC_pos)
        _ = (ε / C) * (m Set.univ).toReal := by simp [integral_const, Measure.real_def, mul_comm]
    have h1 := hdiff_m ν₁
    have h2 := hdiff_m ν₂
    have hrew : ∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₁ -
        ∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₂ =
        (∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₁ -
         ∫ v, (if h : v ∈ K then u ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₁) -
        (∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₂ -
         ∫ v, (if h : v ∈ K then u ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₂) := by
      rw [hS_eq u huS]; ring
    have htri : |∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₁ -
        ∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₂| ≤
        (ε / C) * ((ν₁ Set.univ).toReal + (ν₂ Set.univ).toReal) := by
      rw [hrew]
      linarith [abs_sub (∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₁ -
          ∫ v, (if h : v ∈ K then u ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₁)
        (∫ v, (if h : v ∈ K then g ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₂ -
          ∫ v, (if h : v ∈ K then u ⟨v, h⟩ * Real.exp (-‖v‖ ^ 2) else 0) ∂ν₂)]
    have hbound : (ε / C) * ((ν₁ Set.univ).toReal + (ν₂ Set.univ).toReal) ≤ ε := by
      calc (ε / C) * ((ν₁ Set.univ).toReal + (ν₂ Set.univ).toReal)
          ≤ (ε / C) * C := mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) (div_nonneg (le_of_lt hε) (le_of_lt hC_pos))
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hC_pos)
    linarith
  by_contra hne
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith [happrox _ (half_pos hpos)]

/-! ## 5. Full-Torus Uniqueness, Finite Mixture Decomposition, and Theorem 1 -/

lemma fullTorus_isBivariateTrigUniquenessSet : IsBivariateTrigUniquenessSet Set.univ := by
  intro N c hzero p hp
  have horth : ∀ n : ℤ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
        if n = 0 then (2 * Real.pi : ℂ) else 0 := by
    intro n
    split_ifs with hn
    · subst hn; simp
    · have hne : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
      have hprim : ∀ θ : ℝ, HasDerivAt (fun x : ℝ =>
          Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) / (Complex.I * (n : ℂ)))
          (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) θ := by
        intro θ
        have h1 : HasDerivAt (fun x : ℝ => Complex.I * (n : ℂ) * (x : ℂ)) (Complex.I * (n : ℂ)) θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (n : ℂ))
        have h2 := (h1.cexp).div_const (Complex.I * (n : ℂ))
        convert h2 using 1
        field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hprim θ)
        (by
          exact (Continuous.intervalIntegrable
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) _ _))]
      have hper : Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        have hrew : Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
      rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
  let S := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  have h1 : ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ δ in (0 : ℝ)..(2 * Real.pi),
      (∑ q ∈ S, c q * Complex.exp (Complex.I * ((q.1 : ℂ) * (α : ℂ) + (q.2 : ℂ) * (δ : ℂ)))) *
      Complex.exp (-Complex.I * ((p.1 : ℂ) * (α : ℂ) + (p.2 : ℂ) * (δ : ℂ))) = 0 := by
    have hfn : ∀ α δ : ℝ,
        (∑ q ∈ S, c q * Complex.exp (Complex.I * ((q.1 : ℂ) * (α : ℂ) + (q.2 : ℂ) * (δ : ℂ)))) *
        Complex.exp (-Complex.I * ((p.1 : ℂ) * (α : ℂ) + (p.2 : ℂ) * (δ : ℂ))) = 0 := by
      intro α δ
      rw [hzero (α, δ) (Set.mem_univ _), zero_mul]
    simp_rw [hfn]
    simp
  have h2 : ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ δ in (0 : ℝ)..(2 * Real.pi),
      (∑ q ∈ S, c q * Complex.exp (Complex.I * ((q.1 : ℂ) * (α : ℂ) + (q.2 : ℂ) * (δ : ℂ)))) *
      Complex.exp (-Complex.I * ((p.1 : ℂ) * (α : ℂ) + (p.2 : ℂ) * (δ : ℂ))) =
      c p * ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)) := by
    have hsplit : ∀ α δ : ℝ,
        (∑ q ∈ S, c q * Complex.exp (Complex.I * ((q.1 : ℂ) * (α : ℂ) + (q.2 : ℂ) * (δ : ℂ)))) *
        Complex.exp (-Complex.I * ((p.1 : ℂ) * (α : ℂ) + (p.2 : ℂ) * (δ : ℂ))) =
        ∑ q ∈ S, (c q * Complex.exp (Complex.I * (((q.1 - p.1 : ℤ) : ℂ) * (α : ℂ)))) *
          Complex.exp (Complex.I * (((q.2 - p.2 : ℤ) : ℂ) * (δ : ℂ))) := by
      intro α δ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hsplit]
    have hint_δ : ∀ α : ℝ, ∀ q ∈ S, IntervalIntegrable
        (fun δ : ℝ => (c q * Complex.exp (Complex.I * (((q.1 - p.1 : ℤ) : ℂ) * (α : ℂ)))) *
          Complex.exp (Complex.I * (((q.2 - p.2 : ℤ) : ℂ) * (δ : ℂ)))) volume 0 (2 * Real.pi) :=
      fun α q _ => Continuous.intervalIntegrable
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))) _ _
    simp_rw [intervalIntegral.integral_finsetSum (fun q hq => hint_δ _ q hq),
      intervalIntegral.integral_const_mul]
    have hrew_δ : ∀ q : ℤ × ℤ,
        ∫ δ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (((q.2 - p.2 : ℤ) : ℂ) * (δ : ℂ))) =
        if q.2 = p.2 then (2 * Real.pi : ℂ) else 0 := by
      intro q
      simpa [mul_assoc, sub_eq_zero] using horth (q.2 - p.2)
    simp_rw [hrew_δ]
    have hint_α : ∀ q ∈ S, IntervalIntegrable
        (fun α : ℝ => c q * Complex.exp (Complex.I * (((q.1 - p.1 : ℤ) : ℂ) * (α : ℂ))) *
          if q.2 = p.2 then (2 * Real.pi : ℂ) else 0) volume 0 (2 * Real.pi) :=
      fun q _ => Continuous.intervalIntegrable
        ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))).mul continuous_const) _ _
    rw [intervalIntegral.integral_finsetSum hint_α]
    have hterm_α : ∀ q ∈ S,
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          c q * Complex.exp (Complex.I * (((q.1 - p.1 : ℤ) : ℂ) * (α : ℂ))) *
            (if q.2 = p.2 then (2 * Real.pi : ℂ) else 0) =
        if q = p then c p * ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)) else 0 := by
      intro q _
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      have hα : ∫ α in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((q.1 - p.1 : ℤ) : ℂ) * (α : ℂ))) =
          if q.1 = p.1 then (2 * Real.pi : ℂ) else 0 := by
        simpa [mul_assoc, sub_eq_zero] using horth (q.1 - p.1)
      rw [hα]
      by_cases hq : q = p
      · subst hq; simp [mul_assoc]
      · have hor : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
          by_contra h; push Not at h; exact hq (Prod.ext h.1 h.2)
        rcases hor with h1' | h2'
        · simp [hq, h1']
        · simp [hq, h2']
    rw [Finset.sum_congr rfl hterm_α, Finset.sum_ite_eq' S p]
    dsimp only [S]
    simp only [hp, ↓reduceIte]
  rw [h2] at h1
  have hpi : ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)) ≠ 0 := by
    have h0 : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    exact mul_ne_zero h0 h0
  exact (mul_eq_zero.mp h1).resolve_right hpi

lemma finiteMixture_isCompactJoint {lamMin lamMax V : ℝ} {K : ℕ}
    {lam : Fin K → ℝ} {vel : Fin K → Measure Vec3}
    (hspec : IsFiniteMixtureSpec lamMin lamMax V lam vel) :
    IsCompactJointMeasure lamMin lamMax V (finiteMixture lam vel) where
  isFinite := by
    unfold finiteMixture
    have : ∀ j : Fin K, IsFiniteMeasure ((Measure.dirac (lam j)).prod (vel j)) :=
      fun j => @Measure.prod.instIsFiniteMeasure _ _ _ _ (Measure.dirac (lam j)) (vel j) inferInstance (hspec.isFinite j)
    infer_instance
  support_subset := by
    unfold finiteMixture
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : IsFiniteMeasure (vel j) := hspec.isFinite j
    have hsub : (Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V)ᶜ ⊆
        ({lam j}ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.closedBall (0 : Vec3) V)ᶜ) := by
      intro p hp
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
      rcases hp with h1 | h2
      · exact Or.inl ⟨fun h => h1 (by
            have hp1 : p.1 = lam j := by simpa using h
            rw [hp1]; exact hspec.mem_Icc j), trivial⟩
      · exact Or.inr ⟨trivial, h2⟩
    refine le_antisymm ?_ bot_le
    calc ((Measure.dirac (lam j)).prod (vel j)) (Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V)ᶜ
        ≤ ((Measure.dirac (lam j)).prod (vel j)) (({lam j}ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.closedBall (0 : Vec3) V)ᶜ)) :=
          measure_mono hsub
      _ ≤ ((Measure.dirac (lam j)).prod (vel j)) ({lam j}ᶜ ×ˢ Set.univ) +
          ((Measure.dirac (lam j)).prod (vel j)) (Set.univ ×ˢ (Metric.closedBall (0 : Vec3) V)ᶜ) :=
          measure_union_le _ _
      _ = 0 := by
          rw [Measure.prod_prod, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _).compl,
            hspec.support_vel j]
          simp

lemma finiteMixture_eq_spec {lamMin lamMax V : ℝ} {K₁ K₂ : ℕ}
    {lam₁ : Fin K₁ → ℝ} {vel₁ : Fin K₁ → Measure Vec3}
    {lam₂ : Fin K₂ → ℝ} {vel₂ : Fin K₂ → Measure Vec3}
    (h1 : IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁)
    (h2 : IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂)
    (heq : finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂) :
    ∃ hK : K₁ = K₂, ∀ j : Fin K₁,
      lam₁ j = lam₂ (j.cast hK) ∧ vel₁ j = vel₂ (j.cast hK) := by
  have hslice : ∀ (K : ℕ) (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3),
      IsFiniteMixtureSpec lamMin lamMax V lam vel →
      ∀ (x : ℝ) (A : Set Vec3), MeasurableSet A →
      (finiteMixture lam vel) ({x} ×ˢ A) =
        ∑ j : Fin K, if lam j = x then vel j A else 0 := by
    intro K lam vel hspec x A hA
    unfold finiteMixture
    rw [Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : IsFiniteMeasure (vel j) := hspec.isFinite j
    rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases hj : lam j = x
    · simp [hj]
    · simp [hj, Set.indicator_of_notMem]
  have hvel_at : ∀ (K : ℕ) (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3),
      IsFiniteMixtureSpec lamMin lamMax V lam vel →
      ∀ (j : Fin K) (A : Set Vec3), MeasurableSet A →
      (finiteMixture lam vel) ({lam j} ×ˢ A) = vel j A := by
    intro K lam vel hspec j A hA
    rw [hslice K lam vel hspec (lam j) A hA, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : lam i ≠ lam j := fun h => hij (hspec.strictMono.injective h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hrange : Set.range lam₁ = Set.range lam₂ := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      have hne : (finiteMixture lam₁ vel₁) ({lam₁ j} ×ˢ Set.univ) ≠ 0 := by
        rw [hvel_at K₁ lam₁ vel₁ h1 j Set.univ MeasurableSet.univ]; exact h1.nonzero j
      rw [heq, hslice K₂ lam₂ vel₂ h2 (lam₁ j) Set.univ MeasurableSet.univ] at hne
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      by_cases hli : lam₂ i = lam₁ j
      · exact ⟨i, hli⟩
      · simp [hli] at hi
    · rintro ⟨i, rfl⟩
      have hne : (finiteMixture lam₂ vel₂) ({lam₂ i} ×ˢ Set.univ) ≠ 0 := by
        rw [hvel_at K₂ lam₂ vel₂ h2 i Set.univ MeasurableSet.univ]; exact h2.nonzero i
      rw [← heq, hslice K₁ lam₁ vel₁ h1 (lam₂ i) Set.univ MeasurableSet.univ] at hne
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      by_cases hlj : lam₁ j = lam₂ i
      · exact ⟨j, hlj⟩
      · simp [hlj] at hj
  -- Order-preserving bijection between Fin K₁ and Fin K₂ via equal ranges of StrictMono maps
  have hcard : Fintype.card (Fin K₁) = Fintype.card (Fin K₂) := by
    have h1' : (Finset.univ.image lam₁).card = K₁ := by
      rw [Finset.card_image_of_injective _ h1.strictMono.injective, Finset.card_univ, Fintype.card_fin]
    have h2' : (Finset.univ.image lam₂).card = K₂ := by
      rw [Finset.card_image_of_injective _ h2.strictMono.injective, Finset.card_univ, Fintype.card_fin]
    have himg : Finset.univ.image lam₁ = Finset.univ.image lam₂ := by
      ext x; simpa [Finset.mem_image] using Set.ext_iff.mp hrange x
    simp only [Fintype.card_fin]
    rw [← h1', himg, h2']
  have hK : K₁ = K₂ := by simpa using hcard
  subst hK
  refine ⟨rfl, ?_⟩
  have hlam_eq : lam₁ = lam₂ := by
    have himg : Finset.univ.image lam₁ = Finset.univ.image lam₂ := by
      ext x; simpa [Finset.mem_image] using Set.ext_iff.mp hrange x
    have hmono : ∀ n : ℕ, ∀ (i : Fin K₁), i.1 = n → lam₁ i = lam₂ i := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi
        have hlt_lt : ∀ (j : Fin K₁), j < i → lam₁ j = lam₂ j := fun j hj =>
          ih j.1 (by omega) j rfl
        have h1_in : lam₁ i ∈ Set.range lam₂ := hrange ▸ ⟨i, rfl⟩
        have h2_in : lam₂ i ∈ Set.range lam₁ := hrange.symm ▸ ⟨i, rfl⟩
        obtain ⟨j2, hj2⟩ := h1_in
        obtain ⟨j1, hj1⟩ := h2_in
        have hj2_ge : i ≤ j2 := by
          by_contra hlt; push Not at hlt
          have := hlt_lt j2 hlt
          rw [hj2] at this
          exact ne_of_lt hlt (h1.strictMono.injective this)
        have hj1_ge : i ≤ j1 := by
          by_contra hlt; push Not at hlt
          have := hlt_lt j1 hlt
          rw [hj1] at this
          exact ne_of_lt hlt (h2.strictMono.injective this.symm)
        have hle1 : lam₂ i ≤ lam₁ i := hj2 ▸ h2.strictMono.monotone hj2_ge
        have hle2 : lam₁ i ≤ lam₂ i := hj1 ▸ h1.strictMono.monotone hj1_ge
        exact le_antisymm hle2 hle1
    funext i; exact hmono i.1 i rfl
  intro j
  refine ⟨congr_fun hlam_eq j, ?_⟩
  ext A hA
  simp only [Fin.cast_refl, id_eq]
  rw [← hvel_at K₁ lam₁ vel₁ h1 j A hA, heq, hlam_eq, hvel_at K₁ lam₂ vel₂ h2 j A hA]

/-- Helper: Theorem 1(1) mass-marginal recovery on any bivariate trig uniqueness set. -/
lemma thm1_part1 (cfg : TwoCycleConfig) (lamMin lamMax V U : ℝ) (S : Set (ℝ × ℝ))
    (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hS : IsBivariateTrigUniquenessSet S)
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hB₁ : IntegrableOn B₁ (Set.Icc 0 U) volume)
    (hB₂ : IntegrableOn B₂ (Set.Icc 0 U) volume)
    (hspec : ∀ αδ ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioc 0 U)),
      recoilSpectrum B₁ ρ₁ E (twoCycleVel cfg αδ.1 αδ.2) =
      recoilSpectrum B₂ ρ₂ E (twoCycleVel cfg αδ.1 αδ.2)) :
    ρ₁.map Prod.fst = ρ₂.map Prod.fst := by
  have : IsFiniteMeasure ρ₁ := hρ₁.isFinite
  have : IsFiniteMeasure ρ₂ := hρ₂.isFinite
  have hU0 : 0 ≤ U := by
    have : 0 < lamMax := lt_trans hlamMin hlam
    have : 0 < cfg.a := cfg.ha; have : 0 < cfg.b := cfg.hb
    have : 0 ≤ lamMax * (V + cfg.a + cfg.b) ^ 2 := by positivity
    linarith
  have hm1_supp : (ρ₁.map Prod.fst) (Set.Icc lamMin lamMax)ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst measurableSet_Icc.compl]
    exact measure_mono_null (fun p hp => by
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or]; exact Or.inl hp) hρ₁.support_subset
  have hm2_supp : (ρ₂.map Prod.fst) (Set.Icc lamMin lamMax)ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst measurableSet_Icc.compl]
    exact measure_mono_null (fun p hp => by
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or]; exact Or.inl hp) hρ₂.support_subset
  refine measure_eq_of_moments_eq_Icc hlamMin hlam hm1_supp hm2_supp fun k hk => ?_
  have hmom_eq : ∀ αδ ∈ S,
      ((recoilMoment U k B₁ + ∫ p, (p.1 * ‖p.2 - twoCycleVel cfg αδ.1 αδ.2‖ ^ 2) ^ k ∂ρ₁ : ℝ) : ℂ) -
      ((recoilMoment U k B₂ + ∫ p, (p.1 * ‖p.2 - twoCycleVel cfg αδ.1 αδ.2‖ ^ 2) ^ k ∂ρ₂ : ℝ) : ℂ) = 0 := by
    intro αδ hαδ
    have hUc : lamMax * (V + ‖twoCycleVel cfg αδ.1 αδ.2‖) ^ 2 ≤ U := by
      have hle : V + ‖twoCycleVel cfg αδ.1 αδ.2‖ ≤ V + cfg.a + cfg.b := by
        linarith [twoCycleVel_norm_le cfg αδ.1 αδ.2]
      have hsq : (V + ‖twoCycleVel cfg αδ.1 αδ.2‖) ^ 2 ≤ (V + cfg.a + cfg.b) ^ 2 := by
        nlinarith [norm_nonneg (twoCycleVel cfg αδ.1 αδ.2)]
      calc lamMax * (V + ‖twoCycleVel cfg αδ.1 αδ.2‖) ^ 2
          ≤ lamMax * (V + cfg.a + cfg.b) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (le_of_lt (lt_trans hlamMin hlam))
        _ ≤ U := hU
    rw [← recoilMoment_eq lamMin lamMax V U ρ₁ B₁ _ k hlamMin hlam hV hk hUc hρ₁ hB₁,
      ← recoilMoment_eq lamMin lamMax V U ρ₂ B₂ _ k hlamMin hlam hV hk hUc hρ₂ hB₂]
    have hQ : recoilMoment U k (fun E => recoilSpectrum B₁ ρ₁ E (twoCycleVel cfg αδ.1 αδ.2)) =
        recoilMoment U k (fun E => recoilSpectrum B₂ ρ₂ E (twoCycleVel cfg αδ.1 αδ.2)) := by
      unfold recoilMoment
      rw [intervalIntegral.integral_of_le hU0, intervalIntegral.integral_of_le hU0]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hspec αδ hαδ] with E hE
      rw [hE]
    rw [hQ, sub_self]
  let coeff : ℤ × ℤ → ℂ := fun m =>
    (if m = (0, 0) then ((recoilMoment U k B₁ - recoilMoment U k B₂ : ℝ) : ℂ) else 0) +
    ((∫ p, (p.1 : ℂ) ^ k * powDeficitCoeff cfg (-1) k p.2 ((k - m.1).toNat, (k + m.2).toNat) ∂ρ₁) -
     (∫ p, (p.1 : ℂ) ^ k * powDeficitCoeff cfg (-1) k p.2 ((k - m.1).toNat, (k + m.2).toNat) ∂ρ₂))
  have htrig0 : ∀ αδ ∈ S,
      ∑ m ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k,
        coeff m * Complex.exp (Complex.I * ((m.1 : ℂ) * (αδ.1 : ℂ) + (m.2 : ℂ) * (αδ.2 : ℂ))) = 0 := by
    intro αδ hαδ
    have h1 := moment_trig_expand cfg (-1) (Or.inl rfl) ρ₁ hρ₁ k αδ.1 αδ.2
    have h2 := moment_trig_expand cfg (-1) (Or.inl rfl) ρ₂ hρ₂ k αδ.1 αδ.2
    have h00 : ((0 : ℤ), (0 : ℤ)) ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k := by
      simp only [Finset.mem_product, Finset.mem_Icc]; omega
    have hsum_split :
        ∑ m ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k,
          coeff m * Complex.exp (Complex.I * ((m.1 : ℂ) * (αδ.1 : ℂ) + (m.2 : ℂ) * (αδ.2 : ℂ))) =
        ((recoilMoment U k B₁ - recoilMoment U k B₂ : ℝ) : ℂ) +
        (((∫ p, (p.1 * ‖p.2 - twoCycleVel cfg αδ.1 αδ.2‖ ^ 2) ^ k ∂ρ₁ : ℝ) : ℂ) -
         ((∫ p, (p.1 * ‖p.2 - twoCycleVel cfg αδ.1 αδ.2‖ ^ 2) ^ k ∂ρ₂ : ℝ) : ℂ)) := by
      simp_rw [coeff, add_mul, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single (0, 0)]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact absurd h00 h
      · rw [h1, h2]
        congr 1 <;> (refine Finset.sum_congr rfl fun m _ => ?_; ring_nf)
    rw [hsum_split]
    have hm := hmom_eq αδ hαδ
    push_cast at hm ⊢
    linear_combination hm
  have htop := hS k coeff htrig0 ((k : ℤ), -(k : ℤ)) (by
    simp only [Finset.mem_product, Finset.mem_Icc]; omega)
  have hne00 : ((k : ℤ), -(k : ℤ)) ≠ (0, 0) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  simp only [coeff, hne00, ↓reduceIte, zero_add, sub_self, Int.toNat_zero,
    add_neg_cancel, powDeficitCoeff_zero_zero] at htop
  have hpull : ∀ (ρ : Measure (ℝ × Vec3)) [IsFiniteMeasure ρ],
      ∫ p, (p.1 : ℂ) ^ k * (channelCoeff cfg (-1) : ℂ) ^ k ∂ρ =
      (channelCoeff cfg (-1) : ℂ) ^ k * ((∫ x, x ^ k ∂(ρ.map Prod.fst) : ℝ) : ℂ) := by
    intro ρ _
    rw [integral_map measurable_fst.aemeasurable (continuous_pow k).aestronglyMeasurable,
      ofReal_integral, ← integral_const_mul]
    congr 1; funext p; push_cast; ring
  rw [hpull ρ₁, hpull ρ₂, ← mul_sub] at htop
  have hCne : (channelCoeff cfg (-1) : ℂ) ^ k ≠ 0 :=
    pow_ne_zero k (Complex.ofReal_ne_zero.mpr (ne_of_gt (channelCoeff_pos cfg (-1))))
  have hsub0 := (mul_eq_zero.mp htop).resolve_left hCne
  exact Complex.ofReal_injective (sub_eq_zero.mp hsub0)

/-- Helper: Theorem 1(2) finite-mixture full identifiability on any bivariate trig uniqueness set. -/
lemma thm1_part2 (cfg : TwoCycleConfig) (lamMin lamMax V U : ℝ) (S : Set (ℝ × ℝ))
    (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
    (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3) (B₁ B₂ : ℝ → ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hS : IsBivariateTrigUniquenessSet S)
    (h1 : IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁)
    (h2 : IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂)
    (hB₁ : IntegrableOn B₁ (Set.Icc 0 U) volume)
    (hB₂ : IntegrableOn B₂ (Set.Icc 0 U) volume)
    (hspec : ∀ αδ ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioc 0 U)),
      recoilSpectrum B₁ (finiteMixture lam₁ vel₁) E (twoCycleVel cfg αδ.1 αδ.2) =
      recoilSpectrum B₂ (finiteMixture lam₂ vel₂) E (twoCycleVel cfg αδ.1 αδ.2)) :
    finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂ ∧
    (∃ hK : K₁ = K₂, ∀ j : Fin K₁,
      lam₁ j = lam₂ (j.cast hK) ∧ vel₁ j = vel₂ (j.cast hK)) ∧
    B₁ =ᵐ[volume.restrict (Set.Ioc 0 U)] B₂ := by
  have hρ₁ := finiteMixture_isCompactJoint h1
  have hρ₂ := finiteMixture_isCompactJoint h2
  have hU0 : 0 ≤ U := by
    have : 0 < lamMax := lt_trans hlamMin hlam
    have : 0 < cfg.a := cfg.ha; have : 0 < cfg.b := cfg.hb
    have : 0 ≤ lamMax * (V + cfg.a + cfg.b) ^ 2 := by positivity
    linarith
  -- Step 1: Equal mass marginals give K₁ = K₂ and lam₁ = lam₂!
  have hmarg := thm1_part1 cfg lamMin lamMax V U S _ _ B₁ B₂ hlamMin hlam hV hU hS hρ₁ hρ₂ hB₁ hB₂ hspec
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
  -- Step 2: Fixed-deficit peeling recovers D_{j, p, q'}(k) for all j, p, q', k
  have hvel_eq : ∀ j : Fin K₁, vel₁ j = vel₂ j := by
    have hdef_eq : ∀ (p q' : ℕ) (j : Fin K₁) (k : ℕ),
        ∫ v, powDeficitCoeff cfg (-1) k v (p, q') ∂(vel₁ j) =
        ∫ v, powDeficitCoeff cfg (-1) k v (p, q') ∂(vel₂ j) := by
      intro p q'
      let Dpoly : Fin K₁ → Polynomial ℂ := fun j =>
        ∑ ℓ ∈ Finset.range (p + q' + 1),
          Polynomial.C (((Nat.factorial ℓ : ℂ)⁻¹) *
            ((∫ v, v0PowCoeff cfg (-1) v ℓ (p, q') ∂(vel₁ j)) -
             (∫ v, v0PowCoeff cfg (-1) v ℓ (p, q') ∂(vel₂ j)))) *
          fallingPoly ℂ ℓ
      have hD_eval : ∀ (j : Fin K₁) (k : ℕ),
          (channelCoeff cfg (-1) : ℂ) ^ k * (Dpoly j).eval (k : ℂ) =
            (∫ v, powDeficitCoeff cfg (-1) k v (p, q') ∂(vel₁ j)) -
            (∫ v, powDeficitCoeff cfg (-1) k v (p, q') ∂(vel₂ j)) := by
        intro j k
        have : IsFiniteMeasure (vel₁ j) := h1.isFinite j
        have : IsFiniteMeasure (vel₂ j) := h2.isFinite j
        have hint : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
            m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 → ∀ ℓ,
            Integrable (fun v => v0PowCoeff cfg (-1) v ℓ (p, q')) m := by
          intro m _ hm ℓ
          obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn
            (v0PowCoeff_continuous cfg (-1) ℓ (p, q')).continuousOn
          refine Integrable.mono' (integrable_const M)
            (v0PowCoeff_continuous cfg (-1) ℓ (p, q')).aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hm] with v hv
          exact hM v hv
        have hexp : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
            m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
            ∫ v, powDeficitCoeff cfg (-1) k v (p, q') ∂m =
            (channelCoeff cfg (-1) : ℂ) ^ k *
              ∑ ℓ ∈ Finset.range (p + q' + 1),
                ((Nat.choose k ℓ : ℕ) : ℂ) * ∫ v, v0PowCoeff cfg (-1) v ℓ (p, q') ∂m := by
          intro m _ hm
          unfold powDeficitCoeff
          rw [integral_const_mul, integral_finsetSum _ fun ℓ _ => (hint m hm ℓ).const_mul _]
          congr 1; refine Finset.sum_congr rfl fun ℓ _ => integral_const_mul _ _
        rw [hexp (vel₁ j) (h1.support_vel j), hexp (vel₂ j) (h2.support_vel j), ← mul_sub,
          ← Finset.sum_sub_distrib]
        congr 1
        simp only [Dpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [choose_eq_fallingPoly_div ℓ k]
        ring
      have hpeel : ∀ k ≥ max p q' + 1,
          ∑ j : Fin K₁, (lam₁ j : ℂ) ^ k * (Dpoly j).eval (k : ℂ) = 0 := by
        intro k hk
        have hk1 : 1 ≤ k := by omega
        have hCne : (channelCoeff cfg (-1) : ℂ) ^ k ≠ 0 :=
          pow_ne_zero k (Complex.ofReal_ne_zero.mpr (ne_of_gt (channelCoeff_pos cfg (-1))))
        -- Extract mode (k - p, -(k - q')) from the vanishing bivariate trig polynomial on S
        let coeff : ℤ × ℤ → ℂ := fun m =>
          (if m = (0, 0) then ((recoilMoment U k B₁ - recoilMoment U k B₂ : ℝ) : ℂ) else 0) +
          ((∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg (-1) k x.2 ((k - m.1).toNat, (k + m.2).toNat)
              ∂(finiteMixture lam₁ vel₁)) -
           (∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg (-1) k x.2 ((k - m.1).toNat, (k + m.2).toNat)
              ∂(finiteMixture lam₂ vel₂)))
        have htrig0 : ∀ αδ ∈ S,
            ∑ m ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k,
              coeff m * Complex.exp (Complex.I * ((m.1 : ℂ) * (αδ.1 : ℂ) + (m.2 : ℂ) * (αδ.2 : ℂ))) = 0 := by
          intro αδ hαδ
          have hUc : lamMax * (V + ‖twoCycleVel cfg αδ.1 αδ.2‖) ^ 2 ≤ U := by
            have hle : V + ‖twoCycleVel cfg αδ.1 αδ.2‖ ≤ V + cfg.a + cfg.b := by
              linarith [twoCycleVel_norm_le cfg αδ.1 αδ.2]
            have hsq : (V + ‖twoCycleVel cfg αδ.1 αδ.2‖) ^ 2 ≤ (V + cfg.a + cfg.b) ^ 2 := by
              nlinarith [norm_nonneg (twoCycleVel cfg αδ.1 αδ.2)]
            calc lamMax * (V + ‖twoCycleVel cfg αδ.1 αδ.2‖) ^ 2
                ≤ lamMax * (V + cfg.a + cfg.b) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq (le_of_lt (lt_trans hlamMin hlam))
              _ ≤ U := hU
          have hQ : recoilMoment U k (fun E => recoilSpectrum B₁ (finiteMixture lam₁ vel₁) E (twoCycleVel cfg αδ.1 αδ.2)) =
              recoilMoment U k (fun E => recoilSpectrum B₂ (finiteMixture lam₂ vel₂) E (twoCycleVel cfg αδ.1 αδ.2)) := by
            unfold recoilMoment
            rw [intervalIntegral.integral_of_le hU0, intervalIntegral.integral_of_le hU0]
            congr 1; refine integral_congr_ae ?_
            filter_upwards [hspec αδ hαδ] with E hE; rw [hE]
          rw [recoilMoment_eq lamMin lamMax V U _ B₁ _ k hlamMin hlam hV hk1 hUc hρ₁ hB₁,
            recoilMoment_eq lamMin lamMax V U _ B₂ _ k hlamMin hlam hV hk1 hUc hρ₂ hB₂] at hQ
          have he1 := moment_trig_expand cfg (-1) (Or.inl rfl) (finiteMixture lam₁ vel₁) hρ₁ k αδ.1 αδ.2
          have he2 := moment_trig_expand cfg (-1) (Or.inl rfl) (finiteMixture lam₂ vel₂) hρ₂ k αδ.1 αδ.2
          have h00 : ((0 : ℤ), (0 : ℤ)) ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k := by
            simp only [Finset.mem_product, Finset.mem_Icc]; omega
          simp_rw [coeff, add_mul, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single (0, 0) (fun m _ hm => by simp [hm]) (fun h => absurd h00 h)]
          simp only [↓reduceIte, Int.cast_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one]
          have hs1 : ∑ m ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k,
              (∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg (-1) k x.2 ((k - m.1).toNat, (k + m.2).toNat)
                ∂(finiteMixture lam₁ vel₁)) *
              Complex.exp (Complex.I * ((m.1 : ℂ) * (αδ.1 : ℂ) + (m.2 : ℂ) * (αδ.2 : ℂ))) =
              ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg αδ.1 αδ.2‖ ^ 2) ^ k ∂(finiteMixture lam₁ vel₁) : ℝ) : ℂ) := by
            rw [he1]; refine Finset.sum_congr rfl fun m _ => by ring_nf
          have hs2 : ∑ m ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k,
              (∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg (-1) k x.2 ((k - m.1).toNat, (k + m.2).toNat)
                ∂(finiteMixture lam₂ vel₂)) *
              Complex.exp (Complex.I * ((m.1 : ℂ) * (αδ.1 : ℂ) + (m.2 : ℂ) * (αδ.2 : ℂ))) =
              ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg αδ.1 αδ.2‖ ^ 2) ^ k ∂(finiteMixture lam₂ vel₂) : ℝ) : ℂ) := by
            rw [he2]; refine Finset.sum_congr rfl fun m _ => by ring_nf
          rw [hs1, hs2]
          have hQC : ((recoilMoment U k B₁ + ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg αδ.1 αδ.2‖ ^ 2) ^ k
              ∂(finiteMixture lam₁ vel₁) : ℝ) : ℂ) =
              ((recoilMoment U k B₂ + ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg αδ.1 αδ.2‖ ^ 2) ^ k
              ∂(finiteMixture lam₂ vel₂) : ℝ) : ℂ) := congr_arg Complex.ofReal hQ
          push_cast at hQC ⊢
          linear_combination hQC
        have hmode := hS k coeff htrig0 ((k : ℤ) - (p : ℤ), -((k : ℤ) - (q' : ℤ))) (by
          simp only [Finset.mem_product, Finset.mem_Icc]; omega)
        have hne00 : ((k : ℤ) - (p : ℤ), -((k : ℤ) - (q' : ℤ))) ≠ (0, 0) := by
          intro h; simp only [Prod.mk.injEq] at h; omega
        simp only [coeff, hne00, ↓reduceIte, zero_add] at hmode
        have hto1 : ((k : ℤ) - ((k : ℤ) - (p : ℤ))).toNat = p := by omega
        have hto2 : ((k : ℤ) + -((k : ℤ) - (q' : ℤ))).toNat = q' := by omega
        rw [hto1, hto2] at hmode
        -- Expand finiteMixture integral as sum over j : Fin K₁
        have hmix_int : ∀ (lam : Fin K₁ → ℝ) (vel : Fin K₁ → Measure Vec3),
            IsFiniteMixtureSpec lamMin lamMax V lam vel →
            ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg (-1) k x.2 (p, q') ∂(finiteMixture lam vel) =
            ∑ j : Fin K₁, (lam j : ℂ) ^ k * ∫ v, powDeficitCoeff cfg (-1) k v (p, q') ∂(vel j) := by
          intro lam vel hspec'
          unfold finiteMixture
          have hint_j : ∀ j : Fin K₁, Integrable (fun x : ℝ × Vec3 =>
              (x.1 : ℂ) ^ k * powDeficitCoeff cfg (-1) k x.2 (p, q'))
              ((Measure.dirac (lam j)).prod (vel j)) := by
            intro j
            have : IsFiniteMeasure (vel j) := hspec'.isFinite j
            have hcont : Continuous (fun v : Vec3 => (lam j : ℂ) ^ k * powDeficitCoeff cfg (-1) k v (p, q')) :=
              continuous_const.mul (powDeficitCoeff_continuous cfg (-1) k (p, q'))
            obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn hcont.continuousOn
            refine Integrable.mono' (integrable_const M)
              (((Complex.continuous_ofReal.comp continuous_fst).pow k).mul
                ((powDeficitCoeff_continuous cfg (-1) k (p, q')).comp continuous_snd)).aestronglyMeasurable ?_
            have hae1 : ∀ᵐ x ∂((Measure.dirac (lam j)).prod (vel j)), x.1 = lam j := by
              have hdir : ∀ᵐ a ∂(Measure.dirac (lam j)), a = lam j :=
                (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl
              exact Measure.quasiMeasurePreserving_fst.ae hdir
            have hae2 : ∀ᵐ x ∂((Measure.dirac (lam j)).prod (vel j)), x.2 ∈ Metric.closedBall (0 : Vec3) V :=
              Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (hspec'.support_vel j))
            filter_upwards [hae1, hae2] with x hx1 hx2
            rw [hx1]; exact hM x.2 hx2
          rw [integral_finsetSum_measure (fun j _ => hint_j j)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have : IsFiniteMeasure (vel j) := hspec'.isFinite j
          rw [integral_prod _ (hint_j j), integral_dirac]
          dsimp only
          exact integral_const_mul _ _
        rw [hmix_int lam₁ vel₁ h1, hmix_int lam₂ vel₂ h2, ← hlam_eq, ← Finset.sum_sub_distrib] at hmode
        have hrew : ∑ j : Fin K₁,
            ((lam₁ j : ℂ) ^ k * ∫ v, powDeficitCoeff cfg (-1) k v (p, q') ∂(vel₁ j) -
             (lam₁ j : ℂ) ^ k * ∫ v, powDeficitCoeff cfg (-1) k v (p, q') ∂(vel₂ j)) =
            (channelCoeff cfg (-1) : ℂ) ^ k *
              ∑ j : Fin K₁, (lam₁ j : ℂ) ^ k * (Dpoly j).eval (k : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_sub, ← hD_eval j k]; ring
        rw [hrew] at hmode
        exact (mul_eq_zero.mp hmode).resolve_left hCne
      have hD0 : ∀ j : Fin K₁, Dpoly j = 0 :=
        exp_poly_peeling (R := 0) (C₀ := 0) (M := 0) (k₀ := max p q' + 1)
          le_rfl le_rfl h1.strictMono.injective (fun j => lt_of_lt_of_le hlamMin (h1.mem_Icc j).1)
          (fun k hk => by rw [hpeel k hk, norm_zero]; simp)
      intro j k
      have h := hD_eval j k
      rw [hD0 j, Polynomial.eval_zero, mul_zero] at h
      exact sub_eq_zero.mp h.symm
    -- Recover distance moments ∫ ‖v - c(α, δ)‖^{2k} dvel₁ j = ∫ ‖v - c(α, δ)‖^{2k} dvel₂ j for all k, α, δ
    intro j
    have : IsFiniteMeasure (vel₁ j) := h1.isFinite j
    have : IsFiniteMeasure (vel₂ j) := h2.isFinite j
    refine harmonic_boundary_inversion cfg (h1.support_vel j) (h2.support_vel j) fun k α δ => ?_
    have hint_pq : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
        m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 → ∀ pq : ℕ × ℕ,
        Integrable (fun v => powDeficitCoeff cfg (-1) k v pq) m := by
      intro m _ hm pq
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn
        (powDeficitCoeff_continuous cfg (-1) k pq).continuousOn
      refine Integrable.mono' (integrable_const M)
        (powDeficitCoeff_continuous cfg (-1) k pq).aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hm] with v hv; exact hM v hv
    apply Complex.ofReal_injective
    rw [ofReal_integral, ofReal_integral]
    have hexp_m : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
        m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
        ∫ v, ((‖v - twoCycleVel cfg α δ‖ ^ (2 * k) : ℝ) : ℂ) ∂m =
        ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
          (∫ v, powDeficitCoeff cfg (-1) k v pq ∂m) *
          Complex.exp (Complex.I * (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) +
            ((k : ℂ) - (pq.2 : ℂ)) * (-1 : ℂ) * (δ : ℂ))) := by
      intro m _ hm
      have hpt : ∀ v : Vec3, ((‖v - twoCycleVel cfg α δ‖ ^ (2 * k) : ℝ) : ℂ) =
          ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
            powDeficitCoeff cfg (-1) k v pq *
            Complex.exp (Complex.I * (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) +
              ((k : ℂ) - (pq.2 : ℂ)) * (-1 : ℂ) * (δ : ℂ))) := by
        intro v
        rw [pow_mul]
        simpa using norm_sub_twoCycleVel_pow_expand cfg (-1) (Or.inl rfl) k v α δ
      simp_rw [hpt]
      rw [integral_finsetSum _ fun pq _ => (hint_pq m hm pq).mul_const _]
      refine Finset.sum_congr rfl fun pq _ => integral_mul_const _ _
    rw [hexp_m (vel₁ j) (h1.support_vel j), hexp_m (vel₂ j) (h2.support_vel j)]
    refine Finset.sum_congr rfl fun pq _ => ?_
    rw [hdef_eq pq.1 pq.2 j k]
  have hmix_eq : finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂ := by
    unfold finiteMixture
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [congr_fun hlam_eq j, hvel_eq j]
  -- Step 3: Subtract identical signal to recover B₁ =ᵐ B₂ on (0, U]
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 := hS 0 (fun _ => 1) (fun _ hαδ => by simp [h] at hαδ) (0, 0) (by simp)
    norm_num at h0
  obtain ⟨αδ, hαδ⟩ := hS_ne
  have hB_ae : B₁ =ᵐ[volume.restrict (Set.Ioc 0 U)] B₂ := by
    filter_upwards [hspec αδ hαδ] with E hE
    unfold recoilSpectrum at hE
    rw [hmix_eq] at hE
    exact add_right_cancel hE
  exact ⟨hmix_eq, ⟨rfl, fun j => ⟨congr_fun hlam_eq j, hvel_eq j⟩⟩, hB_ae⟩

/-- Theorem 1 and the control case of Remark 1, threshold `T = 0`, unknown stationary backgrounds
that are integrable on `[0, U]`. The spectra are equal for almost every energy in `(0, U]` at every phase pair of a uniqueness set `S`,
and `U ≥ λ₊ (V + a + b)²`.
(1) For finite joint measures with compact support the `λ`-marginals are equal.
(2) For finite mixtures the measures, the number of species, all `λ_j`, all velocity measures and,
almost everywhere on `(0, U]`, the backgrounds are equal.
(3) The set of all phase pairs is a uniqueness set.
(4) Without the daily cycle (`b = 0`) any two values `λ₁ < λ₂` have single-species halos with equal
spectra at all positive energies and all annual phases, if `V ≥ a √(λ₂/λ₁)`. -/
theorem thm1_two_cycle_identifiability :
    (∀ (cfg : TwoCycleConfig) (lamMin lamMax V U : ℝ) (S : Set (ℝ × ℝ))
        (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V →
      lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      IsBivariateTrigUniquenessSet S →
      IsCompactJointMeasure lamMin lamMax V ρ₁ →
      IsCompactJointMeasure lamMin lamMax V ρ₂ →
      IntegrableOn B₁ (Set.Icc 0 U) volume →
      IntegrableOn B₂ (Set.Icc 0 U) volume →
      (∀ αδ ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioc 0 U)),
        recoilSpectrum B₁ ρ₁ E (twoCycleVel cfg αδ.1 αδ.2) =
        recoilSpectrum B₂ ρ₂ E (twoCycleVel cfg αδ.1 αδ.2)) →
      ρ₁.map Prod.fst = ρ₂.map Prod.fst) ∧
    (∀ (cfg : TwoCycleConfig) (lamMin lamMax V U : ℝ) (S : Set (ℝ × ℝ))
        (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
        (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3) (B₁ B₂ : ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V →
      lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      IsBivariateTrigUniquenessSet S →
      IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁ →
      IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂ →
      IntegrableOn B₁ (Set.Icc 0 U) volume →
      IntegrableOn B₂ (Set.Icc 0 U) volume →
      (∀ αδ ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioc 0 U)),
        recoilSpectrum B₁ (finiteMixture lam₁ vel₁) E (twoCycleVel cfg αδ.1 αδ.2) =
        recoilSpectrum B₂ (finiteMixture lam₂ vel₂) E (twoCycleVel cfg αδ.1 αδ.2)) →
      finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂ ∧
      (∃ hK : K₁ = K₂, ∀ j : Fin K₁,
        lam₁ j = lam₂ (j.cast hK) ∧ vel₁ j = vel₂ (j.cast hK)) ∧
      B₁ =ᵐ[volume.restrict (Set.Ioc 0 U)] B₂) ∧
    IsBivariateTrigUniquenessSet Set.univ ∧
    (∀ (a lam₁ lam₂ V : ℝ) (e1 e2 : Vec3),
      0 < a → 0 < lam₁ → lam₁ < lam₂ → a * Real.sqrt (lam₂ / lam₁) ≤ V →
      ‖e1‖ = 1 → ‖e2‖ = 1 → inner ℝ e1 e2 = 0 →
      ∃ (ν₁ ν₂ : Measure Vec3),
        IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
        ν₁ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 ∧
        ν₂ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 ∧
        ∀ (E α : ℝ), 0 < E →
          recoilSpectrum (fun _ => 0) ((Measure.dirac lam₁).prod ν₁) E
            (a • (Real.cos α • e1 + Real.sin α • e2)) =
          recoilSpectrum (fun _ => 0) ((Measure.dirac lam₂).prod ν₂) E
            (a • (Real.cos α • e1 + Real.sin α • e2))) := by
  refine ⟨thm1_part1, thm1_part2, fullTorus_isBivariateTrigUniquenessSet, ?_⟩
  -- Remark 1 annual-only (b = 0) negative control: two Dirac streams along e1!
  intro a lam₁ lam₂ V e1 e2 ha hlam₁ hlt hV he1 he2 h12
  let v₁ : Vec3 := (a * Real.sqrt (lam₂ / lam₁)) • e1
  let v₂ : Vec3 := (a * Real.sqrt (lam₁ / lam₂)) • e1
  refine ⟨Measure.dirac v₁, Measure.dirac v₂, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]
    have hv₁ : v₁ ∈ Metric.closedBall (0 : Vec3) V := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he1, mul_one,
        Real.norm_of_nonneg (by positivity)]
      exact hV
    simp [hv₁]
  · rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]
    have hv₂ : v₂ ∈ Metric.closedBall (0 : Vec3) V := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he1, mul_one,
        Real.norm_of_nonneg (by positivity)]
      have hrat : lam₁ / lam₂ ≤ lam₂ / lam₁ := by
        have hlam₂ : 0 < lam₂ := lt_trans hlam₁ hlt
        rw [div_le_div_iff₀ hlam₂ hlam₁]; nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrat) (le_of_lt ha)) hV
    simp [hv₂]
  · intro E α _
    unfold recoilSpectrum
    rw [Measure.dirac_prod_dirac, Measure.dirac_prod_dirac, integral_dirac, integral_dirac]
    congr 2
    set c := a • (Real.cos α • e1 + Real.sin α • e2)
    have he1_sq : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
    have he2_sq : inner ℝ e2 e2 = 1 := by rw [real_inner_self_eq_norm_sq, he2]; norm_num
    have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h12
    have hc_sq : ‖c‖ ^ 2 = a ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [c]
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        conj_trivial, he1_sq, he2_sq, h12, h21]
      linear_combination a ^ 2 * Real.cos_sq_add_sin_sq α
    have he1_c : inner ℝ e1 c = a * Real.cos α := by
      dsimp only [c]
      simp only [inner_smul_right, inner_add_right, he1_sq, h12]
      ring
    have hlam₂ : 0 < lam₂ := lt_trans hlam₁ hlt
    have hq1 : lam₁ * ‖v₁ - c‖ ^ 2 = a ^ 2 * (lam₁ + lam₂ - 2 * Real.sqrt (lam₁ * lam₂) * Real.cos α) := by
      rw [norm_sub_sq_real, hc_sq]
      dsimp only [v₁]
      rw [norm_smul, he1, mul_one, Real.norm_of_nonneg (by positivity), inner_smul_left,
        conj_trivial, he1_c, mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hlam₂) (le_of_lt hlam₁))]
      have hsq : lam₁ * Real.sqrt (lam₂ / lam₁) = Real.sqrt (lam₁ * lam₂) := by
        rw [Real.sqrt_div (le_of_lt hlam₂)]
        have h1 : Real.sqrt lam₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam₁)
        rw [Real.sqrt_mul (le_of_lt hlam₁)]
        have hsq1 : lam₁ = Real.sqrt lam₁ * Real.sqrt lam₁ := (Real.mul_self_sqrt (le_of_lt hlam₁)).symm
        conv_lhs => rw [hsq1]
        field_simp [h1]
        exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      have h1' : lam₁ * (lam₂ / lam₁) = lam₂ := mul_div_cancel₀ lam₂ (ne_of_gt hlam₁)
      linear_combination a ^ 2 * h1' - 2 * a ^ 2 * Real.cos α * hsq
    have hq2 : lam₂ * ‖v₂ - c‖ ^ 2 = a ^ 2 * (lam₁ + lam₂ - 2 * Real.sqrt (lam₁ * lam₂) * Real.cos α) := by
      rw [norm_sub_sq_real, hc_sq]
      dsimp only [v₂]
      rw [norm_smul, he1, mul_one, Real.norm_of_nonneg (by positivity), inner_smul_left,
        conj_trivial, he1_c, mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hlam₁) (le_of_lt hlam₂))]
      have hsq : lam₂ * Real.sqrt (lam₁ / lam₂) = Real.sqrt (lam₁ * lam₂) := by
        rw [Real.sqrt_div (le_of_lt hlam₁)]
        have h2 : Real.sqrt lam₂ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam₂)
        rw [Real.sqrt_mul (le_of_lt hlam₁)]
        have hsq2 : lam₂ = Real.sqrt lam₂ * Real.sqrt lam₂ := (Real.mul_self_sqrt (le_of_lt hlam₂)).symm
        conv_lhs => rw [hsq2]
        field_simp [h2]
        exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      have h2' : lam₂ * (lam₁ / lam₂) = lam₁ := mul_div_cancel₀ lam₁ (ne_of_gt hlam₂)
      linear_combination a ^ 2 * h2' - 2 * a ^ 2 * Real.cos α * hsq
    rw [hq1, hq2]

end DarkMatterRotation

