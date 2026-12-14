/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import DarkMatterRotation.Core
public import DarkMatterRotation.ModelAndMoments
public import DarkMatterRotation.TwoCycleIdentifiability
public import DarkMatterRotation.KeplerProjection
public import DarkMatterRotation.ThresholdRecovery

/-!
# Shared Minimax Infrastructure for Theorems 6 and 7

Reusable Poisson point process, Le Cam / Hellinger lower-bound, unbiased mass-moment estimation,
and smooth radial shell-bump infrastructure shared by `MinimaxSeparated` (Theorem 6) and
`MinimaxMerging` (Theorem 7):

1. `PPPConfig` measurability, `poissonLaw_isProbabilityMeasure`, and Campbell's first and second
   moment identities (`poissonLaw_integral_linearStat`, `poissonLaw_integral_sq_sub_mean`);
2. Explicit Poisson likelihood ratio, exact Poisson Hellinger affinity
   `∫ √L dP₂ = exp(-(1/2) ∫ (√lam1 - √lam2)² dμ)`, and the Le Cam two-point lower bound
   (`poissonLaw_leCam_hellinger`, `poissonObsMeasure_leCam_of_sup_diff`);
3. Unbiased linear Poisson mass-moment estimators `momentHat` using the anti-solar channel `C_-`
   and Keplerian oblique projection (`momentHat_mean`, `momentHat_rate`);
4. Smooth normalized radial shell bump `exists_radial_shell_bump` satisfying all regularity,
   positivity, support, and normalization hypotheses of Theorem 5.
-/

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators
open MeasureTheory

/-! ## Section 1: `PPPConfig` Measurability, `poissonLaw`, and Campbell Identities -/

lemma measurable_pppMk (k : ℕ) :
    Measurable (fun x : Fin k → ℝ × ℝ × ℝ => (⟨k, x⟩ : PPPConfig)) :=
  fun _ hs => (MeasurableSpace.measurableSet_iInf.mp hs) k

lemma measurable_of_ppp {β : Type*} [MeasurableSpace β] {f : PPPConfig → β}
    (hf : ∀ k : ℕ, Measurable (fun x : Fin k → ℝ × ℝ × ℝ => f ⟨k, x⟩)) :
    Measurable f :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun k => hf k hs

/-- Linear Poisson statistic `∑_{i=1}^N φ(X_i)` evaluated on a finite event configuration. -/
def linearStat (φ : ℝ × ℝ × ℝ → ℝ) (ω : PPPConfig) : ℝ :=
  ∑ i : Fin ω.1, φ (ω.2 i)

lemma measurable_linearStat {φ : ℝ × ℝ × ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (linearStat φ) := by
  refine measurable_of_ppp fun k => ?_
  unfold linearStat
  exact Finset.measurable_sum Finset.univ fun i _ => hφ.comp (measurable_pi_apply i)

lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma hasSum_inv_factorial_mul_pow (x : ℝ) :
    HasSum (fun n : ℕ => (Nat.factorial n : ℝ)⁻¹ * x ^ n) (Real.exp x) := by
  convert hasSum_pow_div_factorial x using 1
  funext n; rw [div_eq_mul_inv, mul_comm]

lemma poissonLaw_univ (Λ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure Λ] :
    poissonLaw Λ Set.univ = 1 := by
  set m : ℝ := (Λ Set.univ).toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hΛ_eq : Λ Set.univ = ENNReal.ofReal m := (ENNReal.ofReal_toReal (measure_ne_top Λ Set.univ)).symm
  unfold poissonLaw
  rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) •
        Measure.map (fun x : Fin k → ℝ × ℝ × ℝ => (⟨k, x⟩ : PPPConfig))
          (Measure.pi fun _ : Fin k => Λ)) Set.univ =
      ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹ * m ^ k) := by
    intro k
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_pppMk k) MeasurableSet.univ, Set.preimage_univ,
      Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hΛ_eq,
      ← ENNReal.ofReal_pow hm0, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hasSum_inv_factorial_mul_pow m).summable,
    (hasSum_inv_factorial_mul_pow m).tsum_eq,
    ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

instance poissonLaw_isProbabilityMeasure (Λ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure Λ] :
    IsProbabilityMeasure (poissonLaw Λ) :=
  ⟨poissonLaw_univ Λ⟩

/-- Evaluation of `lintegral` against `poissonLaw Λ` as an explicit series over `k : ℕ`. -/
lemma lintegral_poissonLaw (Λ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure Λ]
    {f : PPPConfig → ENNReal} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(poissonLaw Λ) =
      ENNReal.ofReal (Real.exp (-(Λ Set.univ).toReal)) *
        ∑' k : ℕ, ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          ∫⁻ x : Fin k → ℝ × ℝ × ℝ, f ⟨k, x⟩ ∂(Measure.pi fun _ : Fin k => Λ) := by
  unfold poissonLaw
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure]
  congr 1; refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf (measurable_pppMk k)]

/-- Any measurable real function bounded by `C * (ω.1 + 1)^d` is integrable under `poissonLaw Λ`. -/
lemma poissonLaw_integrable_of_poly_bound (Λ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure Λ]
    {f : PPPConfig → ℝ} (hf : Measurable f) {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ ω : PPPConfig, ‖f ω‖ ≤ C * ((ω.1 : ℝ) + 1) ^ d) :
    Integrable f (poissonLaw Λ) := by
  set m : ℝ := (Λ Set.univ).toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hΛ_eq : Λ Set.univ = ENNReal.ofReal m := (ENNReal.ofReal_toReal (measure_ne_top Λ Set.univ)).symm
  -- Note: ((k : ℝ) + 1)^d ≤ (d! : ℝ) * 2^d * (m + 1)^d... even simpler: (k + 1)^d ≤ d! * 2^(k + d)
  -- Actually (2^k) dominates (k + 1)^d: since (k + 1) ≤ 2^k for all k ≥ 1, wait: (k + 1) ≤ 2^(k + 1) for all k!
  -- Even simpler: (k + 1)^d ≤ (2^d)^(k + 1) = 2^d * (2^d)^k!
  have hpow_le : ∀ k : ℕ, ((k : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k := by
    intro k
    have h1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
      have : k + 1 ≤ 2 ^ (k + 1) := le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    calc ((k : ℝ) + 1) ^ d ≤ ((2 : ℝ) ^ (k + 1)) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ = (2 : ℝ) ^ ((k + 1) * d) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ d * (2 : ℝ) ^ (d * k) := by rw [← pow_add]; congr 1; ring
      _ = (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k := by rw [pow_mul]
  have hsumm : Summable (fun k : ℕ =>
      (Nat.factorial k : ℝ)⁻¹ * (C * (2 : ℝ) ^ d * (((2 : ℝ) ^ d * m) ^ k))) := by
    have h := (hasSum_inv_factorial_mul_pow ((2 : ℝ) ^ d * m)).summable.mul_left (C * (2 : ℝ) ^ d)
    refine h.congr fun k => by ring
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hle : ∫⁻ ω, ‖f ω‖ₑ ∂(poissonLaw Λ) ≤
      ENNReal.ofReal (Real.exp (-m)) *
        ∑' k : ℕ, ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹ * (C * (2 : ℝ) ^ d * ((2 : ℝ) ^ d * m) ^ k)) := by
    rw [lintegral_poissonLaw Λ hf.enorm]
    refine mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum fun k => ?_) zero_le
    have hki : ∫⁻ x : Fin k → ℝ × ℝ × ℝ, ‖f ⟨k, x⟩‖ₑ ∂(Measure.pi fun _ : Fin k => Λ) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k) * ENNReal.ofReal (m ^ k) := by
      have h1 : ∀ x : Fin k → ℝ × ℝ × ℝ,
          ‖f ⟨k, x⟩‖ₑ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k) := fun x => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_trans (hbd ⟨k, x⟩)
          (by
            calc C * ((k : ℝ) + 1) ^ d ≤ C * ((2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k) :=
                  mul_le_mul_of_nonneg_left (hpow_le k) hC
              _ = C * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k := by ring))
      calc ∫⁻ x, ‖f ⟨k, x⟩‖ₑ ∂(Measure.pi fun _ : Fin k => Λ)
          ≤ ∫⁻ _, ENNReal.ofReal (C * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k) ∂(Measure.pi fun _ : Fin k => Λ) :=
            lintegral_mono h1
        _ = ENNReal.ofReal (C * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k) * (Measure.pi fun _ : Fin k => Λ) Set.univ :=
            lintegral_const _
        _ = ENNReal.ofReal (C * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k) * ENNReal.ofReal (m ^ k) := by
            rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hΛ_eq,
              ENNReal.ofReal_pow hm0]
    calc ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) * ∫⁻ x, ‖f ⟨k, x⟩‖ₑ ∂(Measure.pi fun _ : Fin k => Λ)
        ≤ ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
            (ENNReal.ofReal (C * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k) * ENNReal.ofReal (m ^ k)) :=
          mul_le_mul_of_nonneg_left hki zero_le
      _ = ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹ * (C * (2 : ℝ) ^ d * ((2 : ℝ) ^ d * m) ^ k)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow]
          congr 1; ring
  refine lt_of_le_of_lt hle ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Series expansion for Bochner integral against `poissonLaw Λ`. -/
lemma integral_poissonLaw (Λ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure Λ]
    {f : PPPConfig → ℝ} (hf : Measurable f) {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ ω : PPPConfig, ‖f ω‖ ≤ C * ((ω.1 : ℝ) + 1) ^ d) :
    ∫ ω, f ω ∂(poissonLaw Λ) =
      Real.exp (-(Λ Set.univ).toReal) *
        ∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ *
          ∫ x : Fin k → ℝ × ℝ × ℝ, f ⟨k, x⟩ ∂(Measure.pi fun _ : Fin k => Λ) := by
  have hint : Integrable f (poissonLaw Λ) := poissonLaw_integrable_of_poly_bound Λ hf hC hbd
  unfold poissonLaw at hint ⊢
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
  have hint_sum : Integrable f (Measure.sum fun k : ℕ =>
      ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) •
        Measure.map (fun x : Fin k → ℝ × ℝ × ℝ => (⟨k, x⟩ : PPPConfig))
          (Measure.pi fun _ : Fin k => Λ)) :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mp hint
  rw [integral_sum_measure hint_sum]
  congr 1; refine tsum_congr fun k => ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity),
    integral_map (measurable_pppMk k).aemeasurable hf.aestronglyMeasurable]

/-- Coordinate marginal integral on `Measure.pi`: `∫ x, g (x i) ∂(Λ^{\otimes k}) = (Λ univ)^(k-1) * ∫ g dΛ`. -/
lemma integral_pi_coord (Λ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure Λ]
    {k : ℕ} (i : Fin k) {g : ℝ × ℝ × ℝ → ℝ} :
    ∫ x : Fin k → ℝ × ℝ × ℝ, g (x i) ∂(Measure.pi fun _ : Fin k => Λ) =
      (Λ Set.univ).toReal ^ (k - 1) * ∫ y, g y ∂Λ := by
  have hprod : (fun x : Fin k → ℝ × ℝ × ℝ => g (x i)) =
      fun x => ∏ j : Fin k, (fun j y => if j = i then g y else 1) j (x j) := by
    funext x
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hprod, integral_fintype_prod_eq_prod (f := fun j y => if j = i then g y else 1)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest : ∏ j ∈ Finset.univ.erase i, (∫ x, (if j = i then g x else 1) ∂Λ) =
      (Λ Set.univ).toReal ^ (k - 1) := by
    have heq : ∀ j ∈ Finset.univ.erase i,
        (∫ x, (if j = i then g x else 1) ∂Λ) = (Λ Set.univ).toReal := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hji, Measure.real]
    rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  rw [hrest, mul_comm]

/-- Distinct-coordinate pair integral on `Measure.pi`:
`∫ x, g (x i) * g (x j) ∂(Λ^{\otimes k}) = (Λ univ)^(k-2) * (∫ g dΛ)^2` for `i ≠ j`. -/
lemma integral_pi_pair (Λ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure Λ]
    {k : ℕ} {i j : Fin k} (hij : i ≠ j) {g : ℝ × ℝ × ℝ → ℝ} :
    ∫ x : Fin k → ℝ × ℝ × ℝ, g (x i) * g (x j) ∂(Measure.pi fun _ : Fin k => Λ) =
      (Λ Set.univ).toReal ^ (k - 2) * (∫ y, g y ∂Λ) ^ 2 := by
  have hprod : (fun x : Fin k → ℝ × ℝ × ℝ => g (x i) * g (x j)) =
      fun x => ∏ l : Fin k, (fun l y => if l = i ∨ l = j then g y else 1) l (x l) := by
    funext x
    have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_pair hij]; simp
    · intro l _ hl
      have h1 : l ≠ i ∧ l ≠ j := by simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hl
      simp [h1.1, h1.2]
  rw [hprod, integral_fintype_prod_eq_prod (f := fun l y => if l = i ∨ l = j then g y else 1)]
  have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∏ l ∈ ({i, j} : Finset (Fin k)), ∫ x, (if l = i ∨ l = j then g x else 1) ∂Λ =
      (∫ y, g y ∂Λ) ^ 2 := by
    rw [Finset.prod_pair hij]; simp [sq]
  have h2 : ∏ l ∈ Finset.univ \ ({i, j} : Finset (Fin k)),
      ∫ x, (if l = i ∨ l = j then g x else 1) ∂Λ = (Λ Set.univ).toReal ^ (k - 2) := by
    have heq : ∀ l ∈ Finset.univ \ ({i, j} : Finset (Fin k)),
        ∫ x, (if l = i ∨ l = j then g x else 1) ∂Λ = (Λ Set.univ).toReal := by
      intro l hl
      have hne : l ≠ i ∧ l ≠ j := by simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hl
      simp [hne.1, hne.2, Measure.real]
    rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]
  rw [h1, h2]

/-- Campbell's First Formula: for measurable bounded `φ`, `E[linearStat φ] = ∫ φ dΛ`. -/
lemma poissonLaw_integral_linearStat (Λ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure Λ]
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, |φ x| ≤ M) :
    ∫ ω, linearStat φ ω ∂(poissonLaw Λ) = ∫ x, φ x ∂Λ := by
  set m : ℝ := (Λ Set.univ).toReal
  have hlin_bd : ∀ ω : PPPConfig, ‖linearStat φ ω‖ ≤ M * ((ω.1 : ℝ) + 1) ^ 1 := by
    intro ω
    rw [Real.norm_eq_abs, pow_one]
    calc |∑ i : Fin ω.1, φ (ω.2 i)|
        ≤ ∑ i : Fin ω.1, |φ (ω.2 i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin ω.1, M := Finset.sum_le_sum fun i _ => hbd (ω.2 i)
      _ = (ω.1 : ℝ) * M := by simp
      _ ≤ M * ((ω.1 : ℝ) + 1) := by nlinarith
  rw [integral_poissonLaw Λ (measurable_linearStat hφ) hM hlin_bd]
  have hterm : ∀ k : ℕ,
      (Nat.factorial k : ℝ)⁻¹ *
        ∫ x : Fin k → ℝ × ℝ × ℝ, linearStat φ ⟨k, x⟩ ∂(Measure.pi fun _ : Fin k => Λ) =
      if k = 0 then 0 else ((Nat.factorial (k - 1) : ℝ)⁻¹ * m ^ (k - 1)) * ∫ y, φ y ∂Λ := by
    intro k
    cases k with
    | zero => simp [linearStat]
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hint_i : ∀ i : Fin (k' + 1),
          Integrable (fun x : Fin (k' + 1) → ℝ × ℝ × ℝ => φ (x i)) (Measure.pi fun _ => Λ) := fun i =>
        Integrable.mono' (integrable_const M) (hφ.comp (measurable_pi_apply i)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbd (x i))
      have hsum : ∫ x : Fin (k' + 1) → ℝ × ℝ × ℝ, linearStat φ ⟨k' + 1, x⟩ ∂(Measure.pi fun _ => Λ) =
          ((k' + 1 : ℕ) : ℝ) * (m ^ k' * ∫ y, φ y ∂Λ) := by
        dsimp only [linearStat]
        rw [integral_finsetSum Finset.univ (fun i _ => hint_i i)]
        have heq : ∀ i : Fin (k' + 1),
            ∫ x : Fin (k' + 1) → ℝ × ℝ × ℝ, φ (x i) ∂(Measure.pi fun _ => Λ) =
            m ^ k' * ∫ y, φ y ∂Λ := fun i => by
          simpa [m] using integral_pi_coord Λ i (g := φ)
        simp [heq]
      rw [hsum, Nat.factorial_succ]
      push_cast
      have hne : ((k' : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
  simp_rw [hterm]
  have hs0 : Summable (fun k : ℕ =>
      if k = 0 then 0 else ((Nat.factorial (k - 1) : ℝ)⁻¹ * m ^ (k - 1)) * ∫ y, φ y ∂Λ) := by
    rw [← summable_nat_add_iff 1]
    exact ((hasSum_inv_factorial_mul_pow m).summable.mul_right (∫ y, φ y ∂Λ)).congr fun k => by simp
  rw [hs0.tsum_eq_zero_add]
  simp only [↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  rw [tsum_mul_right, (hasSum_inv_factorial_mul_pow m).tsum_eq, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Campbell's Second Formula: for measurable bounded `φ`,
`Var[linearStat φ] = ∫ (linearStat φ - ∫ φ dΛ)^2 d(poissonLaw Λ) = ∫ φ^2 dΛ`. -/
lemma poissonLaw_integral_sq_sub_mean (Λ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure Λ]
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, |φ x| ≤ M) :
    ∫ ω, (linearStat φ ω - ∫ x, φ x ∂Λ) ^ 2 ∂(poissonLaw Λ) = ∫ x, (φ x) ^ 2 ∂Λ := by
  set m : ℝ := (Λ Set.univ).toReal
  set μ : ℝ := ∫ x, φ x ∂Λ
  have hlin_bd : ∀ ω : PPPConfig, ‖linearStat φ ω‖ ≤ M * ((ω.1 : ℝ) + 1) ^ 1 := by
    intro ω; rw [Real.norm_eq_abs, pow_one]
    calc |∑ i : Fin ω.1, φ (ω.2 i)|
        ≤ ∑ i : Fin ω.1, |φ (ω.2 i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin ω.1, M := Finset.sum_le_sum fun i _ => hbd (ω.2 i)
      _ = (ω.1 : ℝ) * M := by simp
      _ ≤ M * ((ω.1 : ℝ) + 1) := by nlinarith
  have hsq_bd : ∀ ω : PPPConfig, ‖(linearStat φ ω) ^ 2‖ ≤ M ^ 2 * ((ω.1 : ℝ) + 1) ^ 2 := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |linearStat φ ω| ≤ M * ((ω.1 : ℝ) + 1) := by simpa [Real.norm_eq_abs] using hlin_bd ω
    calc (linearStat φ ω) ^ 2 = |linearStat φ ω| ^ 2 := (sq_abs _).symm
      _ ≤ (M * ((ω.1 : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M ^ 2 * ((ω.1 : ℝ) + 1) ^ 2 := by ring
  have hint1 : Integrable (linearStat φ) (poissonLaw Λ) :=
    poissonLaw_integrable_of_poly_bound Λ (measurable_linearStat hφ) hM hlin_bd
  have hint2 : Integrable (fun ω => (linearStat φ ω) ^ 2) (poissonLaw Λ) :=
    poissonLaw_integrable_of_poly_bound Λ ((measurable_linearStat hφ).pow_const 2) (sq_nonneg M) hsq_bd
  -- Expand E[(X - μ)^2] = E[X^2] - 2 μ E[X] + μ^2 = E[X^2] - μ^2
  have hexpand : ∫ ω, (linearStat φ ω - μ) ^ 2 ∂(poissonLaw Λ) =
      (∫ ω, (linearStat φ ω) ^ 2 ∂(poissonLaw Λ)) - μ ^ 2 := by
    have hfn : (fun ω => (linearStat φ ω - μ) ^ 2) =
        fun ω => ((linearStat φ ω) ^ 2 - (2 * μ) * linearStat φ ω) + μ ^ 2 := by funext ω; ring
    have hint_sub : Integrable (fun ω => (linearStat φ ω) ^ 2 - (2 * μ) * linearStat φ ω) (poissonLaw Λ) :=
      hint2.sub (hint1.const_mul (2 * μ))
    rw [hfn, integral_add hint_sub (integrable_const (μ ^ 2)),
      integral_sub hint2 (hint1.const_mul (2 * μ)), integral_const_mul,
      poissonLaw_integral_linearStat Λ hφ hM hbd, integral_const, smul_eq_mul]
    have hp : (poissonLaw Λ).real Set.univ = 1 := by simp [Measure.real]
    rw [hp]; ring
  rw [hexpand]
  -- Compute E[(linearStat φ)^2] = ∫ φ^2 dΛ + μ^2!
  have hE2 : ∫ ω, (linearStat φ ω) ^ 2 ∂(poissonLaw Λ) = (∫ x, (φ x) ^ 2 ∂Λ) + μ ^ 2 := by
    rw [integral_poissonLaw Λ ((measurable_linearStat hφ).pow_const 2) (sq_nonneg M) hsq_bd]
    have hterm : ∀ k : ℕ,
        (Nat.factorial k : ℝ)⁻¹ *
          ∫ x : Fin k → ℝ × ℝ × ℝ, (linearStat φ ⟨k, x⟩) ^ 2 ∂(Measure.pi fun _ : Fin k => Λ) =
        (if k = 0 then 0 else ((Nat.factorial (k - 1) : ℝ)⁻¹ * m ^ (k - 1)) * ∫ y, (φ y) ^ 2 ∂Λ) +
        (if k < 2 then 0 else ((Nat.factorial (k - 2) : ℝ)⁻¹ * m ^ (k - 2)) * μ ^ 2) := by
      intro k
      have hsq_sum : ∀ x : Fin k → ℝ × ℝ × ℝ,
          (linearStat φ ⟨k, x⟩) ^ 2 =
          (∑ i : Fin k, (φ (x i)) ^ 2) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2), φ (x p.1) * φ (x p.2) := by
        intro x
        unfold linearStat
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
        rw [Finset.univ_product_univ, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k × Fin k))
          (fun p => p.1 = p.2)]
        congr 1
        · symm
          refine Finset.sum_bij (fun i _ => (i, i))
            (fun i _ => by simp) (fun i₁ _ i₂ _ h => (Prod.mk.inj h).1)
            (fun p hp => by
              have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
              exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl heq⟩)
            (fun i _ => by ring)
      have hint_diag : Integrable (fun x : Fin k → ℝ × ℝ × ℝ => ∑ i : Fin k, (φ (x i)) ^ 2)
          (Measure.pi fun _ => Λ) :=
        integrable_finsetSum _ fun i _ =>
          Integrable.mono' (integrable_const (M ^ 2))
            (((hφ.comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hbd _) 2)
      have hint_off : Integrable (fun x : Fin k → ℝ × ℝ × ℝ =>
          ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2), φ (x p.1) * φ (x p.2))
          (Measure.pi fun _ => Λ) :=
        integrable_finsetSum _ fun p _ =>
          Integrable.mono' (integrable_const (M ^ 2))
            (((hφ.comp (measurable_pi_apply p.1)).mul (hφ.comp (measurable_pi_apply p.2))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_mul, sq]
              exact mul_le_mul (hbd _) (hbd _) (abs_nonneg _) hM)
      simp_rw [hsq_sum]
      rw [integral_add hint_diag hint_off, mul_add]
      congr 1
      · cases k with
        | zero => simp
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hint_d : ∀ i : Fin (k' + 1),
              Integrable (fun x : Fin (k' + 1) → ℝ × ℝ × ℝ => (φ (x i)) ^ 2) (Measure.pi fun _ => Λ) := fun i =>
            Integrable.mono' (integrable_const (M ^ 2))
              (((hφ.comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hbd _) 2)
          rw [integral_finsetSum _ fun i _ => hint_d i]
          have heq : ∀ i : Fin (k' + 1),
              ∫ x : Fin (k' + 1) → ℝ × ℝ × ℝ, (φ (x i)) ^ 2 ∂(Measure.pi fun _ => Λ) =
              m ^ k' * ∫ y, (φ y) ^ 2 ∂Λ := fun i => by
            simpa [m] using integral_pi_coord Λ i (g := fun y => (φ y) ^ 2)
          simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.factorial_succ]
          push_cast
          have hne : ((k' : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne]
      · match k with
        | 0 => simp
        | 1 =>
          have hemp : (Finset.univ.filter (fun p : Fin 1 × Fin 1 => p.1 ≠ p.2)) = ∅ := by
            ext p; simp [Fin.eq_zero p.1, Fin.eq_zero p.2]
          simp [hemp]
        | k'' + 2 =>
          simp only [show ¬ (k'' + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel]
          have hint_o : ∀ p ∈ Finset.univ.filter (fun p : Fin (k'' + 2) × Fin (k'' + 2) => p.1 ≠ p.2),
              Integrable (fun x : Fin (k'' + 2) → ℝ × ℝ × ℝ => φ (x p.1) * φ (x p.2)) (Measure.pi fun _ => Λ) := fun p _ =>
            Integrable.mono' (integrable_const (M ^ 2))
              (((hφ.comp (measurable_pi_apply p.1)).mul (hφ.comp (measurable_pi_apply p.2))).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_mul, sq]
                exact mul_le_mul (hbd _) (hbd _) (abs_nonneg _) hM)
          rw [integral_finsetSum _ hint_o]
          have heq : ∀ p ∈ Finset.univ.filter (fun p : Fin (k'' + 2) × Fin (k'' + 2) => p.1 ≠ p.2),
              ∫ x : Fin (k'' + 2) → ℝ × ℝ × ℝ, φ (x p.1) * φ (x p.2) ∂(Measure.pi fun _ => Λ) =
              m ^ k'' * μ ^ 2 := fun p hp => by
            have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            simpa [m, μ] using integral_pi_pair Λ hne (g := φ)
          rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun p : Fin (k'' + 2) × Fin (k'' + 2) => p.1 ≠ p.2)).card =
              (k'' + 2) * (k'' + 1) := by
            have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k'' + 2) × Fin (k'' + 2))))
              (p := fun p => p.1 ≠ p.2)
            have hdiag : (Finset.univ.filter (fun p : Fin (k'' + 2) × Fin (k'' + 2) => ¬ p.1 ≠ p.2)).card = k'' + 2 := by
              have hEq : Finset.univ.filter (fun p : Fin (k'' + 2) × Fin (k'' + 2) => ¬ p.1 ≠ p.2) =
                  Finset.univ.image (fun i : Fin (k'' + 2) => (i, i)) := by
                ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image]
                exact ⟨fun h => ⟨p.1, Prod.ext rfl h⟩, fun ⟨i, hi⟩ => by rw [← hi]⟩
              rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
                Finset.card_univ, Fintype.card_fin]
            simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
            have : (k'' + 2) * (k'' + 2) = (k'' + 2) * (k'' + 1) + (k'' + 2) := by ring
            omega
          rw [hcard, Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          have hne1 : ((k'' : ℝ) + 2) ≠ 0 := by positivity
          have hne2 : ((k'' : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne1, hne2]; ring
    simp_rw [hterm]
    have hs1 : Summable (fun k : ℕ =>
        if k = 0 then 0 else ((Nat.factorial (k - 1) : ℝ)⁻¹ * m ^ (k - 1)) * ∫ y, (φ y) ^ 2 ∂Λ) := by
      rw [← summable_nat_add_iff 1]
      exact ((hasSum_inv_factorial_mul_pow m).summable.mul_right (∫ y, (φ y) ^ 2 ∂Λ)).congr fun k => by simp
    have hs2 : Summable (fun k : ℕ =>
        if k < 2 then 0 else ((Nat.factorial (k - 2) : ℝ)⁻¹ * m ^ (k - 2)) * μ ^ 2) := by
      rw [← summable_nat_add_iff 2]
      exact ((hasSum_inv_factorial_mul_pow m).summable.mul_right (μ ^ 2)).congr fun k => by
        have hlt : ¬ (k + 2 < 2) := by omega
        simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]
    rw [hs1.tsum_add hs2]
    have hsum1 : ∑' k : ℕ, (if k = 0 then 0 else ((Nat.factorial (k - 1) : ℝ)⁻¹ * m ^ (k - 1)) * ∫ y, (φ y) ^ 2 ∂Λ) =
        Real.exp m * ∫ y, (φ y) ^ 2 ∂Λ := by
      rw [hs1.tsum_eq_zero_add]
      simp only [↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      rw [tsum_mul_right, (hasSum_inv_factorial_mul_pow m).tsum_eq]
    have hsum2 : ∑' k : ℕ, (if k < 2 then 0 else ((Nat.factorial (k - 2) : ℝ)⁻¹ * m ^ (k - 2)) * μ ^ 2) =
        Real.exp m * μ ^ 2 := by
      have hs2' : Summable (fun k : ℕ =>
          if k + 1 < 2 then 0 else ((Nat.factorial (k + 1 - 2) : ℝ)⁻¹ * m ^ (k + 1 - 2)) * μ ^ 2) :=
        (summable_nat_add_iff 1).mpr hs2
      rw [hs2.tsum_eq_zero_add, hs2'.tsum_eq_zero_add]
      simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, ↓reduceIte, zero_add]
      have hrew : ∀ k : ℕ, (if k + 1 + 1 < 2 then 0 else ((Nat.factorial (k + 1 + 1 - 2) : ℝ)⁻¹ * m ^ (k + 1 + 1 - 2)) * μ ^ 2) =
          ((Nat.factorial k : ℝ)⁻¹ * m ^ k) * μ ^ 2 := fun k => by
        simp [show ¬ (k + 1 + 1 < 2) by omega]
      simp_rw [hrew, tsum_mul_right, (hasSum_inv_factorial_mul_pow m).tsum_eq]
    rw [hsum1, hsum2, mul_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, one_mul]
  rw [hE2]; ring

/-! ## Section 2: Exact Poisson Hellinger Affinity and Le Cam Two-Point Lower Bound -/

/-- Explicit Poisson likelihood ratio `L(ω) = exp(Λ₂(univ) - Λ₁(univ)) ∏_i lam1(X_i) / lam2(X_i)`. -/
noncomputable def poissonLikelihood (Λ₁ Λ₂ : Measure (ℝ × ℝ × ℝ))
    (lam1 lam2 : ℝ × ℝ × ℝ → ℝ) (ω : PPPConfig) : ℝ :=
  Real.exp ((Λ₂ Set.univ).toReal - (Λ₁ Set.univ).toReal) *
    ∏ i : Fin ω.1, (lam1 (ω.2 i) / lam2 (ω.2 i))

lemma measurable_poissonLikelihood (Λ₁ Λ₂ : Measure (ℝ × ℝ × ℝ))
    {lam1 lam2 : ℝ × ℝ × ℝ → ℝ} (hlam1 : Measurable lam1) (hlam2 : Measurable lam2) :
    Measurable (poissonLikelihood Λ₁ Λ₂ lam1 lam2) := by
  refine measurable_of_ppp fun k => ?_
  unfold poissonLikelihood
  exact measurable_const.mul
    (Finset.measurable_prod Finset.univ fun i _ =>
      (hlam1.comp (measurable_pi_apply i)).div (hlam2.comp (measurable_pi_apply i)))

/-- Explicit Radon-Nikodym density of `poissonLaw Λ₁` with respect to `poissonLaw Λ₂`. -/
lemma poissonLaw_withDensity_eq {μ : Measure (ℝ × ℝ × ℝ)} [IsFiniteMeasure μ]
    {lam1 lam2 : ℝ × ℝ × ℝ → ℝ} (hlam1 : Measurable lam1) (hlam2 : Measurable lam2)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (h1_bd : ∀ x, c_lo ≤ lam1 x ∧ lam1 x ≤ c_hi) (h2_bd : ∀ x, c_lo ≤ lam2 x ∧ lam2 x ≤ c_hi) :
    let Λ₁ := μ.withDensity (fun x => ENNReal.ofReal (lam1 x))
    let Λ₂ := μ.withDensity (fun x => ENNReal.ofReal (lam2 x))
    poissonLaw Λ₁ =
      (poissonLaw Λ₂).withDensity (fun ω => ENNReal.ofReal (poissonLikelihood Λ₁ Λ₂ lam1 lam2 ω)) := by
  intro Λ₁ Λ₂
  have hfin1 : IsFiniteMeasure Λ₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h1_bd x).2) ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ne_top μ Set.univ).lt_top⟩
  have hfin2 : IsFiniteMeasure Λ₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h2_bd x).2) ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ne_top μ Set.univ).lt_top⟩
  have hL_meas : Measurable (fun ω => ENNReal.ofReal (poissonLikelihood Λ₁ Λ₂ lam1 lam2 ω)) :=
    (measurable_poissonLikelihood Λ₁ Λ₂ hlam1 hlam2).ennreal_ofReal
  -- Check equality on every measurable set A ⊆ PPPConfig via lintegral of indicator!
  ext A hA
  rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  have h1 : poissonLaw Λ₁ A = ∫⁻ ω, A.indicator (fun _ => (1 : ENNReal)) ω ∂(poissonLaw Λ₁) := by
    rw [lintegral_indicator hA, lintegral_const, one_mul, Measure.restrict_apply_univ]
  rw [h1, lintegral_poissonLaw Λ₁ (measurable_const.indicator hA),
    lintegral_poissonLaw Λ₂ (hL_meas.indicator hA)]
  -- Match each k-slice!
  have hexp_mul : ENNReal.ofReal (Real.exp (-(Λ₂ Set.univ).toReal)) *
      ENNReal.ofReal (Real.exp ((Λ₂ Set.univ).toReal - (Λ₁ Set.univ).toReal)) =
      ENNReal.ofReal (Real.exp (-(Λ₁ Set.univ).toReal)) := by
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add]
    congr 2; ring
  have hslice : ∀ k : ℕ,
      ∫⁻ x : Fin k → ℝ × ℝ × ℝ,
        A.indicator (fun ω => ENNReal.ofReal (poissonLikelihood Λ₁ Λ₂ lam1 lam2 ω)) ⟨k, x⟩
          ∂(Measure.pi fun _ : Fin k => Λ₂) =
      ENNReal.ofReal (Real.exp ((Λ₂ Set.univ).toReal - (Λ₁ Set.univ).toReal)) *
        ∫⁻ x : Fin k → ℝ × ℝ × ℝ, A.indicator (fun _ => (1 : ENNReal)) ⟨k, x⟩
          ∂(Measure.pi fun _ : Fin k => Λ₁) := by
    intro k
    -- First pull out the constant exp(Λ₂ - Λ₁)
    have hpull : ∀ x : Fin k → ℝ × ℝ × ℝ,
        A.indicator (fun ω => ENNReal.ofReal (poissonLikelihood Λ₁ Λ₂ lam1 lam2 ω)) ⟨k, x⟩ =
        ENNReal.ofReal (Real.exp ((Λ₂ Set.univ).toReal - (Λ₁ Set.univ).toReal)) *
          ((∏ i : Fin k, ENNReal.ofReal (lam1 (x i) / lam2 (x i))) *
            A.indicator (fun _ => (1 : ENNReal)) ⟨k, x⟩) := by
      intro x
      by_cases hx : (⟨k, x⟩ : PPPConfig) ∈ A
      · simp only [Set.indicator_of_mem hx, mul_one]
        unfold poissonLikelihood
        rw [ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
          ENNReal.ofReal_prod_of_nonneg (fun i _ => div_nonneg (le_of_lt (lt_of_lt_of_le hc_lo (h1_bd _).1))
            (le_of_lt (lt_of_lt_of_le hc_lo (h2_bd _).1)))]
      · simp [Set.indicator_of_notMem hx]
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    -- Show ∫⁻ x, (∏ i, ofReal (lam1(x i)/lam2(x i))) * g x ∂(Λ₂^k) = ∫⁻ x, g x ∂(Λ₁^k) by induction on k!
    have hpi_wd : ∀ (n : ℕ) (g : (Fin n → ℝ × ℝ × ℝ) → ENNReal), Measurable g →
        ∫⁻ x, (∏ i : Fin n, ENNReal.ofReal (lam1 (x i) / lam2 (x i))) * g x ∂(Measure.pi fun _ : Fin n => Λ₂) =
        ∫⁻ x, g x ∂(Measure.pi fun _ : Fin n => Λ₁) := by
      intro n
      induction n with
      | zero =>
        intro g _
        simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
        have h1 : (Measure.pi fun _ : Fin 0 => Λ₂) = Measure.dirac Fin.elim0 := by
          ext s hs
          by_cases h0 : (Fin.elim0 : Fin 0 → ℝ × ℝ × ℝ) ∈ s
          · have hs_univ : s = Set.univ := by
              ext x; simp only [Set.mem_univ, iff_true]
              have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
              rwa [hx]
            rw [hs_univ, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
              Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply]
          · have hs_emp : s = ∅ := by
              ext x; simp only [Set.mem_empty_iff_false, iff_false]
              have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
              rwa [hx]
            rw [hs_emp, measure_empty, measure_empty]
        have h2 : (Measure.pi fun _ : Fin 0 => Λ₁) = Measure.dirac Fin.elim0 := by
          ext s hs
          by_cases h0 : (Fin.elim0 : Fin 0 → ℝ × ℝ × ℝ) ∈ s
          · have hs_univ : s = Set.univ := by
              ext x; simp only [Set.mem_univ, iff_true]
              have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
              rwa [hx]
            rw [hs_univ, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
              Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply]
          · have hs_emp : s = ∅ := by
              ext x; simp only [Set.mem_empty_iff_false, iff_false]
              have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
              rwa [hx]
            rw [hs_emp, measure_empty, measure_empty]
        rw [h1, h2]
      | succ n ih =>
        intro g hg
        -- Use MeasurePreserving of MeasurableEquiv.piFinSuccAbove (0 : Fin (n + 1))!
        have hmp1 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => Λ₁) 0
        have hmp2 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => Λ₂) 0
        set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × ℝ × ℝ) 0
        have hmeas_lhs : Measurable (fun x : Fin (n + 1) → ℝ × ℝ × ℝ =>
            (∏ i : Fin (n + 1), ENNReal.ofReal (lam1 (x i) / lam2 (x i))) * g x) :=
          (Finset.measurable_prod _ fun i _ =>
            ((hlam1.comp (measurable_pi_apply i)).div (hlam2.comp (measurable_pi_apply i))).ennreal_ofReal).mul hg
        rw [← (hmp2.symm e).map_eq, ← (hmp1.symm e).map_eq,
          lintegral_map hmeas_lhs e.symm.measurable, lintegral_map hg e.symm.measurable]
        rw [lintegral_prod (fun a => (∏ i, ENNReal.ofReal (lam1 (e.symm a i) / lam2 (e.symm a i))) * g (e.symm a))
              (hmeas_lhs.comp e.symm.measurable).aemeasurable,
          lintegral_prod (fun a => g (e.symm a)) (hg.comp e.symm.measurable).aemeasurable]
        -- Inner integral over Fin n → X using ih
        have hinner : ∀ y : ℝ × ℝ × ℝ,
            ∫⁻ z : Fin n → ℝ × ℝ × ℝ,
              (∏ i : Fin (n + 1), ENNReal.ofReal (lam1 (e.symm (y, z) i) / lam2 (e.symm (y, z) i))) *
                g (e.symm (y, z)) ∂(Measure.pi fun _ : Fin n => Λ₂) =
            ENNReal.ofReal (lam1 y / lam2 y) *
              ∫⁻ z : Fin n → ℝ × ℝ × ℝ, g (e.symm (y, z)) ∂(Measure.pi fun _ : Fin n => Λ₁) := by
          intro y
          have hsplit : ∀ z : Fin n → ℝ × ℝ × ℝ,
              (∏ i : Fin (n + 1), ENNReal.ofReal (lam1 (e.symm (y, z) i) / lam2 (e.symm (y, z) i))) *
                g (e.symm (y, z)) =
              ENNReal.ofReal (lam1 y / lam2 y) *
                ((∏ j : Fin n, ENNReal.ofReal (lam1 (z j) / lam2 (z j))) * g (e.symm (y, z))) := by
            intro z
            rw [Fin.prod_univ_succ, mul_assoc]
            simp [e]
          simp_rw [hsplit]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact ih (fun z => g (e.symm (y, z)))
            (hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        simp_rw [hinner]
        -- Outer integral over Λ₂ = μ.withDensity lam2 vs Λ₁ = μ.withDensity lam1!
        have houter_meas : Measurable (fun y : ℝ × ℝ × ℝ =>
            ∫⁻ z : Fin n → ℝ × ℝ × ℝ, g (e.symm (y, z)) ∂(Measure.pi fun _ : Fin n => Λ₁)) :=
          Measurable.lintegral_prod_right' (hg.comp e.symm.measurable)
        have hprod_meas : Measurable (fun y : ℝ × ℝ × ℝ =>
            ENNReal.ofReal (lam1 y / lam2 y) *
              ∫⁻ z : Fin n → ℝ × ℝ × ℝ, g (e.symm (y, z)) ∂(Measure.pi fun _ : Fin n => Λ₁)) :=
          (hlam1.div hlam2).ennreal_ofReal.mul houter_meas
        rw [lintegral_withDensity_eq_lintegral_mul μ hlam2.ennreal_ofReal hprod_meas,
          lintegral_withDensity_eq_lintegral_mul μ hlam1.ennreal_ofReal houter_meas]
        refine lintegral_congr fun y => ?_
        simp only [Pi.mul_apply]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt (lt_of_lt_of_le hc_lo (h2_bd y).1)),
          mul_div_cancel₀ _ (ne_of_gt (lt_of_lt_of_le hc_lo (h2_bd y).1))]
    exact hpi_wd k (fun x => A.indicator (fun _ => (1 : ENNReal)) ⟨k, x⟩)
      ((measurable_const.indicator hA).comp (measurable_pppMk k))
  simp_rw [hslice]
  have hcomm : ∀ k : ℕ,
      ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
        (ENNReal.ofReal (Real.exp ((Λ₂ Set.univ).toReal - (Λ₁ Set.univ).toReal)) *
          ∫⁻ x : Fin k → ℝ × ℝ × ℝ, A.indicator (fun _ => (1 : ENNReal)) ⟨k, x⟩
            ∂(Measure.pi fun _ : Fin k => Λ₁)) =
      ENNReal.ofReal (Real.exp ((Λ₂ Set.univ).toReal - (Λ₁ Set.univ).toReal)) *
        (ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          ∫⁻ x : Fin k → ℝ × ℝ × ℝ, A.indicator (fun _ => (1 : ENNReal)) ⟨k, x⟩
            ∂(Measure.pi fun _ : Fin k => Λ₁)) := fun k => by ring
  simp_rw [hcomm, ENNReal.tsum_mul_left, ← mul_assoc, hexp_mul]

/-- Exact Poisson Hellinger affinity:
`∫ √L d(poissonLaw Λ₂) = exp(-(1/2) ∫ (√lam1 - √lam2)² dμ)`. -/
lemma poissonLaw_hellinger_affinity {μ : Measure (ℝ × ℝ × ℝ)} [IsFiniteMeasure μ]
    {lam1 lam2 : ℝ × ℝ × ℝ → ℝ} (hlam1 : Measurable lam1) (hlam2 : Measurable lam2)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (h1_bd : ∀ x, c_lo ≤ lam1 x ∧ lam1 x ≤ c_hi) (h2_bd : ∀ x, c_lo ≤ lam2 x ∧ lam2 x ≤ c_hi) :
    let Λ₁ := μ.withDensity (fun x => ENNReal.ofReal (lam1 x))
    let Λ₂ := μ.withDensity (fun x => ENNReal.ofReal (lam2 x))
    ∫ ω, Real.sqrt (poissonLikelihood Λ₁ Λ₂ lam1 lam2 ω) ∂(poissonLaw Λ₂) =
      Real.exp (-(1 / 2 : ℝ) * ∫ x, (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 ∂μ) := by
  intro Λ₁ Λ₂
  have hfin1 : IsFiniteMeasure Λ₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h1_bd x).2) ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ne_top μ Set.univ).lt_top⟩
  have hfin2 : IsFiniteMeasure Λ₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h2_bd x).2) ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ne_top μ Set.univ).lt_top⟩
  have hΛ1_eq : (Λ₁ Set.univ).toReal = ∫ x, lam1 x ∂μ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint1 : Integrable lam1 μ := Integrable.mono' (integrable_const c_hi) hlam1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hc_lo (h1_bd x).1))]; exact (h1_bd x).2)
    exact (integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => le_of_lt (lt_of_lt_of_le hc_lo (h1_bd x).1))
      hlam1.aestronglyMeasurable).symm
  have hΛ2_eq : (Λ₂ Set.univ).toReal = ∫ x, lam2 x ∂μ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => le_of_lt (lt_of_lt_of_le hc_lo (h2_bd x).1))
      hlam2.aestronglyMeasurable).symm
  -- Compute ∫⁻ √L dP₂ via lintegral_poissonLaw (avoids needing poly bound on √L since √L ≥ 0!)
  have hL_nn : ∀ ω : PPPConfig, 0 ≤ poissonLikelihood Λ₁ Λ₂ lam1 lam2 ω := fun ω =>
    mul_nonneg (le_of_lt (Real.exp_pos _))
      (Finset.prod_nonneg fun i _ => div_nonneg (le_of_lt (lt_of_lt_of_le hc_lo (h1_bd _).1))
        (le_of_lt (lt_of_lt_of_le hc_lo (h2_bd _).1)))
  have hsqrt_meas : Measurable (fun ω => Real.sqrt (poissonLikelihood Λ₁ Λ₂ lam1 lam2 ω)) :=
    Real.continuous_sqrt.measurable.comp (measurable_poissonLikelihood Λ₁ Λ₂ hlam1 hlam2)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    hsqrt_meas.aestronglyMeasurable]
  rw [lintegral_poissonLaw Λ₂ hsqrt_meas.ennreal_ofReal]
  set I12 : ℝ := ∫ x, Real.sqrt (lam1 x * lam2 x) ∂μ
  have hI12_nn : 0 ≤ I12 := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hcoord : ∫ x, Real.sqrt (lam1 x / lam2 x) ∂Λ₂ = I12 := by
    rw [integral_withDensity_eq_integral_toReal_smul hlam2.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (lt_of_lt_of_le hc_lo (h2_bd x).1))]
    have h2pos : 0 < lam2 x := lt_of_lt_of_le hc_lo (h2_bd x).1
    have h1nn : 0 ≤ lam1 x := le_of_lt (lt_of_lt_of_le hc_lo (h1_bd x).1)
    rw [Real.sqrt_div h1nn, Real.sqrt_mul h1nn]
    have hsq : lam2 x = Real.sqrt (lam2 x) * Real.sqrt (lam2 x) := (Real.mul_self_sqrt (le_of_lt h2pos)).symm
    conv_lhs => rw [hsq]
    have hne : Real.sqrt (lam2 x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2pos)
    field_simp [hne]
    rw [mul_comm, Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hslice : ∀ k : ℕ,
      ∫⁻ x : Fin k → ℝ × ℝ × ℝ,
        ENNReal.ofReal (Real.sqrt (poissonLikelihood Λ₁ Λ₂ lam1 lam2 ⟨k, x⟩))
          ∂(Measure.pi fun _ : Fin k => Λ₂) =
      ENNReal.ofReal (Real.exp (((Λ₂ Set.univ).toReal - (Λ₁ Set.univ).toReal) / 2)) *
        ENNReal.ofReal (I12 ^ k) := by
    intro k
    have hrew : ∀ x : Fin k → ℝ × ℝ × ℝ,
        ENNReal.ofReal (Real.sqrt (poissonLikelihood Λ₁ Λ₂ lam1 lam2 ⟨k, x⟩)) =
        ENNReal.ofReal (Real.exp (((Λ₂ Set.univ).toReal - (Λ₁ Set.univ).toReal) / 2)) *
          ENNReal.ofReal (∏ i : Fin k, Real.sqrt (lam1 (x i) / lam2 (x i))) := by
      intro x
      unfold poissonLikelihood
      rw [Real.sqrt_mul (le_of_lt (Real.exp_pos _)),
        Real.sqrt_eq_rpow, ← Real.exp_mul, mul_one_div,
        ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      congr 2
      -- √(∏ i, a i) = ∏ i, √(a i) for a i ≥ 0
      refine (Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun i _ =>
          div_nonneg (le_of_lt (lt_of_lt_of_le hc_lo (h1_bd _).1))
            (le_of_lt (lt_of_lt_of_le hc_lo (h2_bd _).1)))
        (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)).mpr ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => (Real.mul_self_sqrt
        (div_nonneg (le_of_lt (lt_of_lt_of_le hc_lo (h1_bd _).1))
          (le_of_lt (lt_of_lt_of_le hc_lo (h2_bd _).1)))).symm
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hprod_int : ∫ x : Fin k → ℝ × ℝ × ℝ,
        (∏ i : Fin k, Real.sqrt (lam1 (x i) / lam2 (x i))) ∂(Measure.pi fun _ : Fin k => Λ₂) = I12 ^ k := by
      rw [integral_fintype_prod_eq_prod (f := fun _ y => Real.sqrt (lam1 y / lam2 y))]
      simp [hcoord]
    have hmeas_p : Measurable (fun x : Fin k → ℝ × ℝ × ℝ => ∏ i : Fin k, Real.sqrt (lam1 (x i) / lam2 (x i))) :=
      Finset.measurable_prod _ fun i _ =>
        Real.continuous_sqrt.measurable.comp ((hlam1.comp (measurable_pi_apply i)).div
          (hlam2.comp (measurable_pi_apply i)))
    have hbd_p : Integrable (fun x : Fin k → ℝ × ℝ × ℝ => ∏ i : Fin k, Real.sqrt (lam1 (x i) / lam2 (x i)))
        (Measure.pi fun _ : Fin k => Λ₂) := by
      refine Integrable.mono' (integrable_const ((Real.sqrt (c_hi / c_lo)) ^ k)) hmeas_p.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)]
      have hprod_ind : ∀ s : Finset (Fin k),
          ∏ i ∈ s, Real.sqrt (lam1 (x i) / lam2 (x i)) ≤ (Real.sqrt (c_hi / c_lo)) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          exact Real.sqrt_le_sqrt (div_le_div₀ (le_trans (le_of_lt hc_lo) (le_trans (h1_bd (x a)).1 (h1_bd (x a)).2))
            (h1_bd (x a)).2 hc_lo (h2_bd (x a)).1)
      simpa using hprod_ind Finset.univ
    rw [← ofReal_integral_eq_lintegral_ofReal hbd_p (Filter.Eventually.of_forall fun _ =>
      Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _), hprod_int]
  simp_rw [hslice]
  have hcomm : ∀ k : ℕ,
      ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
        (ENNReal.ofReal (Real.exp (((Λ₂ Set.univ).toReal - (Λ₁ Set.univ).toReal) / 2)) *
          ENNReal.ofReal (I12 ^ k)) =
      ENNReal.ofReal (Real.exp (((Λ₂ Set.univ).toReal - (Λ₁ Set.univ).toReal) / 2)) *
        ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹ * I12 ^ k) := fun k => by
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    congr 1; ring
  simp_rw [hcomm, ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hasSum_inv_factorial_mul_pow I12).summable,
    (hasSum_inv_factorial_mul_pow I12).tsum_eq]
  rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
    ← Real.exp_add, ← Real.exp_add, ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
  congr 1
  -- Compare exponents: -(Λ₂) + (Λ₂ - Λ₁)/2 + I12 = -(1/2) * (Λ₁ + Λ₂ - 2 I12) = -(1/2) ∫ (√lam1 - √lam2)² dμ!
  have hint1 : Integrable lam1 μ := Integrable.mono' (integrable_const c_hi) hlam1.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hc_lo (h1_bd x).1))]; exact (h1_bd x).2)
  have hint2 : Integrable lam2 μ := Integrable.mono' (integrable_const c_hi) hlam2.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hc_lo (h2_bd x).1))]; exact (h2_bd x).2)
  have hint12 : Integrable (fun x => Real.sqrt (lam1 x * lam2 x)) μ :=
    Integrable.mono' (integrable_const c_hi) (Real.continuous_sqrt.measurable.comp (hlam1.mul hlam2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt (lam1 x * lam2 x) ≤ Real.sqrt (c_hi * c_hi) :=
              Real.sqrt_le_sqrt (mul_le_mul (h1_bd x).2 (h2_bd x).2
                (le_of_lt (lt_of_lt_of_le hc_lo (h2_bd x).1))
                (le_trans (le_of_lt hc_lo) (le_trans (h1_bd x).1 (h1_bd x).2)))
          _ = c_hi := Real.sqrt_mul_self (le_trans (le_of_lt hc_lo) (le_trans (h1_bd x).1 (h1_bd x).2)))
  have hsq_int : ∫ x, (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 ∂μ =
      (∫ x, lam1 x ∂μ) + (∫ x, lam2 x ∂μ) - 2 * I12 := by
    have hpt : (fun x => (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2) =
        fun x => (lam1 x + lam2 x) - 2 * Real.sqrt (lam1 x * lam2 x) := by
      funext x
      have h1nn : 0 ≤ lam1 x := le_of_lt (lt_of_lt_of_le hc_lo (h1_bd x).1)
      have h2nn : 0 ≤ lam2 x := le_of_lt (lt_of_lt_of_le hc_lo (h2_bd x).1)
      rw [sub_sq, Real.sq_sqrt h1nn, Real.sq_sqrt h2nn, Real.sqrt_mul h1nn]; ring
    have hadd_int : Integrable (fun x => lam1 x + lam2 x) μ := hint1.add hint2
    rw [hpt, integral_sub hadd_int (hint12.const_mul 2), integral_add hint1 hint2,
      integral_const_mul]
  rw [hsq_int, hΛ1_eq, hΛ2_eq]; ring

/-- Le Cam two-point Hellinger lower bound for inhomogeneous Poisson point processes:
for any nonnegative measurable losses `d₁, d₂` with `∀ ω, Δ ≤ d₁ ω + d₂ ω`,
`(Δ / 2) * exp(- ∫ (√lam1 - √lam2)² dμ) ≤ E₁[d₁] + E₂[d₂]`. -/
lemma poissonLaw_leCam_hellinger {μ : Measure (ℝ × ℝ × ℝ)} [IsFiniteMeasure μ]
    {lam1 lam2 : ℝ × ℝ × ℝ → ℝ} (hlam1 : Measurable lam1) (hlam2 : Measurable lam2)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (h1_bd : ∀ x, c_lo ≤ lam1 x ∧ lam1 x ≤ c_hi) (h2_bd : ∀ x, c_lo ≤ lam2 x ∧ lam2 x ≤ c_hi)
    {d₁ d₂ : PPPConfig → ℝ} (hd₁ : Measurable d₁) (_hd₂ : Measurable d₂)
    (hd₁_nn : ∀ ω, 0 ≤ d₁ ω) (hd₂_nn : ∀ ω, 0 ≤ d₂ ω)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (htri : ∀ ω, Δ ≤ d₁ ω + d₂ ω) :
    let Λ₁ := μ.withDensity (fun x => ENNReal.ofReal (lam1 x))
    let Λ₂ := μ.withDensity (fun x => ENNReal.ofReal (lam2 x))
    ENNReal.ofReal ((Δ / 2) * Real.exp (- ∫ x, (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 ∂μ)) ≤
      (∫⁻ ω, ENNReal.ofReal (d₁ ω) ∂(poissonLaw Λ₁)) +
      (∫⁻ ω, ENNReal.ofReal (d₂ ω) ∂(poissonLaw Λ₂)) := by
  intro Λ₁ Λ₂
  have hfin1 : IsFiniteMeasure Λ₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h1_bd x).2) ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ne_top μ Set.univ).lt_top⟩
  have hfin2 : IsFiniteMeasure Λ₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h2_bd x).2) ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ne_top μ Set.univ).lt_top⟩
  set L : PPPConfig → ℝ := poissonLikelihood Λ₁ Λ₂ lam1 lam2
  have hL_meas : Measurable L := measurable_poissonLikelihood Λ₁ Λ₂ hlam1 hlam2
  have hL_nn : ∀ ω, 0 ≤ L ω := fun ω =>
    mul_nonneg (le_of_lt (Real.exp_pos _))
      (Finset.prod_nonneg fun i _ => div_nonneg (le_of_lt (lt_of_lt_of_le hc_lo (h1_bd _).1))
        (le_of_lt (lt_of_lt_of_le hc_lo (h2_bd _).1)))
  have hP1_eq := poissonLaw_withDensity_eq (μ := μ) hlam1 hlam2 hc_lo h1_bd h2_bd
  -- Key Cauchy-Schwarz step: (∫ √L dP₂)^2 ≤ 2 * ∫ min(1, L) dP₂!
  have hL_int : Integrable L (poissonLaw Λ₂) := by
    refine ⟨hL_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∫⁻ ω, ‖L ω‖ₑ ∂(poissonLaw Λ₂) = (poissonLaw Λ₁) Set.univ := by
      rw [hP1_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine lintegral_congr fun ω => by rw [← ofReal_norm, Real.norm_of_nonneg (hL_nn ω)]
    rw [heq, poissonLaw_univ]; exact ENNReal.one_lt_top
  have hL_mean : ∫ ω, L ω ∂(poissonLaw Λ₂) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hL_nn) hL_meas.aestronglyMeasurable]
    have heq : ∫⁻ ω, ENNReal.ofReal (L ω) ∂(poissonLaw Λ₂) = (poissonLaw Λ₁) Set.univ := by
      rw [hP1_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [heq, poissonLaw_univ]; simp
  have hmin_int : Integrable (fun ω => min 1 (L ω)) (poissonLaw Λ₂) :=
    Integrable.mono' (integrable_const 1) (measurable_const.min hL_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (le_min zero_le_one (hL_nn ω))]; exact min_le_left _ _)
  have hmax_int : Integrable (fun ω => max 1 (L ω)) (poissonLaw Λ₂) :=
    Integrable.mono' ((integrable_const 1).add hL_int) (measurable_const.max hL_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
        show max 1 (L ω) ≤ 1 + L ω
        exact max_le (by linarith [hL_nn ω]) (by linarith))
  have hsqrt_int : Integrable (fun ω => Real.sqrt (L ω)) (poissonLaw Λ₂) :=
    Integrable.mono' ((integrable_const 1).add hL_int)
      (Real.continuous_sqrt.measurable.comp hL_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have h1 : Real.sqrt (L ω) ≤ 1 + L ω := by
          have := sq_nonneg (Real.sqrt (L ω) - 1)
          nlinarith [Real.sq_sqrt (hL_nn ω)]
        exact h1)
  have hCS : (∫ ω, Real.sqrt (L ω) ∂(poissonLaw Λ₂)) ^ 2 ≤
      2 * ∫ ω, min 1 (L ω) ∂(poissonLaw Λ₂) := by
    set A := ∫ ω, min 1 (L ω) ∂(poissonLaw Λ₂)
    set B := ∫ ω, max 1 (L ω) ∂(poissonLaw Λ₂)
    set C := ∫ ω, Real.sqrt (L ω) ∂(poissonLaw Λ₂)
    have hA0 : 0 ≤ A := integral_nonneg fun ω => le_min zero_le_one (hL_nn ω)
    have hB_le : B ≤ 2 := by
      calc B = ∫ ω, max 1 (L ω) ∂(poissonLaw Λ₂) := rfl
        _ ≤ ∫ ω, (1 + L ω) ∂(poissonLaw Λ₂) :=
            integral_mono hmax_int ((integrable_const 1).add hL_int) fun ω =>
              max_le (by linarith [hL_nn ω]) (by linarith)
        _ = (∫ _, (1 : ℝ) ∂(poissonLaw Λ₂)) + ∫ ω, L ω ∂(poissonLaw Λ₂) :=
            integral_add (integrable_const 1) hL_int
        _ = 1 + 1 := by simp [Measure.real, hL_mean]
        _ = 2 := by norm_num
    -- For every t : ℝ, 0 ≤ ∫ (t √(min 1 L) - √(max 1 L))^2 = t^2 A - 2 t C + B
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
      intro t
      have hpt : ∀ ω, 0 ≤ t ^ 2 * min 1 (L ω) - 2 * t * Real.sqrt (L ω) + max 1 (L ω) := by
        intro ω
        have hmul : Real.sqrt (min 1 (L ω)) * Real.sqrt (max 1 (L ω)) = Real.sqrt (L ω) := by
          rw [← Real.sqrt_mul (le_min zero_le_one (hL_nn ω)), min_mul_max, one_mul]
        have hs1 : (Real.sqrt (min 1 (L ω))) ^ 2 = min 1 (L ω) :=
          Real.sq_sqrt (le_min zero_le_one (hL_nn ω))
        have hs2 : (Real.sqrt (max 1 (L ω))) ^ 2 = max 1 (L ω) :=
          Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))
        have hid : t ^ 2 * min 1 (L ω) - 2 * t * Real.sqrt (L ω) + max 1 (L ω) =
            (t * Real.sqrt (min 1 (L ω)) - Real.sqrt (max 1 (L ω))) ^ 2 := by
          rw [sub_sq, mul_pow, hs1, hs2]; linear_combination 2 * t * hmul
        rw [hid]; exact sq_nonneg _
      have hint_q : 0 ≤ ∫ ω, (t ^ 2 * min 1 (L ω) - 2 * t * Real.sqrt (L ω) + max 1 (L ω)) ∂(poissonLaw Λ₂) :=
        integral_nonneg hpt
      have hsub_int : Integrable (fun ω => t ^ 2 * min 1 (L ω) - 2 * t * Real.sqrt (L ω)) (poissonLaw Λ₂) :=
        (hmin_int.const_mul (t ^ 2)).sub (hsqrt_int.const_mul (2 * t))
      rw [integral_add hsub_int hmax_int,
        integral_sub (hmin_int.const_mul (t ^ 2)) (hsqrt_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hint_q
      exact hint_q
    have hCA : C ^ 2 ≤ A * B := by
      by_cases hA : A = 0
      · have hC0 : C = 0 := by
          by_contra hne
          have hq := hquad ((B + 1) / (2 * C))
          rw [hA, mul_zero, zero_sub] at hq
          have : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hne]
          linarith
        rw [hC0, hA]; norm_num
      · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
        have hq := hquad (C / A)
        have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
          field_simp [ne_of_gt hApos]; ring
        rw [hsimp] at hq
        have := (div_le_iff₀ hApos).mp (by linarith : C ^ 2 / A ≤ B)
        linarith
    calc C ^ 2 ≤ A * B := hCA
      _ ≤ A * 2 := mul_le_mul_of_nonneg_left hB_le hA0
      _ = 2 * A := mul_comm _ _
  -- Combine with exact Hellinger affinity!
  have haff := poissonLaw_hellinger_affinity (μ := μ) hlam1 hlam2 hc_lo h1_bd h2_bd
  have hmin_ge : (1 / 2 : ℝ) * Real.exp (- ∫ x, (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 ∂μ) ≤
      ∫ ω, min 1 (L ω) ∂(poissonLaw Λ₂) := by
    have hsq : (Real.exp (-(1 / 2 : ℝ) * ∫ x, (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 ∂μ)) ^ 2 =
        Real.exp (- ∫ x, (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 ∂μ) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [haff, hsq] at hCS
    linarith
  -- Now bound E₁[d₁] + E₂[d₂] ≥ ∫ min(1, L) * (d₁ + d₂) dP₂ ≥ Δ * ∫ min(1, L) dP₂!
  rw [hP1_eq, lintegral_withDensity_eq_lintegral_mul (poissonLaw Λ₂) hL_meas.ennreal_ofReal hd₁.ennreal_ofReal]
  rw [← lintegral_add_left (hL_meas.ennreal_ofReal.mul hd₁.ennreal_ofReal)]
  have hpt_le : ∀ ω : PPPConfig,
      ENNReal.ofReal (Δ * min 1 (L ω)) ≤
        (fun ω => ENNReal.ofReal (L ω)) ω * ENNReal.ofReal (d₁ ω) + ENNReal.ofReal (d₂ ω) := by
    intro ω
    rw [← ENNReal.ofReal_mul (hL_nn ω), ← ENNReal.ofReal_add (mul_nonneg (hL_nn ω) (hd₁_nn ω)) (hd₂_nn ω)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm1 : min 1 (L ω) ≤ L ω := min_le_right _ _
    have hm2 : min 1 (L ω) ≤ 1 := min_le_left _ _
    have hmnn : 0 ≤ min 1 (L ω) := le_min zero_le_one (hL_nn ω)
    calc Δ * min 1 (L ω) ≤ (d₁ ω + d₂ ω) * min 1 (L ω) := mul_le_mul_of_nonneg_right (htri ω) hmnn
      _ = d₁ ω * min 1 (L ω) + d₂ ω * min 1 (L ω) := by ring
      _ ≤ d₁ ω * L ω + d₂ ω * 1 := add_le_add (mul_le_mul_of_nonneg_left hm1 (hd₁_nn ω))
            (mul_le_mul_of_nonneg_left hm2 (hd₂_nn ω))
      _ = L ω * d₁ ω + d₂ ω := by ring
  calc ENNReal.ofReal ((Δ / 2) * Real.exp (- ∫ x, (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 ∂μ))
      = ENNReal.ofReal (Δ * ((1 / 2 : ℝ) * Real.exp (- ∫ x, (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 ∂μ))) := by
        congr 1; ring
    _ ≤ ENNReal.ofReal (Δ * ∫ ω, min 1 (L ω) ∂(poissonLaw Λ₂)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmin_ge hΔ)
    _ = ENNReal.ofReal (∫ ω, Δ * min 1 (L ω) ∂(poissonLaw Λ₂)) := by rw [integral_const_mul]
    _ = ∫⁻ ω, ENNReal.ofReal (Δ * min 1 (L ω)) ∂(poissonLaw Λ₂) :=
        ofReal_integral_eq_lintegral_ofReal (hmin_int.const_mul Δ)
          (Filter.Eventually.of_forall fun ω => mul_nonneg hΔ (le_min zero_le_one (hL_nn ω)))
    _ ≤ ∫⁻ ω, ((fun ω => ENNReal.ofReal (L ω)) ω * ENNReal.ofReal (d₁ ω) + ENNReal.ofReal (d₂ ω))
          ∂(poissonLaw Λ₂) := lintegral_mono hpt_le

/-- Helper: `baseObsMeasure T U` is finite with total mass `ENNReal.ofReal (U - T)` (`T ≤ U`). -/
lemma baseObsMeasure_univ {T U : ℝ} (_hTU : T ≤ U) :
    baseObsMeasure T U Set.univ = ENNReal.ofReal (U - T) := by
  unfold baseObsMeasure
  rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  have hpi : ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [hpi, mul_one, mul_one]

lemma baseObsMeasure_isFinite {T U : ℝ} (hTU : T ≤ U) : IsFiniteMeasure (baseObsMeasure T U) :=
  ⟨by rw [baseObsMeasure_univ hTU]; exact ENNReal.ofReal_lt_top⟩

/-- Specialized Le Cam Hellinger lower bound for `poissonObsMeasure S b hb n ρ₁ B₁` vs
`poissonObsMeasure S b hb n ρ₂ B₂` under a uniform pointwise bound `|R₁ - R₂| ≤ δR`. -/
lemma poissonObsMeasure_leCam_of_sup_diff (S : MinimaxSetup) {b n : ℝ} (hb : 0 < b) (hn : 0 < n)
    {ρ₁ ρ₂ : Measure (ℝ × Vec3)} {B₁ B₂ : ℝ → ℝ → ℝ → ℝ}
    (hB₁_meas : Measurable (fun x : ℝ × ℝ × ℝ => B₁ x.1 x.2.1 x.2.2))
    (hB₂_meas : Measurable (fun x : ℝ × ℝ × ℝ => B₂ x.1 x.2.1 x.2.2))
    (hρ₁ : IsCompactJointMeasure S.lamMin S.lamMax S.V ρ₁)
    (hρ₂ : IsCompactJointMeasure S.lamMin S.lamMax S.V ρ₂)
    {c_lo c_hi δR : ℝ} (hc_lo : 0 < c_lo) (hδR : 0 ≤ δR)
    (hR1_bd : ∀ x : ℝ × ℝ × ℝ,
      c_lo ≤ recoilSpectrumPhase B₁ ρ₁ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 ∧
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 ≤ c_hi)
    (hR2_bd : ∀ x : ℝ × ℝ × ℝ,
      c_lo ≤ recoilSpectrumPhase B₂ ρ₂ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 ∧
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 ≤ c_hi)
    (hdiff : ∀ x : ℝ × ℝ × ℝ,
      |recoilSpectrumPhase B₁ ρ₁ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 -
       recoilSpectrumPhase B₂ ρ₂ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2| ≤ δR)
    {d₁ d₂ : PPPConfig → ℝ} (hd₁ : Measurable d₁) (hd₂ : Measurable d₂)
    (hd₁_nn : ∀ ω, 0 ≤ d₁ ω) (hd₂_nn : ∀ ω, 0 ≤ d₂ ω)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (htri : ∀ ω, Δ ≤ d₁ ω + d₂ ω) :
    ENNReal.ofReal ((Δ / 2) * Real.exp (-(S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * c_lo))) ≤
      (∫⁻ ω, ENNReal.ofReal (d₁ ω) ∂(poissonObsMeasure S b hb n ρ₁ B₁)) +
      (∫⁻ ω, ENNReal.ofReal (d₂ ω) ∂(poissonObsMeasure S b hb n ρ₂ B₂)) := by
  have : IsFiniteMeasure (baseObsMeasure S.T S.U) := baseObsMeasure_isFinite (le_of_lt S.hTU)
  have hmeas_sig : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure S.lamMin S.lamMax S.V ρ →
      Measurable (fun x : ℝ × ℝ × ℝ => ∫ p, recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) x.2.1 x.2.2‖ ^ 2) ∂ρ) := by
    intro ρ hρ
    have : IsFiniteMeasure ρ := hρ.isFinite
    have hvc : Continuous (fun q : ℝ × ℝ => twoCycleVel (S.toTwoCycle b hb) q.1 q.2) := by
      unfold twoCycleVel; fun_prop
    have hmeas_k : Measurable (fun xp : (ℝ × ℝ × ℝ) × (ℝ × Vec3) =>
        recoilKernel xp.1.1 (xp.2.1 * ‖xp.2.2 - twoCycleVel (S.toTwoCycle b hb) xp.1.2.1 xp.1.2.2‖ ^ 2)) :=
      measurable_recoilKernel.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).mul
          ((((measurable_snd.comp measurable_snd).sub (hvc.measurable.comp (measurable_snd.comp measurable_fst))).norm).pow_const 2)))
    exact hmeas_k.stronglyMeasurable.integral_prod_right.measurable
  set lam1 : ℝ × ℝ × ℝ → ℝ := fun x =>
    n * S.p (x.2.1, x.2.2) * S.A x * recoilSpectrumPhase B₁ ρ₁ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2
  set lam2 : ℝ × ℝ × ℝ → ℝ := fun x =>
    n * S.p (x.2.1, x.2.2) * S.A x * recoilSpectrumPhase B₂ ρ₂ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2
  have hlam1_meas : Measurable lam1 :=
    ((measurable_const.mul (S.hp_meas.comp measurable_snd)).mul S.hA_meas).mul
      (hB₁_meas.add (hmeas_sig ρ₁ hρ₁))
  have hlam2_meas : Measurable lam2 :=
    ((measurable_const.mul (S.hp_meas.comp measurable_snd)).mul S.hA_meas).mul
      (hB₂_meas.add (hmeas_sig ρ₂ hρ₂))
  have hpMax_pos : 0 < S.pMax := lt_of_lt_of_le S.hpMin (le_trans (S.hp_bounds 0 0).1 (S.hp_bounds 0 0).2)
  have hAMax_pos : 0 < S.AMax := lt_of_lt_of_le S.hAMin (le_trans (S.hA_bounds 0 0 0).1 (S.hA_bounds 0 0 0).2)
  have h1_bd : ∀ x, n * S.pMin * S.AMin * c_lo ≤ lam1 x ∧ lam1 x ≤ n * S.pMax * S.AMax * c_hi := by
    intro x
    have hp := S.hp_bounds x.2.1 x.2.2
    have hA := S.hA_bounds x.1 x.2.1 x.2.2
    have hR := hR1_bd x
    have hc_hi_nn : 0 ≤ c_hi := le_trans (le_of_lt hc_lo) (le_trans hR.1 hR.2)
    have := S.hpMin; have := S.hAMin
    constructor
    · exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hp.1 (le_of_lt hn)) hA.1 (le_of_lt S.hAMin)
          (mul_nonneg (le_of_lt hn) (le_trans (le_of_lt S.hpMin) hp.1)))
        hR.1 (le_of_lt hc_lo) (mul_nonneg (mul_nonneg (le_of_lt hn) (le_trans (le_of_lt S.hpMin) hp.1))
          (le_trans (le_of_lt S.hAMin) hA.1))
    · exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hp.2 (le_of_lt hn)) hA.2
          (le_trans (le_of_lt S.hAMin) hA.1) (by positivity))
        hR.2 (le_trans (le_of_lt hc_lo) hR.1) (by positivity)
  have h2_bd : ∀ x, n * S.pMin * S.AMin * c_lo ≤ lam2 x ∧ lam2 x ≤ n * S.pMax * S.AMax * c_hi := by
    intro x
    have hp := S.hp_bounds x.2.1 x.2.2
    have hA := S.hA_bounds x.1 x.2.1 x.2.2
    have hR := hR2_bd x
    have := S.hpMin; have := S.hAMin
    constructor
    · exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hp.1 (le_of_lt hn)) hA.1 (le_of_lt S.hAMin)
          (mul_nonneg (le_of_lt hn) (le_trans (le_of_lt S.hpMin) hp.1)))
        hR.1 (le_of_lt hc_lo) (mul_nonneg (mul_nonneg (le_of_lt hn) (le_trans (le_of_lt S.hpMin) hp.1))
          (le_trans (le_of_lt S.hAMin) hA.1))
    · exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hp.2 (le_of_lt hn)) hA.2
          (le_trans (le_of_lt S.hAMin) hA.1) (by positivity))
        hR.2 (le_trans (le_of_lt hc_lo) hR.1) (by positivity)
  have hlc := poissonLaw_leCam_hellinger (μ := baseObsMeasure S.T S.U) hlam1_meas hlam2_meas
    (by have := S.hpMin; have := S.hAMin; positivity : 0 < n * S.pMin * S.AMin * c_lo) h1_bd h2_bd hd₁ hd₂ hd₁_nn hd₂_nn hΔ htri
  -- Bound ∫ (√lam1 - √lam2)² d(baseObsMeasure S.T S.U) ≤ (S.U - S.T) * n * S.pMax * S.AMax * δR² / (4 * c_lo)
  have hint_le : ∫ x, (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 ∂(baseObsMeasure S.T S.U) ≤
      (S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * c_lo) := by
    have hpt : ∀ x : ℝ × ℝ × ℝ,
        (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 ≤ n * S.pMax * S.AMax * δR ^ 2 / (4 * c_lo) := by
      intro x
      set w := n * S.p (x.2.1, x.2.2) * S.A x
      have hw_pos : 0 < w := by
        have hp := (S.hp_bounds x.2.1 x.2.2).1
        have hA := (S.hA_bounds x.1 x.2.1 x.2.2).1
        have : 0 < S.p (x.2.1, x.2.2) := lt_of_lt_of_le S.hpMin hp
        have : 0 < S.A x := lt_of_lt_of_le S.hAMin hA
        positivity
      have hw_le : w ≤ n * S.pMax * S.AMax := by
        have hp := S.hp_bounds x.2.1 x.2.2
        have hA := S.hA_bounds x.1 x.2.1 x.2.2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp.2 (le_of_lt hn)) hA.2
          (le_trans (le_of_lt S.hAMin) hA.1) (by positivity)
      set R₁ := recoilSpectrumPhase B₁ ρ₁ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2
      set R₂ := recoilSpectrumPhase B₂ ρ₂ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2
      have hR1_pos : 0 < R₁ := lt_of_lt_of_le hc_lo (hR1_bd x).1
      have hR2_pos : 0 < R₂ := lt_of_lt_of_le hc_lo (hR2_bd x).1
      have hsum_ge : 2 * Real.sqrt c_lo ≤ Real.sqrt R₁ + Real.sqrt R₂ := by
        have := Real.sqrt_le_sqrt (hR1_bd x).1
        have := Real.sqrt_le_sqrt (hR2_bd x).1
        linarith
      have hsum_pos : 0 < Real.sqrt R₁ + Real.sqrt R₂ := by positivity
      have hdiff_sqrt : |Real.sqrt R₁ - Real.sqrt R₂| ≤ δR / (2 * Real.sqrt c_lo) := by
        have hmul : (Real.sqrt R₁ - Real.sqrt R₂) * (Real.sqrt R₁ + Real.sqrt R₂) = R₁ - R₂ := by
          have := Real.sq_sqrt (le_of_lt hR1_pos)
          have := Real.sq_sqrt (le_of_lt hR2_pos)
          nlinarith
        have habs : |Real.sqrt R₁ - Real.sqrt R₂| * (Real.sqrt R₁ + Real.sqrt R₂) = |R₁ - R₂| := by
          rw [← abs_of_pos hsum_pos, ← abs_mul, hmul]
        calc |Real.sqrt R₁ - Real.sqrt R₂| = |R₁ - R₂| / (Real.sqrt R₁ + Real.sqrt R₂) := by
              rw [eq_div_iff (ne_of_gt hsum_pos)]; exact habs
          _ ≤ δR / (2 * Real.sqrt c_lo) :=
              div_le_div₀ hδR (hdiff x) (by positivity) hsum_ge
      have hsq_R : (Real.sqrt R₁ - Real.sqrt R₂) ^ 2 ≤ δR ^ 2 / (4 * c_lo) := by
        calc (Real.sqrt R₁ - Real.sqrt R₂) ^ 2 = |Real.sqrt R₁ - Real.sqrt R₂| ^ 2 := (sq_abs _).symm
          _ ≤ (δR / (2 * Real.sqrt c_lo)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff_sqrt 2
          _ = δR ^ 2 / (4 * c_lo) := by
              rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hc_lo)]; ring
      have hlam_eq : (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 = w * (Real.sqrt R₁ - Real.sqrt R₂) ^ 2 := by
        change (Real.sqrt (w * R₁) - Real.sqrt (w * R₂)) ^ 2 = _
        rw [Real.sqrt_mul (le_of_lt hw_pos), Real.sqrt_mul (le_of_lt hw_pos), ← mul_sub, mul_pow,
          Real.sq_sqrt (le_of_lt hw_pos)]
      rw [hlam_eq]
      calc w * (Real.sqrt R₁ - Real.sqrt R₂) ^ 2
          ≤ (n * S.pMax * S.AMax) * (δR ^ 2 / (4 * c_lo)) :=
            mul_le_mul hw_le hsq_R (sq_nonneg _) (by positivity)
        _ = n * S.pMax * S.AMax * δR ^ 2 / (4 * c_lo) := by ring
    have hint_lhs : Integrable (fun x => (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2)
        (baseObsMeasure S.T S.U) :=
      Integrable.mono' (integrable_const (n * S.pMax * S.AMax * δR ^ 2 / (4 * c_lo)))
        (((Real.continuous_sqrt.measurable.comp hlam1_meas).sub
          (Real.continuous_sqrt.measurable.comp hlam2_meas)).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
    calc ∫ x, (Real.sqrt (lam1 x) - Real.sqrt (lam2 x)) ^ 2 ∂(baseObsMeasure S.T S.U)
        ≤ ∫ _, (n * S.pMax * S.AMax * δR ^ 2 / (4 * c_lo)) ∂(baseObsMeasure S.T S.U) :=
          integral_mono hint_lhs (integrable_const _) hpt
      _ = (S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * c_lo) := by
          rw [integral_const, smul_eq_mul, Measure.real, baseObsMeasure_univ (le_of_lt S.hTU),
            ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt S.hTU))]
          ring
  refine le_trans ?_ hlc
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have : -(S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * c_lo) =
      -((S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * c_lo)) := by ring
  rw [this]; exact neg_le_neg hint_le

/-! ## Section 3: Unbiased Poisson Mass-Moment Estimators (`momentHat`) -/

/-- Energy weight `w_k(E)` extracting `q^k` (if `T = 0`) or `q^k - T q^{k-1}` (if `T > 0`). -/
noncomputable def momentEnergyWeight (T : ℝ) (k : ℕ) (E : ℝ) : ℝ :=
  if T = 0 then ((k : ℝ) + 1 / 2) * E ^ ((k : ℝ) - 1 / 2)
  else thresholdWeight (Polynomial.X ^ (k - 1) * (Polynomial.X - Polynomial.C T)) E

open Classical in
/-- Real phase weight `φ_k(α, δ)` implementing the `(k, k)` anti-solar oblique Keplerian
projection `keplerProj M k k k` (or direct Fourier mode when `M` is affine). -/
noncomputable def momentPhaseKernel (M : ℝ → ℝ) (k : ℕ) (α δ : ℝ) : ℝ :=
  if ∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂ then
    ((Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) -
      (fourierCoeff2Pi (clockHarmonic M k) k / (l2NormSq2Pi (clockResidual M k k) : ℂ)) *
        starRingEnd ℂ (clockResidual M k k α)) *
      Complex.exp (-Complex.I * (k : ℂ) * (δ : ℂ))).re
  else
    (Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) *
      Complex.exp (-Complex.I * (k : ℂ) * (δ : ℂ))).re

/-- Full Poisson weight function `ψ_k(E, α, δ)` for unbiased estimation of `μ_k = ∫ λ^k dρ`. -/
noncomputable def momentWeightFn (S : MinimaxSetup) (b : ℝ) (hb : 0 < b) (n : ℝ) (k : ℕ)
    (x : ℝ × ℝ × ℝ) : ℝ :=
  if x.1 ∈ Set.Icc S.T S.U then
    (momentEnergyWeight S.T k x.1 * momentPhaseKernel S.Mclock k x.2.1 x.2.2) /
      (n * S.p (x.2.1, x.2.2) * S.A x * ((S.toTwoCycle b hb).Cminus) ^ k)
  else 0

/-- Unbiased linear Poisson mass-moment estimator `μHat_k(ω)` for `k ≥ 1`. -/
noncomputable def momentHat (S : MinimaxSetup) (b : ℝ) (hb : 0 < b) (n : ℝ) (k : ℕ)
    (ω : PPPConfig) : ℝ :=
  linearStat (momentWeightFn S b hb n k) ω

lemma momentPhaseKernel_continuous (M : ℝ → ℝ) (hM : SmoothDegreeOneLift M) (k : ℕ) :
    Continuous (fun q : ℝ × ℝ => momentPhaseKernel M k q.1 q.2) := by
  unfold momentPhaseKernel
  split_ifs
  · have hr_cont : Continuous (clockResidual M k k) := by
      unfold clockResidual
      exact (clockHarmonic_smooth hM k).continuous.sub
        (continuous_finsetSum _ fun _ _ => continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    exact Complex.continuous_re.comp
      ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).sub
        (continuous_const.mul (Complex.continuous_conj.comp (hr_cont.comp continuous_fst)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))))
  · exact Complex.continuous_re.comp
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))

lemma momentPhaseKernel_periodic (M : ℝ → ℝ) (hM : SmoothDegreeOneLift M) (k : ℕ) :
    (∀ α δ, momentPhaseKernel M k (α + 2 * Real.pi) δ = momentPhaseKernel M k α δ) ∧
    (∀ α δ, momentPhaseKernel M k α (δ + 2 * Real.pi) = momentPhaseKernel M k α δ) := by
  have hexp_per : ∀ (m : ℕ) (x : ℝ),
      Complex.exp (-Complex.I * (m : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) := fun m x => by
    have h1 : Complex.exp (-Complex.I * (m : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) *
          Complex.exp ((-(m : ℤ) : ℤ) * (2 * Real.pi * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hr_per : ∀ α, clockResidual M k k (α + 2 * Real.pi) = clockResidual M k k α := by
    intro α; unfold clockResidual
    rw [clockHarmonic_periodic hM k α]
    congr 1; refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    have h1 : Complex.exp (Complex.I * (l : ℂ) * ((α + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (l : ℂ) * (α : ℂ)) * Complex.exp ((l : ℤ) * (2 * Real.pi * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  constructor
  · intro α δ; unfold momentPhaseKernel; split_ifs
    · rw [hexp_per k α, hr_per α]
    · rw [hexp_per k α]
  · intro α δ; unfold momentPhaseKernel; split_ifs
    · rw [hexp_per k δ]
    · rw [hexp_per k δ]

lemma momentPhaseKernel_bdd (M : ℝ → ℝ) (hM : SmoothDegreeOneLift M) (k : ℕ) :
    ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ α δ, |momentPhaseKernel M k α δ| ≤ Mφ := by
  obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (momentPhaseKernel_continuous M hM k).continuousOn
  refine ⟨max 0 Mφ, le_max_left _ _, fun α δ => ?_⟩
  have hper := momentPhaseKernel_periodic M hM k
  have hred : ∀ (f : ℝ → ℝ), Function.Periodic f (2 * Real.pi) → ∀ t, ∃ t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f t = f t' := by
    intro f hf t
    set n : ℤ := Int.floor (t / (2 * Real.pi))
    refine ⟨t - (n : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · have := Int.floor_le (t / (2 * Real.pi))
      have hpi : 0 < 2 * Real.pi := by positivity
      have := (le_div_iff₀ hpi).mp this
      linarith
    · have := Int.lt_floor_add_one (t / (2 * Real.pi))
      have hpi : 0 < 2 * Real.pi := by positivity
      have := (div_lt_iff₀ hpi).mp this
      linarith
    · have ht : t = (t - (n : ℝ) * (2 * Real.pi)) + (n : ℝ) * (2 * Real.pi) := by ring
      conv_lhs => rw [ht]
      exact hf.int_mul n _
  obtain ⟨α', hα', hα_eq⟩ := hred (fun t => momentPhaseKernel M k t δ) (fun t => hper.1 t δ) α
  obtain ⟨δ', hδ', hδ_eq⟩ := hred (fun t => momentPhaseKernel M k α' t) (fun t => hper.2 α' t) δ
  rw [hα_eq, hδ_eq]
  exact le_trans (by simpa [Real.norm_eq_abs] using hMφ (α', δ') ⟨hα', hδ'⟩) (le_max_right _ _)

lemma momentEnergyWeight_continuousOn {T U : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (momentEnergyWeight T k) (Set.Icc T U) := by
  unfold momentEnergyWeight
  split_ifs with hT0
  · refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr ?_)
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  · exact thresholdWeight_continuousOn _ (lt_of_le_of_ne hT (Ne.symm hT0))

lemma measurable_momentWeightFn (S : MinimaxSetup) (b : ℝ) (hb : 0 < b) (n : ℝ) {k : ℕ} (_hk : 1 ≤ k) :
    Measurable (momentWeightFn S b hb n k) := by
  unfold momentWeightFn
  have hw_glob : Measurable (momentEnergyWeight S.T k) := by
    unfold momentEnergyWeight
    split_ifs
    · exact measurable_const.mul (measurable_id.pow_const _)
    · unfold thresholdWeight
      exact ((measurable_const.mul Real.continuous_sqrt.measurable).inv.mul
        (Polynomial.continuous _).measurable).add
        (Real.continuous_sqrt.measurable.mul (Polynomial.continuous _).measurable)
  have hw_meas : Measurable (fun x : ℝ × ℝ × ℝ =>
      if x.1 ∈ Set.Icc S.T S.U then momentEnergyWeight S.T k x.1 else 0) :=
    Measurable.ite (measurableSet_Icc.preimage measurable_fst) (hw_glob.comp measurable_fst) measurable_const
  have hrew : (fun x : ℝ × ℝ × ℝ =>
      if x.1 ∈ Set.Icc S.T S.U then
        (momentEnergyWeight S.T k x.1 * momentPhaseKernel S.Mclock k x.2.1 x.2.2) /
          (n * S.p (x.2.1, x.2.2) * S.A x * ((S.toTwoCycle b hb).Cminus) ^ k)
      else 0) =
      fun x : ℝ × ℝ × ℝ =>
        ((if x.1 ∈ Set.Icc S.T S.U then momentEnergyWeight S.T k x.1 else 0) *
          momentPhaseKernel S.Mclock k x.2.1 x.2.2) /
          (n * S.p (x.2.1, x.2.2) * S.A x * ((S.toTwoCycle b hb).Cminus) ^ k) := by
    funext x; split_ifs <;> simp
  rw [hrew]
  exact (hw_meas.mul ((momentPhaseKernel_continuous S.Mclock S.hMclock k).measurable.comp measurable_snd)).div
    (((measurable_const.mul (S.hp_meas.comp measurable_snd)).mul S.hA_meas).mul measurable_const)

lemma measurable_momentHat (S : MinimaxSetup) (b : ℝ) (hb : 0 < b) (n : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Measurable (momentHat S b hb n k) :=
  measurable_linearStat (measurable_momentWeightFn S b hb n hk)

/-- Uniform pointwise bound on `|momentWeightFn S b hb n k x|`. -/
lemma momentWeightFn_bdd (S : MinimaxSetup) (b : ℝ) (hb : 0 < b) (n : ℝ) (hn : 0 < n)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ × ℝ × ℝ, |momentWeightFn S b hb n k x| ≤ M := by
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (momentEnergyWeight_continuousOn (U := S.U) S.hT hk)
  obtain ⟨Mφ, hMφ0, hMφ⟩ := momentPhaseKernel_bdd S.Mclock S.hMclock k
  have hMw0 : 0 ≤ max 0 Mw := le_max_left _ _
  have hCpos : 0 < (S.toTwoCycle b hb).Cminus := by
    have := channelCoeff_pos (S.toTwoCycle b hb) 1
    simpa [channelCoeff] using this
  set den : ℝ := n * S.pMin * S.AMin * ((S.toTwoCycle b hb).Cminus) ^ k
  have hden_pos : 0 < den := by
    have := S.hpMin; have := S.hAMin; positivity
  refine ⟨(max 0 Mw * Mφ) / den, by positivity, fun x => ?_⟩
  unfold momentWeightFn
  split_ifs with hx
  · rw [abs_div, abs_mul]
    have hnum : |momentEnergyWeight S.T k x.1| * |momentPhaseKernel S.Mclock k x.2.1 x.2.2| ≤
        max 0 Mw * Mφ :=
      mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hMw x.1 hx) (le_max_right _ _))
        (hMφ x.2.1 x.2.2) (abs_nonneg _) hMw0
    have hden_le : den ≤ |n * S.p (x.2.1, x.2.2) * S.A x * ((S.toTwoCycle b hb).Cminus) ^ k| := by
      have hp := (S.hp_bounds x.2.1 x.2.2).1
      have hA := (S.hA_bounds x.1 x.2.1 x.2.2).1
      have hpos : 0 < n * S.p (x.2.1, x.2.2) * S.A x * ((S.toTwoCycle b hb).Cminus) ^ k := by
        have : 0 < S.p (x.2.1, x.2.2) := lt_of_lt_of_le S.hpMin hp
        have : 0 < S.A x := lt_of_lt_of_le S.hAMin hA
        positivity
      rw [abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hp (le_of_lt hn)) hA (le_of_lt S.hAMin)
          (mul_nonneg (le_of_lt hn) (le_trans (le_of_lt S.hpMin) hp)))
        (by positivity)
    exact div_le_div₀ (by positivity) hnum hden_pos hden_le
  · rw [abs_zero]; positivity

/-- Helper: finite intensity measure for `poissonIntensity` under compact `ρ` and `B ∈ S.bg.carrier`. -/
lemma poissonIntensity_isFinite (S : MinimaxSetup) {b n : ℝ} (hb : 0 < b) (_hb_le : b ≤ S.b0) (hn : 0 < n)
    {ρ : Measure (ℝ × Vec3)} (hρ : IsCompactJointMeasure S.lamMin S.lamMax S.V ρ)
    {B : ℝ → ℝ → ℝ → ℝ} (hB : B ∈ S.bg.carrier) :
    IsFiniteMeasure (poissonIntensity S b hb n ρ B) := by
  have : IsFiniteMeasure ρ := hρ.isFinite
  have : IsFiniteMeasure (baseObsMeasure S.T S.U) := baseObsMeasure_isFinite (le_of_lt S.hTU)
  constructor
  unfold poissonIntensity
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hpMax_pos : 0 < S.pMax := lt_of_lt_of_le S.hpMin (le_trans (S.hp_bounds 0 0).1 (S.hp_bounds 0 0).2)
  have hAMax_pos : 0 < S.AMax := lt_of_lt_of_le S.hAMin (le_trans (S.hA_bounds 0 0 0).1 (S.hA_bounds 0 0 0).2)
  -- Bound R(E, α, δ) ≤ Bmax + (ρ univ).toReal / √E on (T, U], and ∫_T^U 1/√E dE < ∞!
  set M_c : ℝ := n * S.pMax * S.AMax
  have hle : ∀ᵐ x ∂(baseObsMeasure S.T S.U),
      ENNReal.ofReal (n * S.p (x.2.1, x.2.2) * S.A x *
        recoilSpectrumPhase B ρ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2) ≤
      ENNReal.ofReal (M_c * (S.bg.Bmax + (ρ Set.univ).toReal * (Real.sqrt x.1)⁻¹)) := by
    -- On baseObsMeasure S.T S.U, a.e. x.1 ∈ Ioc T U so x.1 > 0!
    have hae_pos : ∀ᵐ x ∂(baseObsMeasure S.T S.U), 0 < x.1 := by
      unfold baseObsMeasure
      refine Measure.quasiMeasurePreserving_fst.ae ?_
      have hae_Icc : ∀ᵐ E ∂(volume.restrict (Set.Icc S.T S.U)), E ∈ Set.Icc S.T S.U :=
        ae_restrict_mem measurableSet_Icc
      have hae_ne : ∀ᵐ E ∂(volume.restrict (Set.Icc S.T S.U)), E ≠ 0 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [hae_Icc, hae_ne] with E hE hne
      exact lt_of_le_of_ne (le_trans S.hT hE.1) hne.symm
    filter_upwards [hae_pos] with x hxpos
    refine ENNReal.ofReal_le_ofReal ?_
    have hp := S.hp_bounds x.2.1 x.2.2
    have hA := S.hA_bounds x.1 x.2.1 x.2.2
    have hR_le : recoilSpectrumPhase B ρ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 ≤
        S.bg.Bmax + (ρ Set.univ).toReal * (Real.sqrt x.1)⁻¹ := by
      unfold recoilSpectrumPhase
      refine add_le_add (S.bg.nonneg B hB x.1 x.2.1 x.2.2).2 ?_
      have hint_k : Integrable (fun p : ℝ × Vec3 =>
          recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) x.2.1 x.2.2‖ ^ 2)) ρ := by
        refine Integrable.mono' (integrable_const (Real.sqrt x.1)⁻¹)
          (measurable_recoilKernel.comp (measurable_const.prodMk
            (measurable_fst.mul (((measurable_snd.sub measurable_const).norm).pow_const 2)))).aestronglyMeasurable ?_
        filter_upwards with p
        rw [Real.norm_of_nonneg (recoilKernel_nonneg _ _)]
        exact recoilKernel_le_inv_sqrt _ _ hxpos
      calc ∫ p, recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) x.2.1 x.2.2‖ ^ 2) ∂ρ
          ≤ ∫ _, (Real.sqrt x.1)⁻¹ ∂ρ := integral_mono hint_k (integrable_const _) fun p =>
              recoilKernel_le_inv_sqrt _ _ hxpos
        _ = (ρ Set.univ).toReal * (Real.sqrt x.1)⁻¹ := by simp [Measure.real]
    have hR_nn : 0 ≤ recoilSpectrumPhase B ρ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 :=
      add_nonneg (S.bg.nonneg B hB x.1 x.2.1 x.2.2).1 (integral_nonneg fun _ => recoilKernel_nonneg _ _)
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hp.2 (le_of_lt hn)) hA.2 (le_trans (le_of_lt S.hAMin) hA.1) (by positivity))
      hR_le hR_nn (by positivity)
  refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
  -- Integrability of (√x.1)⁻¹ on Icc S.T S.U!
  have hsqrt_int : IntegrableOn (fun E : ℝ => (Real.sqrt E)⁻¹) (Set.Icc S.T S.U) volume := by
    have h1 : IntervalIntegrable (fun E : ℝ => E ^ (-(1 / 2 : ℝ))) volume S.T S.U :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt S.hTU)] at h1
    refine h1.congr_fun (fun E hE => ?_) measurableSet_Icc
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_trans S.hT hE.1)]
  have hprod_int : Integrable (fun x : ℝ × ℝ × ℝ =>
      M_c * (S.bg.Bmax + (ρ Set.univ).toReal * (Real.sqrt x.1)⁻¹)) (baseObsMeasure S.T S.U) := by
    have hfst : Integrable (fun x : ℝ × ℝ × ℝ => (Real.sqrt x.1)⁻¹) (baseObsMeasure S.T S.U) := by
      unfold baseObsMeasure
      have h1 : Integrable (fun E : ℝ => (Real.sqrt E)⁻¹) (volume.restrict (Set.Icc S.T S.U)) := hsqrt_int
      have : IsFiniteMeasure ((ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))).prod
          (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))) := by
        constructor
        rw [← Set.univ_prod_univ, Measure.prod_prod]
        simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
        have hpi : ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
        rw [hpi, mul_one]; exact ENNReal.one_lt_top
      exact h1.comp_fst _
    exact ((integrable_const S.bg.Bmax).add (hfst.const_mul _)).const_mul M_c
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
    (Filter.Eventually.of_forall fun _ => by have := S.bg.hBmax; positivity)]
  exact ENNReal.ofReal_lt_top

/-- Exact unbiasedness of `momentHat`: `E[momentHat S b hb n k] = ∫ λ^k dρ` for all `k ≥ 1`,
uniformly for `S.T = 0` and `S.T > 0`, and for both affine and non-affine `S.Mclock`! -/
lemma momentHat_mean (S : MinimaxSetup) {b n : ℝ} (hb : 0 < b) (hb_le : b ≤ S.b0) (hn : 0 < n)
    {k : ℕ} (hk : 1 ≤ k)
    {ρ : Measure (ℝ × Vec3)} (hρ : IsCompactJointMeasure S.lamMin S.lamMax S.V ρ)
    (hvis : IsAlwaysVisible S b hb ρ)
    {B : ℝ → ℝ → ℝ → ℝ} (hB : B ∈ S.bg.carrier) :
    ∫ ω, momentHat S b hb n k ω ∂(poissonObsMeasure S b hb n ρ B) = ∫ p, p.1 ^ k ∂ρ := by
  have : IsFiniteMeasure ρ := hρ.isFinite
  have : IsFiniteMeasure (baseObsMeasure S.T S.U) := baseObsMeasure_isFinite (le_of_lt S.hTU)
  have : IsFiniteMeasure (poissonIntensity S b hb n ρ B) :=
    poissonIntensity_isFinite S hb hb_le hn hρ hB
  obtain ⟨Mφ_bd, hMφ_bd0, hφ_bd⟩ := momentWeightFn_bdd S b hb n hn hk
  unfold momentHat poissonObsMeasure
  rw [poissonLaw_integral_linearStat _ (measurable_momentWeightFn S b hb n hk) hMφ_bd0 hφ_bd]
  -- Unfold poissonIntensity via integral_withDensity_eq_integral_toReal_smul!
  unfold poissonIntensity
  have hmeas_sig : Measurable (fun x : ℝ × ℝ × ℝ =>
      ∫ p, recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) x.2.1 x.2.2‖ ^ 2) ∂ρ) := by
    have hvc : Continuous (fun q : ℝ × ℝ => twoCycleVel (S.toTwoCycle b hb) q.1 q.2) := by
      unfold twoCycleVel; fun_prop
    have hmeas_k : Measurable (fun xp : (ℝ × ℝ × ℝ) × (ℝ × Vec3) =>
        recoilKernel xp.1.1 (xp.2.1 * ‖xp.2.2 - twoCycleVel (S.toTwoCycle b hb) xp.1.2.1 xp.1.2.2‖ ^ 2)) :=
      measurable_recoilKernel.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).mul
          ((((measurable_snd.comp measurable_snd).sub (hvc.measurable.comp (measurable_snd.comp measurable_fst))).norm).pow_const 2)))
    exact hmeas_k.stronglyMeasurable.integral_prod_right.measurable
  -- Note: B is AdditivePeriodicBg, so B0, Ba, Bs, Bm are AEStronglyMeasurable -> B is AEMeasurable on baseObsMeasure!
  -- Actually wait: integral_withDensity_eq_integral_toReal_smul needs Measurable (fun x => ENNReal.ofReal ...).
  -- Let's use the AEMeasurable version `integral_withDensity_eq_integral_toReal_smul₀`!
  -- Wait: first show B is AEMeasurable on baseObsMeasure S.T S.U from AdditivePeriodicBg!
  obtain ⟨B0, Ba, Bs, Bm, hdec, hBap, hBsp, hBmp, hB0i, hBai, hBsi, hBmi⟩ := (S.bg.periodic B hB).decomp
  set cfg := S.toTwoCycle b hb
  have hUc_all : ∀ α δ, S.lamMax * (S.V + ‖twoCycleVel cfg α δ‖) ^ 2 ≤ S.U := by
    intro α δ
    have hle : S.V + ‖twoCycleVel cfg α δ‖ ≤ S.V + S.a + S.b0 := by
      have := twoCycleVel_norm_le cfg α δ
      change ‖twoCycleVel cfg α δ‖ ≤ S.a + b at this
      linarith
    have hsq : (S.V + ‖twoCycleVel cfg α δ‖) ^ 2 ≤ (S.V + S.a + S.b0) ^ 2 := by
      nlinarith [norm_nonneg (twoCycleVel cfg α δ), S.hV, S.ha, S.hb0]
    exact le_trans (mul_le_mul_of_nonneg_left hsq (le_of_lt (lt_trans S.hlamMin S.hlam))) S.hU_cover
  -- Set up product measure μI = volume.restrict [0, 2π] and normalize (2π)⁻¹
  set μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
  set μE : Measure ℝ := volume.restrict (Set.Icc S.T S.U)
  -- Check AEMeasurable of B on baseObsMeasure S.T S.U
  have hB_aem_prod : AEMeasurable (fun x : ℝ × ℝ × ℝ => B x.1 x.2.1 x.2.2) (μE.prod (μI.prod μI)) := by
    have hB0m : AEMeasurable (fun x : ℝ × ℝ × ℝ => B0 x.1) (μE.prod (μI.prod μI)) :=
      hB0i.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hBam : AEMeasurable (fun x : ℝ × ℝ × ℝ => Ba x.1 x.2.1) (μE.prod (μI.prod μI)) := by
      have h1 : AEMeasurable (fun p : ℝ × ℝ => Ba p.1 p.2) (μE.prod μI) := by
        unfold IntegrableOn at hBai; rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hBai
        exact hBai.aemeasurable
      have hq : QuasiMeasurePreserving (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1))
          (μE.prod (μI.prod μI)) (μE.prod μI) := by
        have hcomp : (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) = Prod.map id Prod.fst := rfl
        rw [hcomp]
        exact QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id μE)
          Measure.quasiMeasurePreserving_fst
      exact h1.comp_quasiMeasurePreserving hq
    have hBsm : AEMeasurable (fun x : ℝ × ℝ × ℝ => Bs x.1 x.2.2) (μE.prod (μI.prod μI)) := by
      have h1 : AEMeasurable (fun p : ℝ × ℝ => Bs p.1 p.2) (μE.prod μI) := by
        unfold IntegrableOn at hBsi; rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hBsi
        exact hBsi.aemeasurable
      have hq : QuasiMeasurePreserving (fun x : ℝ × ℝ × ℝ => (x.1, x.2.2))
          (μE.prod (μI.prod μI)) (μE.prod μI) := by
        have hcomp : (fun x : ℝ × ℝ × ℝ => (x.1, x.2.2)) = Prod.map id Prod.snd := rfl
        rw [hcomp]
        exact QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id μE)
          Measure.quasiMeasurePreserving_snd
      exact h1.comp_quasiMeasurePreserving hq
    -- Bm(E, δ - M α) is AEMeasurable on μE × (μI × μI) by Fubini/translation on ℝ!
    have hBmm : AEMeasurable (fun x : ℝ × ℝ × ℝ => Bm x.1 (x.2.2 - S.Mclock x.2.1)) (μE.prod (μI.prod μI)) := by
      -- Extend Bm from [T, U] × [0, 2π] periodically to [T, U] × ℝ: it is AEMeasurable on μE × volume!
      have hBm_real : AEMeasurable (fun p : ℝ × ℝ => Bm p.1 p.2) (μE.prod volume) := by
        have hcov : ∀ z : ℤ, AEMeasurable (fun p : ℝ × ℝ => Bm p.1 p.2)
            (μE.prod (volume.restrict (Set.Icc ((z : ℝ) * (2 * Real.pi)) (((z : ℝ) + 1) * (2 * Real.pi))))) := by
          intro z
          have h1 : AEMeasurable (fun p : ℝ × ℝ => Bm p.1 p.2) (μE.prod μI) := by
            unfold IntegrableOn at hBmi; rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hBmi
            exact hBmi.aemeasurable
          set shift : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 - (z : ℝ) * (2 * Real.pi))
          have hmp : MeasurePreserving shift
              (μE.prod (volume.restrict (Set.Icc ((z : ℝ) * (2 * Real.pi)) (((z : ℝ) + 1) * (2 * Real.pi)))))
              (μE.prod μI) := by
            have h2 : MeasurePreserving (fun t : ℝ => t - (z : ℝ) * (2 * Real.pi))
                (volume.restrict (Set.Icc ((z : ℝ) * (2 * Real.pi)) (((z : ℝ) + 1) * (2 * Real.pi)))) μI := by
              have hmp0 := measurePreserving_sub_right volume ((z : ℝ) * (2 * Real.pi))
              have hpre : (fun t : ℝ => t - (z : ℝ) * (2 * Real.pi)) ⁻¹' Set.Icc (0 : ℝ) (2 * Real.pi) =
                  Set.Icc ((z : ℝ) * (2 * Real.pi)) (((z : ℝ) + 1) * (2 * Real.pi)) := by
                ext t; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
              simpa [μI, hpre] using hmp0.restrict_preimage (s := Set.Icc (0 : ℝ) (2 * Real.pi)) measurableSet_Icc
            exact (MeasurePreserving.id μE).prod h2
          have hcomp := h1.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
          refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
          have hp : Function.Periodic (fun t => Bm p.1 t) (2 * Real.pi) := fun t => hBmp p.1 t
          have hshift_eq : p.2 = (p.2 - (z : ℝ) * (2 * Real.pi)) + (z : ℝ) * (2 * Real.pi) := by ring
          show Bm p.1 (p.2 - (z : ℝ) * (2 * Real.pi)) = Bm p.1 p.2
          conv_rhs => rw [hshift_eq]
          exact (hp.int_mul z _).symm
        have hunion : (Set.univ : Set (ℝ × ℝ)) =
            ⋃ z : ℤ, Set.univ ×ˢ Set.Icc ((z : ℝ) * (2 * Real.pi)) (((z : ℝ) + 1) * (2 * Real.pi)) := by
          ext ⟨E, t⟩; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_prod, true_and, Set.mem_Icc, true_iff]
          refine ⟨Int.floor (t / (2 * Real.pi)), ?_, ?_⟩
          · have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.floor_le (t / (2 * Real.pi)))
            linarith
          · have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
            linarith
        rw [← Measure.restrict_univ (μ := μE.prod volume), hunion]
        refine aemeasurable_iUnion_iff.mpr fun z => ?_
        have hpr : (μE.prod volume).restrict (Set.univ ×ˢ Set.Icc ((z : ℝ) * (2 * Real.pi)) (((z : ℝ) + 1) * (2 * Real.pi))) =
            μE.prod (volume.restrict (Set.Icc ((z : ℝ) * (2 * Real.pi)) (((z : ℝ) + 1) * (2 * Real.pi)))) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [hpr]
        exact hcov z
      -- Map (E, α, δ) ↦ (E, δ - M α) is QuasiMeasurePreserving from μE × (μI × μI) to μE × volume!
      have hqmp : QuasiMeasurePreserving (fun x : ℝ × ℝ × ℝ => (x.1, x.2.2 - S.Mclock x.2.1))
          (μE.prod (μI.prod μI)) (μE.prod volume) := by
        have hmeas_f : Measurable (fun x : ℝ × ℝ × ℝ => (x.1, x.2.2 - S.Mclock x.2.1)) :=
          measurable_fst.prodMk
            ((measurable_snd.comp measurable_snd).sub (S.hMclock.smooth.continuous.measurable.comp (measurable_fst.comp measurable_snd)))
        refine ⟨hmeas_f, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
        rw [Measure.map_apply hmeas_f hs]
        have hpre_meas : MeasurableSet ((fun x : ℝ × ℝ × ℝ => (x.1, x.2.2 - S.Mclock x.2.1)) ⁻¹' s) :=
          hs.preimage hmeas_f
        -- Express as ∫⁻ α ∂μI, (μE × μI) {(E, δ) | (E, δ - M α) ∈ s} = 0!
        have h0_vol : ∀ α : ℝ, (μE.prod volume) ((fun p : ℝ × ℝ => (p.1, p.2 - S.Mclock α)) ⁻¹' s) = 0 := by
          intro α
          have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - S.Mclock α))
              (μE.prod volume) (μE.prod volume) :=
            (MeasurePreserving.id μE).prod (measurePreserving_sub_right volume (S.Mclock α))
          rw [← hmp.measure_preimage hs.nullMeasurableSet] at hs0
          exact hs0
        -- Use lintegral_indicator_one + lintegral_prod_symm + lintegral_prod!
        rw [← lintegral_indicator_one hpre_meas,
          lintegral_prod_symm _ (measurable_one.indicator hpre_meas).aemeasurable,
          lintegral_prod _ ((measurable_one.indicator hpre_meas).lintegral_prod_left').aemeasurable]
        have h0_α : ∀ α : ℝ,
            ∫⁻ δ, (∫⁻ E, ((fun x : ℝ × ℝ × ℝ => (x.1, x.2.2 - S.Mclock x.2.1)) ⁻¹' s).indicator
              (1 : ℝ × ℝ × ℝ → ENNReal) (E, α, δ) ∂μE) ∂μI = 0 := by
          intro α
          have hsec_meas : MeasurableSet ((fun p : ℝ × ℝ => (p.1, p.2 - S.Mclock α)) ⁻¹' s) :=
            hs.preimage (measurable_fst.prodMk (measurable_snd.sub measurable_const))
          have hvol_eq : (μE.prod volume) ((fun p : ℝ × ℝ => (p.1, p.2 - S.Mclock α)) ⁻¹' s) =
              ∫⁻ δ, (∫⁻ E, ((fun p : ℝ × ℝ => (p.1, p.2 - S.Mclock α)) ⁻¹' s).indicator
                (1 : ℝ × ℝ → ENNReal) (E, δ) ∂μE) ∂volume := by
            rw [← lintegral_indicator_one hsec_meas,
              lintegral_prod_symm _ (measurable_one.indicator hsec_meas).aemeasurable]
          have hpt_eq : ∀ (δ E : ℝ),
              ((fun x : ℝ × ℝ × ℝ => (x.1, x.2.2 - S.Mclock x.2.1)) ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ → ENNReal) (E, α, δ) =
              ((fun p : ℝ × ℝ => (p.1, p.2 - S.Mclock α)) ⁻¹' s).indicator (1 : ℝ × ℝ → ENNReal) (E, δ) :=
            fun _ _ => rfl
          simp_rw [hpt_eq]
          refine le_antisymm ?_ zero_le
          calc ∫⁻ δ, (∫⁻ E, ((fun p : ℝ × ℝ => (p.1, p.2 - S.Mclock α)) ⁻¹' s).indicator
                  (1 : ℝ × ℝ → ENNReal) (E, δ) ∂μE) ∂μI
              ≤ ∫⁻ δ, (∫⁻ E, ((fun p : ℝ × ℝ => (p.1, p.2 - S.Mclock α)) ⁻¹' s).indicator
                  (1 : ℝ × ℝ → ENNReal) (E, δ) ∂μE) ∂volume :=
                lintegral_mono' Measure.restrict_le_self le_rfl
            _ = (μE.prod volume) ((fun p : ℝ × ℝ => (p.1, p.2 - S.Mclock α)) ⁻¹' s) := hvol_eq.symm
            _ = 0 := h0_vol α
        simp [h0_α]
      exact hBm_real.comp_quasiMeasurePreserving hqmp
    have heq : (fun x : ℝ × ℝ × ℝ => B x.1 x.2.1 x.2.2) =
        fun x => ((B0 x.1 + Ba x.1 x.2.1) + Bs x.1 x.2.2) + Bm x.1 (x.2.2 - S.Mclock x.2.1) := by
      funext x; exact hdec x.1 x.2.1 x.2.2
    rw [heq]
    exact ((hB0m.add hBam).add hBsm).add hBmm
  have hB_aem : AEMeasurable (fun x : ℝ × ℝ × ℝ => B x.1 x.2.1 x.2.2) (baseObsMeasure S.T S.U) := by
    have hbase : baseObsMeasure S.T S.U =
        (ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi)⁻¹) • (μE.prod (μI.prod μI)) := by
      unfold baseObsMeasure
      rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_smul_right,
        Measure.prod_smul_right, smul_smul]
    rw [hbase]
    exact hB_aem_prod.smul_measure _
  -- Apply integral_withDensity_eq_integral_toReal_smul₀
  have hdens_aem : AEMeasurable (fun x : ℝ × ℝ × ℝ =>
      ENNReal.ofReal (n * S.p (x.2.1, x.2.2) * S.A x *
        recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2)) (baseObsMeasure S.T S.U) :=
    ((((measurable_const.mul (S.hp_meas.comp measurable_snd)).mul S.hA_meas).aemeasurable.mul
      (hB_aem.add hmeas_sig.aemeasurable)).ennreal_ofReal)
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdens_aem
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  -- Cancel n * p(α, δ) * A(E, α, δ) in the integrand!
  have hcancel : ∀ᵐ x ∂(baseObsMeasure S.T S.U),
      (ENNReal.ofReal (n * S.p (x.2.1, x.2.2) * S.A x *
        recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2)).toReal •
        momentWeightFn S b hb n k x =
      ((cfg.Cminus) ^ k)⁻¹ *
        (momentPhaseKernel S.Mclock k x.2.1 x.2.2 *
          (momentEnergyWeight S.T k x.1 * recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2)) := by
    have hae_Icc : ∀ᵐ x ∂(baseObsMeasure S.T S.U), x.1 ∈ Set.Icc S.T S.U := by
      unfold baseObsMeasure
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae_Icc] with x hx
    have hp_pos : 0 < S.p (x.2.1, x.2.2) := lt_of_lt_of_le S.hpMin (S.hp_bounds x.2.1 x.2.2).1
    have hA_pos : 0 < S.A x := lt_of_lt_of_le S.hAMin (S.hA_bounds x.1 x.2.1 x.2.2).1
    have hR_nn : 0 ≤ recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2 :=
      add_nonneg (S.bg.nonneg B hB x.1 x.2.1 x.2.2).1 (integral_nonneg fun _ => recoilKernel_nonneg _ _)
    have hC_pos : 0 < cfg.Cminus := by
      have := channelCoeff_pos cfg 1; simpa [channelCoeff] using this
    rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
    unfold momentWeightFn
    simp only [hx, ↓reduceIte]
    have hne : n * S.p (x.2.1, x.2.2) * S.A x ≠ 0 := by positivity
    have hCne : cfg.Cminus ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hC_pos)
    change (n * S.p (x.2.1, x.2.2) * S.A x * recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2) *
        (momentEnergyWeight S.T k x.1 * momentPhaseKernel S.Mclock k x.2.1 x.2.2 /
          (n * S.p (x.2.1, x.2.2) * S.A x * cfg.Cminus ^ k)) = _
    field_simp [hne, hCne]
  rw [integral_congr_ae hcancel, integral_const_mul]
  -- Now evaluate ∫_{baseObsMeasure} φ_k(α, δ) * w_k(E) * R(E, α, δ) = (Cminus)^k * ∫ λ^k dρ!
  -- Step A: Joint integrability on μE.prod (μI.prod μI)
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (momentEnergyWeight_continuousOn (U := S.U) S.hT hk)
  obtain ⟨Mφ, hMφ0, hMφ⟩ := momentPhaseKernel_bdd S.Mclock S.hMclock k
  have hMw0 : 0 ≤ max 0 Mw := le_max_left _ _
  have hsqrt_int : Integrable (fun E : ℝ => (Real.sqrt E)⁻¹) μE := by
    have h1 : IntervalIntegrable (fun E : ℝ => E ^ (-(1 / 2 : ℝ))) volume S.T S.U :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt S.hTU)] at h1
    refine h1.congr_fun (fun E hE => ?_) measurableSet_Icc
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_trans S.hT hE.1)]
  have hint_joint : Integrable (fun x : ℝ × ℝ × ℝ =>
      momentPhaseKernel S.Mclock k x.2.1 x.2.2 *
        (momentEnergyWeight S.T k x.1 * recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2))
      (μE.prod (μI.prod μI)) := by
    have hmaj : Integrable (fun x : ℝ × ℝ × ℝ =>
        Mφ * (max 0 Mw * (S.bg.Bmax + (ρ Set.univ).toReal * (Real.sqrt x.1)⁻¹))) (μE.prod (μI.prod μI)) :=
      (((integrable_const S.bg.Bmax).add ((hsqrt_int.comp_fst _).const_mul _)).const_mul _).const_mul _
    have haesm : AEStronglyMeasurable (fun x : ℝ × ℝ × ℝ =>
        momentPhaseKernel S.Mclock k x.2.1 x.2.2 *
          (momentEnergyWeight S.T k x.1 * recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2))
        (μE.prod (μI.prod μI)) := by
      have h1 : AEStronglyMeasurable (fun x : ℝ × ℝ × ℝ => momentPhaseKernel S.Mclock k x.2.1 x.2.2)
          (μE.prod (μI.prod μI)) :=
        ((momentPhaseKernel_continuous S.Mclock S.hMclock k).measurable.comp measurable_snd).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x : ℝ × ℝ × ℝ => momentEnergyWeight S.T k x.1)
          (μE.prod (μI.prod μI)) :=
        ((momentEnergyWeight_continuousOn (U := S.U) S.hT hk).aestronglyMeasurable measurableSet_Icc).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      exact h1.mul (h2.mul (hB_aem_prod.add hmeas_sig.aemeasurable).aestronglyMeasurable)
    refine Integrable.mono' hmaj haesm ?_
    have hae_E : ∀ᵐ x ∂(μE.prod (μI.prod μI)), x.1 ∈ Set.Icc S.T S.U ∧ 0 < x.1 := by
      refine Measure.quasiMeasurePreserving_fst.ae (p := fun E : ℝ => E ∈ Set.Icc S.T S.U ∧ 0 < E) ?_
      have hae_ne : ∀ᵐ E ∂μE, E ≠ 0 := ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with E hE hne
      exact ⟨hE, lt_of_le_of_ne (le_trans S.hT hE.1) hne.symm⟩
    filter_upwards [hae_E] with x ⟨hxI, hxpos⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hR_nn : 0 ≤ recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2 :=
      add_nonneg (S.bg.nonneg B hB x.1 x.2.1 x.2.2).1 (integral_nonneg fun _ => recoilKernel_nonneg _ _)
    have hR_le : |recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2| ≤
        S.bg.Bmax + (ρ Set.univ).toReal * (Real.sqrt x.1)⁻¹ := by
      rw [abs_of_nonneg hR_nn]
      unfold recoilSpectrumPhase
      refine add_le_add (S.bg.nonneg B hB x.1 x.2.1 x.2.2).2 ?_
      have hint_k : Integrable (fun p : ℝ × Vec3 =>
          recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2)) ρ := by
        refine Integrable.mono' (integrable_const (Real.sqrt x.1)⁻¹)
          (measurable_recoilKernel.comp (measurable_const.prodMk
            (measurable_fst.mul (((measurable_snd.sub measurable_const).norm).pow_const 2)))).aestronglyMeasurable ?_
        filter_upwards with p
        rw [Real.norm_of_nonneg (recoilKernel_nonneg _ _)]
        exact recoilKernel_le_inv_sqrt _ _ hxpos
      calc ∫ p, recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2) ∂ρ
          ≤ ∫ _, (Real.sqrt x.1)⁻¹ ∂ρ := integral_mono hint_k (integrable_const _) fun p =>
              recoilKernel_le_inv_sqrt _ _ hxpos
        _ = (ρ Set.univ).toReal * (Real.sqrt x.1)⁻¹ := by simp [Measure.real]
    exact mul_le_mul (hMφ x.2.1 x.2.2)
      (mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hMw x.1 hxI) (le_max_right _ _))
        hR_le (abs_nonneg _) hMw0)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMφ0
  -- Step B: Unfold baseObsMeasure and apply Fubini: integrate E first, then δ, then α!
  have hbase_smul : baseObsMeasure S.T S.U =
      (ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi)⁻¹) • (μE.prod (μI.prod μI)) := by
    unfold baseObsMeasure
    rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_smul_right,
      Measure.prod_smul_right, smul_smul]
  set Q : ℝ → ℝ → ℝ := fun α δ =>
    ∫ E in S.T..S.U, momentEnergyWeight S.T k E * recoilSpectrumPhase B ρ (twoCycleVel cfg) E α δ
  have hFub : ∫ x, momentPhaseKernel S.Mclock k x.2.1 x.2.2 *
        (momentEnergyWeight S.T k x.1 * recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2)
        ∂(baseObsMeasure S.T S.U) =
      (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.pi)⁻¹ * ∫ δ in (0 : ℝ)..(2 * Real.pi),
          momentPhaseKernel S.Mclock k α δ * Q α δ := by
    rw [hbase_smul, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [integral_prod_symm _ hint_joint]
    have hinner_E : ∀ p : ℝ × ℝ,
        ∫ E, momentPhaseKernel S.Mclock k p.1 p.2 *
          (momentEnergyWeight S.T k E * recoilSpectrumPhase B ρ (twoCycleVel cfg) E p.1 p.2) ∂μE =
        momentPhaseKernel S.Mclock k p.1 p.2 * Q p.1 p.2 := by
      intro p
      rw [integral_const_mul]
      congr 1
      dsimp only [Q]
      rw [intervalIntegral.integral_of_le (le_of_lt S.hTU)]
      exact integral_Icc_eq_integral_Ioc
    simp_rw [hinner_E]
    have hint_αδ : Integrable (fun p : ℝ × ℝ => momentPhaseKernel S.Mclock k p.1 p.2 * Q p.1 p.2) (μI.prod μI) := by
      have h := hint_joint.integral_prod_right
      refine h.congr (Filter.Eventually.of_forall fun p => hinner_E p)
    rw [integral_prod _ hint_αδ]
    have hpi : (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
        ∫ α, (∫ δ, momentPhaseKernel S.Mclock k α δ * Q α δ ∂μI) ∂μI =
        (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          (2 * Real.pi)⁻¹ * ∫ δ in (0 : ℝ)..(2 * Real.pi),
            momentPhaseKernel S.Mclock k α δ * Q α δ := by
      rw [intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc,
        integral_const_mul, ← mul_assoc]
      congr 1; congr 1; funext α
      rw [intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc]
    exact hpi
  rw [hFub]
  -- Step C: Compute the δ-Fourier mode k of Q(α, δ) for a.e. α ∈ [0, 2π]!
  -- Slice integrability helper for B0, Ba, Bs, Bm under momentEnergyWeight S.T k
  set Q_op : (ℝ → ℝ) → ℝ := fun f => ∫ E in S.T..S.U, momentEnergyWeight S.T k E * f E
  have hQ_slice : ∀ (F : ℝ → ℝ → ℝ),
      IntegrableOn (fun x : ℝ × ℝ => F x.1 x.2) (Set.Icc S.T S.U ×ˢ Set.Icc 0 (2 * Real.pi)) volume →
      (∀ᵐ θ ∂μI, IntegrableOn (fun E => F E θ) (Set.Icc S.T S.U) volume) ∧
      IntegrableOn (fun θ => Q_op (fun E => F E θ)) (Set.Icc 0 (2 * Real.pi)) volume := by
    intro F hFi
    have hprod : Integrable (fun x : ℝ × ℝ => F x.1 x.2) (μE.prod μI) := by
      unfold IntegrableOn at hFi; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hFi
    have hwt : Integrable (fun x : ℝ × ℝ => momentEnergyWeight S.T k x.1 * F x.1 x.2)
        ((volume.restrict (Set.Ioc S.T S.U)).prod μI) := by
      have hprod_ioc : Integrable (fun x : ℝ × ℝ => F x.1 x.2) ((volume.restrict (Set.Ioc S.T S.U)).prod μI) :=
        hprod.mono_measure (Measure.prod_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) le_rfl)
      refine Integrable.bdd_mul hprod_ioc (c := max 0 Mw)
        (((momentEnergyWeight_continuousOn (U := S.U) S.hT hk).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
          measurableSet_Ioc).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with x hx
      exact le_trans (hMw x.1 (Set.Ioc_subset_Icc_self hx)) (le_max_right _ _)
    have hmom : Integrable (fun θ => Q_op (fun E => F E θ)) μI := by
      have heq : (fun θ => Q_op (fun E => F E θ)) =
          fun θ => ∫ E, momentEnergyWeight S.T k E * F E θ ∂(volume.restrict (Set.Ioc S.T S.U)) := by
        funext θ; dsimp only [Q_op]; rw [intervalIntegral.integral_of_le (le_of_lt S.hTU)]
      rw [heq]; exact hwt.swap.integral_prod_left
    exact ⟨hprod.prod_left_ae, hmom⟩
  have hBas := hQ_slice Ba hBai
  have hBss := hQ_slice Bs hBsi
  set cBs : ℂ := fourierCoeff2Pi (fun δ => ((Q_op (fun E => Bs E δ) : ℝ) : ℂ)) (k : ℤ)
  set dBm : ℂ := fourierCoeff2Pi (fun φ => ((Q_op (fun E => Bm E φ) : ℝ) : ℂ)) (k : ℤ)
  set pCoeff : ℤ → ℂ := fun m =>
    ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 ((k - m).toNat, 0) ∂ρ
  set Ppoly : ℝ → ℂ := fun α =>
    ∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))
  -- For a.e. α ∈ [0, 2π], fourierCoeff2Pi (fun δ => (Q α δ : ℂ)) k = Ppoly α + cBs + dBm * clockHarmonic M k α!
  have hfc_Q : ∀ᵐ α ∂μI,
      fourierCoeff2Pi (fun δ => ((Q α δ : ℝ) : ℂ)) (k : ℤ) =
      Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α := by
    filter_upwards [hBas.1] with α hBaα
    have hBmα := hQ_slice (fun E δ => Bm E (δ - S.Mclock α)) (integrableOn_periodic_shift hBmp hBmi (S.Mclock α))
    -- Pointwise a.e. in δ evaluation of Q α δ
    have hδ_ae : ∀ᵐ δ ∂μI,
        Q α δ =
          Q_op B0 + Q_op (fun E => Ba E α) + Q_op (fun E => Bs E δ) + Q_op (fun E => Bm E (δ - S.Mclock α)) +
          (∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ) -
          (if S.T = 0 then 0 else S.T * ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ (k - 1) ∂ρ) := by
      filter_upwards [hBss.1, hBmα.1] with δ hBsδ hBmδ
      have hB_int : IntegrableOn (fun E => B E α δ) (Set.Icc S.T S.U) volume := by
        have : (fun E => B E α δ) = fun E => ((B0 E + Ba E α) + Bs E δ) + Bm E (δ - S.Mclock α) := by
          funext E; exact hdec E α δ
        rw [this]; exact ((hB0i.add hBaα).add hBsδ).add hBmδ
      have hlin : ∀ (f g : ℝ → ℝ),
          IntegrableOn f (Set.Icc S.T S.U) volume → IntegrableOn g (Set.Icc S.T S.U) volume →
          Q_op (fun E => f E + g E) = Q_op f + Q_op g := by
        intro f g hf hg
        dsimp only [Q_op]
        have hif : IntervalIntegrable (fun E => momentEnergyWeight S.T k E * f E) volume S.T S.U := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt S.hTU)]
          refine Integrable.bdd_mul (hf.mono_set Set.Ioc_subset_Icc_self) (c := max 0 Mw)
            ((momentEnergyWeight_continuousOn (U := S.U) S.hT hk).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
              measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
          exact le_trans (hMw E (Set.Ioc_subset_Icc_self hE)) (le_max_right _ _)
        have hig : IntervalIntegrable (fun E => momentEnergyWeight S.T k E * g E) volume S.T S.U := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt S.hTU)]
          refine Integrable.bdd_mul (hg.mono_set Set.Ioc_subset_Icc_self) (c := max 0 Mw)
            ((momentEnergyWeight_continuousOn (U := S.U) S.hT hk).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
              measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
          exact le_trans (hMw E (Set.Ioc_subset_Icc_self hE)) (le_max_right _ _)
        have hfg : (fun E => momentEnergyWeight S.T k E * (f E + g E)) =
            fun E => momentEnergyWeight S.T k E * f E + momentEnergyWeight S.T k E * g E := by funext E; ring
        rw [hfg, intervalIntegral.integral_add hif hig]
      have hQB : Q_op (fun E => B E α δ) =
          Q_op B0 + Q_op (fun E => Ba E α) + Q_op (fun E => Bs E δ) + Q_op (fun E => Bm E (δ - S.Mclock α)) := by
        have hEq : (fun E => B E α δ) = fun E => ((B0 E + Ba E α) + Bs E δ) + Bm E (δ - S.Mclock α) := by
          funext E; exact hdec E α δ
        have h12 : IntegrableOn (fun E => B0 E + Ba E α) (Set.Icc S.T S.U) volume := hB0i.add hBaα
        have h123 : IntegrableOn (fun E => (B0 E + Ba E α) + Bs E δ) (Set.Icc S.T S.U) volume := h12.add hBsδ
        rw [hEq, hlin (fun E => (B0 E + Ba E α) + Bs E δ) (fun E => Bm E (δ - S.Mclock α)) h123 hBmδ,
          hlin (fun E => B0 E + Ba E α) (fun E => Bs E δ) h12 hBsδ,
          hlin B0 (fun E => Ba E α) hB0i hBaα]
      by_cases hT0 : S.T = 0
      · simp only [hT0, ↓reduceIte, sub_zero]
        have hQ_eq : Q α δ = recoilMoment S.U k (fun E => recoilSpectrum (fun E => B E α δ) ρ E (twoCycleVel cfg α δ)) := by
          dsimp only [Q]; unfold momentEnergyWeight recoilMoment recoilSpectrum recoilSpectrumPhase
          simp only [hT0, ↓reduceIte, ← intervalIntegral.integral_const_mul]
          congr 1; funext E; ring
        have hQB_eq : Q_op (fun E => B E α δ) = recoilMoment S.U k (fun E => B E α δ) := by
          dsimp only [Q_op]; unfold momentEnergyWeight recoilMoment
          simp only [hT0, ↓reduceIte, ← intervalIntegral.integral_const_mul]
          congr 1; funext E; ring
        rw [hQ_eq, recoilMoment_eq S.lamMin S.lamMax S.V S.U ρ (fun E => B E α δ) (twoCycleVel cfg α δ) k
          S.hlamMin S.hlam S.hV hk (hUc_all α δ) hρ (by rwa [← hT0]), ← hQB_eq, hQB]
      · simp only [hT0, ↓reduceIte]
        have hTpos : 0 < S.T := lt_of_le_of_ne S.hT (Ne.symm hT0)
        have hvis' : ∀ᵐ p ∂ρ, ∀ α δ, S.T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2 :=
          hvis.resolve_left hT0
        set P : Polynomial ℝ := Polynomial.X ^ (k - 1) * (Polynomial.X - Polynomial.C S.T)
        have hPT : P.eval S.T = 0 := by simp [P]
        have hQ_eq : Q α δ = thresholdMoment S.T S.U P (fun E => recoilSpectrum (fun E => B E α δ) ρ E (twoCycleVel cfg α δ)) := by
          dsimp only [Q]; unfold momentEnergyWeight thresholdMoment recoilSpectrum recoilSpectrumPhase
          simp [hT0, P]
        have hQB_eq : Q_op (fun E => B E α δ) = thresholdMoment S.T S.U P (fun E => B E α δ) := by
          dsimp only [Q_op]; unfold momentEnergyWeight thresholdMoment
          simp [hT0, P]
        rw [hQ_eq, thresholdMoment_eq S.lamMin S.lamMax S.V S.T S.U P ρ (fun E => B E α δ) (twoCycleVel cfg α δ)
          S.hlamMin S.hlam S.hV hTpos S.hTU (hUc_all α δ) hPT hρ hB_int, ← hQB_eq, hQB]
        -- Simplify the signal integral using hvis' and P(q) = q^k - T * q^(k-1)!
        have hsig_eq : ∫ p, (if S.T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2 then
              P.eval (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) else 0) ∂ρ =
            (∫ p, (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ) -
            S.T * ∫ p, (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ^ (k - 1) ∂ρ := by
          have hint_pow : ∀ n : ℕ, Integrable (fun p : ℝ × Vec3 => (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ^ n) ρ := by
            intro n
            have hc : Continuous (fun p : ℝ × Vec3 => (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ^ n) :=
              (continuous_fst.mul ((continuous_snd.sub continuous_const).norm.pow 2)).pow n
            obtain ⟨Mb, hMb⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) S.V)).exists_bound_of_continuousOn hc.continuousOn
            refine Integrable.mono' (integrable_const Mb) hc.aestronglyMeasurable ?_
            filter_upwards [ae_iff.mpr hρ.support_subset] with p hp; exact hMb p hp
          rw [← integral_const_mul, ← integral_sub (hint_pow k) ((hint_pow (k - 1)).const_mul S.T)]
          refine integral_congr_ae ?_
          filter_upwards [hvis'] with p hp
          have hle := hp α δ
          simp only [hle, ↓reduceIte, P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          rw [mul_sub, ← pow_succ, Nat.sub_add_cancel hk]; ring
        rw [hsig_eq]; ring
    -- Take fourierCoeff2Pi · k of hδ_ae!
    have hfc_eq : fourierCoeff2Pi (fun δ => ((Q α δ : ℝ) : ℂ)) (k : ℤ) =
        fourierCoeff2Pi (fun δ =>
          ((Q_op B0 + Q_op (fun E => Ba E α) + Q_op (fun E => Bs E δ) + Q_op (fun E => Bm E (δ - S.Mclock α)) +
            (∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ) -
            (if S.T = 0 then 0 else S.T * ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ (k - 1) ∂ρ) : ℝ) : ℂ)) (k : ℤ) := by
      unfold fourierCoeff2Pi
      congr 1
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hδ_ae] with δ hδ
      rw [hδ]
    rw [hfc_eq]
    -- Compute each term's k-th Fourier coefficient in δ!
    have hcont_exp : Continuous (fun δ : ℝ => Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hexp_norm : ∀ δ : ℝ, ‖Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))‖ = 1 := fun δ => by
      have : -Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ) = (((-((k : ℤ) : ℝ) * δ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hmul_exp_int : ∀ (f : ℝ → ℝ), IntegrableOn f (Set.Icc 0 (2 * Real.pi)) volume →
        IntervalIntegrable (fun δ => ((f δ : ℝ) : ℂ) * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ)))
          volume 0 (2 * Real.pi) := by
      intro f hf
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
      have hcomm : Integrable (fun δ : ℝ => Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ)) * ((f δ : ℝ) : ℂ))
          (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) := by
        refine Integrable.bdd_mul (hf.ofReal) (c := 1) hcont_exp.aestronglyMeasurable ?_
        filter_upwards with δ; rw [hexp_norm δ]
      exact hcomm.congr (Filter.Eventually.of_forall fun δ => mul_comm _ _)
    have hpow_cont : ∀ n : ℕ, Continuous (fun δ : ℝ => ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ n ∂ρ : ℝ) : ℂ)) := by
      intro n
      have hvc : Continuous (fun δ : ℝ => twoCycleVel cfg α δ) := by unfold twoCycleVel; fun_prop
      have hcontF : Continuous (fun p : ℝ × (ℝ × Vec3) => (p.2.1 * ‖p.2.2 - twoCycleVel cfg α p.1‖ ^ 2) ^ n) :=
        ((continuous_fst.comp continuous_snd).mul
          ((((continuous_snd.comp continuous_snd).sub (hvc.comp continuous_fst)).norm).pow 2)).pow n
      refine Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun δ₀ => ?_)
      obtain ⟨Mb, hMb⟩ := ((isCompact_closedBall δ₀ 1).prod
        (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) S.V))).exists_bound_of_continuousOn hcontF.continuousOn
      refine continuousAt_of_dominated (bound := fun _ => Mb) ?_ ?_ (integrable_const Mb) ?_
      · exact Filter.Eventually.of_forall fun δ =>
          (hcontF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [Metric.closedBall_mem_nhds δ₀ zero_lt_one] with δ hδ
        filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
        exact hMb (δ, x) ⟨hδ, hx⟩
      · exact Filter.Eventually.of_forall fun x =>
          (hcontF.comp (continuous_id.prodMk continuous_const)).continuousAt
    -- Shift identity for Bm
    have hBm_shift : fourierCoeff2Pi (fun δ => ((Q_op (fun E => Bm E (δ - S.Mclock α)) : ℝ) : ℂ)) (k : ℤ) =
        dBm * clockHarmonic S.Mclock k α := by
      unfold fourierCoeff2Pi clockHarmonic
      let g_bm : ℝ → ℂ := fun φ =>
        ((Q_op (fun E => Bm E φ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (φ : ℂ))
      have hper_g : Function.Periodic g_bm (2 * Real.pi) := by
        intro φ; dsimp only [g_bm]
        have hBm_eq : (fun E => Bm E (φ + 2 * Real.pi)) = fun E => Bm E φ := funext fun E => hBmp E φ
        rw [hBm_eq]; congr 1
        have hexp : Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (φ : ℂ)) *
              Complex.exp ((-(k : ℤ) : ℤ) * (2 * Real.pi * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hrewrite : (fun δ : ℝ => ((Q_op (fun E => Bm E (δ - S.Mclock α)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) =
          fun δ => g_bm (δ - S.Mclock α) * Complex.exp (-Complex.I * (k : ℂ) * (S.Mclock α : ℂ)) := by
        funext δ; dsimp only [g_bm]; symm
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have hshift : ∫ δ in (0 : ℝ)..(2 * Real.pi), g_bm (δ - S.Mclock α) =
          ∫ φ in (0 - S.Mclock α)..(2 * Real.pi - S.Mclock α), g_bm φ :=
        intervalIntegral.integral_comp_sub_right g_bm (S.Mclock α)
      have hper_eq : ∫ φ in (0 - S.Mclock α)..(2 * Real.pi - S.Mclock α), g_bm φ =
          ∫ φ in (0 : ℝ)..(2 * Real.pi), g_bm φ := by
        have h1 := hper_g.intervalIntegral_add_eq (0 - S.Mclock α) 0
        have he1 : 0 - S.Mclock α + 2 * Real.pi = 2 * Real.pi - S.Mclock α := by ring
        have he2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
        rwa [he1, he2] at h1
      rw [hrewrite, intervalIntegral.integral_mul_const, hshift, hper_eq]
      dsimp only [dBm, fourierCoeff2Pi, g_bm]; ring
    -- Mode k of ∫ (λ P)^k dρ is Ppoly α; mode k of ∫ (λ P)^(k-1) dρ is 0!
    have hmode_pow : ∀ n : ℕ, n ≤ k →
        fourierCoeff2Pi (fun δ => ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ n ∂ρ : ℝ) : ℂ)) (k : ℤ) =
        if n = k then Ppoly α else 0 := by
      intro n hnle
      have hexp_fn : (fun δ : ℝ => ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ n ∂ρ : ℝ) : ℂ)) =
          fun δ : ℝ => ∑ m ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
            (∫ p, (p.1 : ℂ) ^ n * powDeficitCoeff cfg 1 n p.2 ((n - m.1).toNat, (n - 1 * m.2).toNat) ∂ρ) *
              Complex.exp (Complex.I * ((m.1 : ℂ) * (α : ℂ) + (m.2 : ℂ) * (δ : ℂ))) :=
        funext fun δ => moment_trig_expand cfg 1 (Or.inr rfl) ρ hρ n α δ
      rw [hexp_fn]
      unfold fourierCoeff2Pi
      have hrew : ∀ δ : ℝ,
          (∑ m ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
            (∫ p, (p.1 : ℂ) ^ n * powDeficitCoeff cfg 1 n p.2 ((n - m.1).toNat, (n - 1 * m.2).toNat) ∂ρ) *
              Complex.exp (Complex.I * ((m.1 : ℂ) * (α : ℂ) + (m.2 : ℂ) * (δ : ℂ)))) *
            Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ)) =
          ∑ m ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
            ((∫ p, (p.1 : ℂ) ^ n * powDeficitCoeff cfg 1 n p.2 ((n - m.1).toNat, (n - 1 * m.2).toNat) ∂ρ) *
              Complex.exp (Complex.I * (m.1 : ℂ) * (α : ℂ))) *
              (Complex.exp (Complex.I * (m.2 : ℂ) * (δ : ℂ)) * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) := by
        intro δ; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
        have h1 : Complex.exp (Complex.I * ((m.1 : ℂ) * (α : ℂ) + (m.2 : ℂ) * (δ : ℂ))) =
            Complex.exp (Complex.I * (m.1 : ℂ) * (α : ℂ)) * Complex.exp (Complex.I * (m.2 : ℂ) * (δ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [h1]; ring
      simp_rw [hrew]
      have hint_m : ∀ m ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
          IntervalIntegrable (fun δ : ℝ =>
            ((∫ p, (p.1 : ℂ) ^ n * powDeficitCoeff cfg 1 n p.2 ((n - m.1).toNat, (n - 1 * m.2).toNat) ∂ρ) *
              Complex.exp (Complex.I * (m.1 : ℂ) * (α : ℂ))) *
              (Complex.exp (Complex.I * (m.2 : ℂ) * (δ : ℂ)) * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))))
            volume 0 (2 * Real.pi) :=
        fun _ _ => (continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          hcont_exp)).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint_m, Finset.mul_sum]
      have hterm : ∀ m ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
          (2 * Real.pi : ℂ)⁻¹ * ∫ δ in (0 : ℝ)..(2 * Real.pi),
            ((∫ p, (p.1 : ℂ) ^ n * powDeficitCoeff cfg 1 n p.2 ((n - m.1).toNat, (n - 1 * m.2).toNat) ∂ρ) *
              Complex.exp (Complex.I * (m.1 : ℂ) * (α : ℂ))) *
              (Complex.exp (Complex.I * (m.2 : ℂ) * (δ : ℂ)) * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) =
          if m.2 = (k : ℤ) then
            (∫ p, (p.1 : ℂ) ^ n * powDeficitCoeff cfg 1 n p.2 ((n - m.1).toNat, (n - 1 * m.2).toNat) ∂ρ) *
              Complex.exp (Complex.I * (m.1 : ℂ) * (α : ℂ))
          else 0 := by
        intro m _
        rw [intervalIntegral.integral_const_mul, mul_left_comm]
        have he := fourierCoeff2Pi_exp m.2 (k : ℤ); unfold fourierCoeff2Pi at he; rw [he]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm]
      by_cases hnk : n = k
      · subst hnk
        simp only [↓reduceIte, Finset.sum_product]
        dsimp only [Ppoly, pCoeff]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_eq_single (n : ℤ)]
        · simp
        · intro m₂ _ hm₂; simp [hm₂]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h
      · simp only [hnk, ↓reduceIte]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm2 : m.2 ≤ (n : ℤ) := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).2).2
        have hne : m.2 ≠ (k : ℤ) := by omega
        simp [hne]
    -- Split the 6-term Fourier coefficient!
    set c₀ : ℂ := ((Q_op B0 + Q_op (fun E => Ba E α) : ℝ) : ℂ)
    set g_low : ℝ → ℂ := fun δ =>
      ((if S.T = 0 then 0 else S.T * ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ (k - 1) ∂ρ : ℝ) : ℂ)
    have h1 : IntervalIntegrable (fun δ : ℝ => c₀ * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ)))
        volume 0 (2 * Real.pi) := (continuous_const.mul hcont_exp).intervalIntegrable _ _
    have h2 := hmul_exp_int _ hBss.2
    have h3 := hmul_exp_int _ hBmα.2
    have h4 : IntervalIntegrable (fun δ : ℝ =>
        ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) volume 0 (2 * Real.pi) :=
      ((hpow_cont k).mul hcont_exp).intervalIntegrable _ _
    have h5 : IntervalIntegrable (fun δ : ℝ => g_low δ * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ)))
        volume 0 (2 * Real.pi) := by
      dsimp only [g_low]
      by_cases hT0 : S.T = 0
      · simp only [hT0, ↓reduceIte, Complex.ofReal_zero, zero_mul]; exact intervalIntegrable_const
      · simp only [hT0, ↓reduceIte, Complex.ofReal_mul]
        exact ((continuous_const.mul (hpow_cont (k - 1))).mul hcont_exp).intervalIntegrable _ _
    have hfn : (fun δ : ℝ =>
        ((Q_op B0 + Q_op (fun E => Ba E α) + Q_op (fun E => Bs E δ) + Q_op (fun E => Bm E (δ - S.Mclock α)) +
          (∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ) -
          (if S.T = 0 then 0 else S.T * ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ (k - 1) ∂ρ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) =
        fun δ : ℝ =>
          (((c₀ * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ)) +
             ((Q_op (fun E => Bs E δ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) +
             ((Q_op (fun E => Bm E (δ - S.Mclock α)) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) +
             ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ) * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) -
             g_low δ * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ)) := by
      funext δ; dsimp only [c₀, g_low]; push_cast; ring
    have hc0_fc : fourierCoeff2Pi (fun _ => c₀) (k : ℤ) = 0 := by
      rw [fourierCoeff2Pi_const]
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    have hlow_fc : fourierCoeff2Pi g_low (k : ℤ) = 0 := by
      dsimp only [g_low]
      by_cases hT0 : S.T = 0
      · simp only [hT0, ↓reduceIte, Complex.ofReal_zero]; unfold fourierCoeff2Pi; simp
      · simp only [hT0, ↓reduceIte, Complex.ofReal_mul]
        have hpull : fourierCoeff2Pi (fun δ => (S.T : ℂ) * ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ (k - 1) ∂ρ : ℝ) : ℂ)) (k : ℤ) =
            (S.T : ℂ) * fourierCoeff2Pi (fun δ => ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ (k - 1) ∂ρ : ℝ) : ℂ)) (k : ℤ) := by
          unfold fourierCoeff2Pi
          have hrew : (fun δ : ℝ => ((S.T : ℂ) * ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ (k - 1) ∂ρ : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) =
              fun δ => (S.T : ℂ) * (((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ (k - 1) ∂ρ : ℝ) : ℂ) *
                Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) := by funext δ; ring
          rw [hrew, intervalIntegral.integral_const_mul]; ring
        rw [hpull, hmode_pow (k - 1) (Nat.sub_le k 1)]
        simp [show k - 1 ≠ k by omega]
    conv_lhs => unfold fourierCoeff2Pi
    rw [hfn, intervalIntegral.integral_sub (((h1.add h2).add h3).add h4) h5,
      intervalIntegral.integral_add ((h1.add h2).add h3) h4,
      intervalIntegral.integral_add (h1.add h2) h3,
      intervalIntegral.integral_add h1 h2, mul_sub, mul_add, mul_add, mul_add]
    change fourierCoeff2Pi (fun _ => c₀) (k : ℤ) +
      cBs +
      fourierCoeff2Pi (fun δ => ((Q_op (fun E => Bm E (δ - S.Mclock α)) : ℝ) : ℂ)) (k : ℤ) +
      fourierCoeff2Pi (fun δ => ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ)) (k : ℤ) -
      fourierCoeff2Pi g_low (k : ℤ) = _
    rw [hc0_fc, hBm_shift, hmode_pow k le_rfl, hlow_fc]
    simp only [↓reduceIte, zero_add, sub_zero]; ring
  -- Step D: Pull .re outside and apply keplerProj_exact_recovery (or affine Fourier)!
  let g_α : ℝ → ℂ := fun α =>
    open Classical in
    if ∃ α₁ α₂, deriv S.Mclock α₁ ≠ deriv S.Mclock α₂ then
      Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) -
        (fourierCoeff2Pi (clockHarmonic S.Mclock k) k / (l2NormSq2Pi (clockResidual S.Mclock k k) : ℂ)) *
          starRingEnd ℂ (clockResidual S.Mclock k k α)
    else
      Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ))
  have hg_cont : Continuous g_α := by
    dsimp only [g_α]; split_ifs
    · have hr_cont : Continuous (clockResidual S.Mclock k k) := by
        unfold clockResidual
        exact (clockHarmonic_smooth S.hMclock k).continuous.sub
          (continuous_finsetSum _ fun _ _ => continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        (continuous_const.mul (Complex.continuous_conj.comp hr_cont))
    · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hre_inner : ∀ᵐ α ∂μI,
      (2 * Real.pi)⁻¹ * ∫ δ in (0 : ℝ)..(2 * Real.pi), momentPhaseKernel S.Mclock k α δ * Q α δ =
      (g_α α * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α)).re := by
    have hae_int : ∀ᵐ α ∂μI, Integrable (fun δ => Q α δ) μI := by
      have h1 : Integrable (fun p : ℝ × ℝ => Q p.1 p.2) (μI.prod μI) := by
        have hjoint2 : Integrable (fun x : ℝ × ℝ × ℝ =>
            momentEnergyWeight S.T k x.1 * recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2)
            (μE.prod (μI.prod μI)) := by
          have hmaj : Integrable (fun x : ℝ × ℝ × ℝ =>
              max 0 Mw * (S.bg.Bmax + (ρ Set.univ).toReal * (Real.sqrt x.1)⁻¹)) (μE.prod (μI.prod μI)) :=
            (((integrable_const S.bg.Bmax).add ((hsqrt_int.comp_fst _).const_mul _)).const_mul _)
          refine Integrable.mono' hmaj
            ((((momentEnergyWeight_continuousOn (U := S.U) S.hT hk).aestronglyMeasurable measurableSet_Icc).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst).mul (hB_aem_prod.add hmeas_sig.aemeasurable).aestronglyMeasurable) ?_
          have hae_E : ∀ᵐ x ∂(μE.prod (μI.prod μI)), x.1 ∈ Set.Icc S.T S.U ∧ 0 < x.1 := by
            refine Measure.quasiMeasurePreserving_fst.ae (p := fun E : ℝ => E ∈ Set.Icc S.T S.U ∧ 0 < E) ?_
            have hae_ne : ∀ᵐ E ∂μE, E ≠ 0 := ae_restrict_of_ae (ae_iff.mpr (by simp))
            filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with E hE hne
            exact ⟨hE, lt_of_le_of_ne (le_trans S.hT hE.1) hne.symm⟩
          filter_upwards [hae_E] with x ⟨hxI, hxpos⟩
          rw [Real.norm_eq_abs, abs_mul]
          have hR_nn : 0 ≤ recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2 :=
            add_nonneg (S.bg.nonneg B hB x.1 x.2.1 x.2.2).1 (integral_nonneg fun _ => recoilKernel_nonneg _ _)
          have hR_le : |recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2| ≤
              S.bg.Bmax + (ρ Set.univ).toReal * (Real.sqrt x.1)⁻¹ := by
            rw [abs_of_nonneg hR_nn]; unfold recoilSpectrumPhase
            refine add_le_add (S.bg.nonneg B hB x.1 x.2.1 x.2.2).2 ?_
            have hint_k : Integrable (fun p : ℝ × Vec3 =>
                recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2)) ρ := by
              refine Integrable.mono' (integrable_const (Real.sqrt x.1)⁻¹)
                (measurable_recoilKernel.comp (measurable_const.prodMk
                  (measurable_fst.mul (((measurable_snd.sub measurable_const).norm).pow_const 2)))).aestronglyMeasurable ?_
              filter_upwards with p
              rw [Real.norm_of_nonneg (recoilKernel_nonneg _ _)]
              exact recoilKernel_le_inv_sqrt _ _ hxpos
            calc ∫ p, recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2) ∂ρ
                ≤ ∫ _, (Real.sqrt x.1)⁻¹ ∂ρ := integral_mono hint_k (integrable_const _) fun p =>
                    recoilKernel_le_inv_sqrt _ _ hxpos
              _ = (ρ Set.univ).toReal * (Real.sqrt x.1)⁻¹ := by simp [Measure.real]
          exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hMw x.1 hxI) (le_max_right _ _))
            hR_le (abs_nonneg _) hMw0
        exact hjoint2.integral_prod_right.congr (Filter.Eventually.of_forall fun p => by
          dsimp only [Q]; rw [intervalIntegral.integral_of_le (le_of_lt S.hTU), integral_Icc_eq_integral_Ioc])
      exact h1.prod_right_ae
    filter_upwards [hfc_Q, hae_int] with α hfcα hintα
    rw [← hfcα]
    unfold fourierCoeff2Pi
    have hcont_e : Continuous (fun δ : ℝ => Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hint_c : Integrable (fun δ : ℝ =>
        (g_α α * ((2 * Real.pi : ℂ)⁻¹ * (((Q α δ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ)))))) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      have hcomm : Integrable (fun δ : ℝ =>
          Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ)) * ((Q α δ : ℝ) : ℂ))
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
        refine Integrable.bdd_mul ((hintα.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).ofReal)
          (c := 1) hcont_e.aestronglyMeasurable ?_
        filter_upwards with δ
        have : -Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ) = (((-((k : ℤ) : ℝ) * δ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      exact ((hcomm.congr (Filter.Eventually.of_forall fun δ => mul_comm _ _)).const_mul _).const_mul _
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    congr 1; funext δ
    rw [Complex.reCLM_apply]
    have hφ_eq : momentPhaseKernel S.Mclock k α δ =
        (g_α α * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))).re := by
      unfold momentPhaseKernel; dsimp only [g_α]; split_ifs <;> simp
    rw [hφ_eq]
    have hre_mul : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := fun r z => by simp
    have h1 : (2 * Real.pi)⁻¹ * ((g_α α * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))).re * Q α δ) =
        ((2 * Real.pi)⁻¹ * Q α δ) * (g_α α * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (δ : ℂ))).re := by ring
    rw [h1, hre_mul]
    congr 1; push_cast; ring
  have houter_eq : (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.pi)⁻¹ * ∫ δ in (0 : ℝ)..(2 * Real.pi),
          momentPhaseKernel S.Mclock k α δ * Q α δ =
      ((2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        g_α α * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α)).re := by
    have hY_cont : Continuous (fun α : ℝ => Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α) :=
      ((continuous_finsetSum _ fun _ _ => continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).add continuous_const).add
        (continuous_const.mul (clockHarmonic_smooth S.hMclock k).continuous)
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
    have hcongr : ∫ α in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (2 * Real.pi)⁻¹ * ∫ δ in (0 : ℝ)..(2 * Real.pi),
          momentPhaseKernel S.Mclock k α δ * Q α δ =
        ∫ α in Set.Ioc (0 : ℝ) (2 * Real.pi),
          (g_α α * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α)).re :=
      integral_congr_ae (ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hre_inner)
    rw [hcongr]
    have hint_Y : Integrable (fun α : ℝ => g_α α * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α))
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      (hg_cont.mul hY_cont).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hre_int := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_Y
    simp only [Complex.reCLM_apply] at hre_int
    rw [hre_int]
    have hre_s : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := fun r z => by simp
    rw [hre_s]; push_cast; rfl
  rw [houter_eq]
  -- Evaluate (2π)⁻¹ ∫_0^{2π} g_α α * (Ppoly α + cBs + dBm * clockHarmonic M k α) dα = pCoeff k!
  have hval_C : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
      g_α α * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α) = pCoeff (k : ℤ) := by
    have hY_cont : Continuous (fun α : ℝ => Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α) :=
      ((continuous_finsetSum _ fun _ _ => continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).add continuous_const).add
        (continuous_const.mul (clockHarmonic_smooth S.hMclock k).continuous)
    by_cases hnonaff : ∃ α₁ α₂, deriv S.Mclock α₁ ≠ deriv S.Mclock α₂
    · have hrec := keplerProj_exact_recovery S.hMclock hnonaff k k hk
        (by omega : (k : ℤ) ≠ 0) (by rw [abs_of_nonneg (by omega)]) pCoeff cBs dBm
      dsimp only at hrec
      rw [← hrec]
      unfold keplerProj l2Inner2Pi
      dsimp only [g_α]
      simp only [hnonaff, ↓reduceIte]
      have hr_cont : Continuous (clockResidual S.Mclock k k) := by
        unfold clockResidual
        exact (clockHarmonic_smooth S.hMclock k).continuous.sub
          (continuous_finsetSum _ fun _ _ => continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      have h1 : IntervalIntegrable (fun α : ℝ =>
          Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α))
          volume 0 (2 * Real.pi) :=
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hY_cont).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun α : ℝ =>
          ((fourierCoeff2Pi (clockHarmonic S.Mclock k) k / (l2NormSq2Pi (clockResidual S.Mclock k k) : ℂ)) *
            starRingEnd ℂ (clockResidual S.Mclock k k α)) * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α))
          volume 0 (2 * Real.pi) :=
        ((continuous_const.mul (Complex.continuous_conj.comp hr_cont)).mul hY_cont).intervalIntegrable _ _
      have hfn : (fun α : ℝ =>
          (Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) -
            (fourierCoeff2Pi (clockHarmonic S.Mclock k) k / (l2NormSq2Pi (clockResidual S.Mclock k k) : ℂ)) *
              starRingEnd ℂ (clockResidual S.Mclock k k α)) *
            (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α)) =
          fun α : ℝ =>
            Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α) -
            ((fourierCoeff2Pi (clockHarmonic S.Mclock k) k / (l2NormSq2Pi (clockResidual S.Mclock k k) : ℂ)) *
              starRingEnd ℂ (clockResidual S.Mclock k k α)) * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α) := by
        funext α; ring
      rw [hfn, intervalIntegral.integral_sub h1 h2, mul_sub]
      congr 1
      · unfold fourierCoeff2Pi; congr 1; refine intervalIntegral.integral_congr fun α _ => by push_cast; ring
      · have hpull : (fun α : ℝ =>
            ((fourierCoeff2Pi (clockHarmonic S.Mclock k) k / (l2NormSq2Pi (clockResidual S.Mclock k k) : ℂ)) *
              starRingEnd ℂ (clockResidual S.Mclock k k α)) * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α)) =
            fun α : ℝ => (fourierCoeff2Pi (clockHarmonic S.Mclock k) k / (l2NormSq2Pi (clockResidual S.Mclock k k) : ℂ)) *
              (starRingEnd ℂ (clockResidual S.Mclock k k α) * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α)) := by
          funext α; ring
        rw [hpull, intervalIntegral.integral_const_mul]; ring
    · -- Affine Mclock: direct Fourier coefficient k!
      have hderiv1 : ∀ α, deriv S.Mclock α = 1 := by
        push Not at hnonaff
        have hconst : ∀ α, deriv S.Mclock α = deriv S.Mclock 0 := fun α => hnonaff α 0
        have havg := smoothDegreeOneLift_avg_deriv S.hMclock
        simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at havg
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have h0 : deriv S.Mclock 0 = 1 := by field_simp [hpi] at havg; linarith
        intro α; rw [hconst α, h0]
      have hM_aff : ∀ α, S.Mclock α = α + S.Mclock 0 := by
        intro α
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := α)
          (fun x _ => (S.hMclock.smooth.differentiable (by simp) x).hasDerivAt)
          ((S.hMclock.smooth.continuous_deriv (by simp)).intervalIntegrable 0 α)
        simp_rw [hderiv1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hftc
        linarith
      dsimp only [g_α]; simp only [hnonaff, ↓reduceIte]
      have he_cont : Continuous (fun α : ℝ => Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hP_cont : Continuous Ppoly :=
        continuous_finsetSum _ fun _ _ => continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      have h1 : IntervalIntegrable (fun α : ℝ => Ppoly α * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)))
          volume 0 (2 * Real.pi) := (hP_cont.mul he_cont).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun α : ℝ => cBs * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)))
          volume 0 (2 * Real.pi) := (continuous_const.mul he_cont).intervalIntegrable _ _
      have h3 : IntervalIntegrable (fun α : ℝ => (dBm * clockHarmonic S.Mclock k α) * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)))
          volume 0 (2 * Real.pi) := ((continuous_const.mul (clockHarmonic_smooth S.hMclock k).continuous).mul he_cont).intervalIntegrable _ _
      have hfn : (fun α : ℝ => Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * (Ppoly α + cBs + dBm * clockHarmonic S.Mclock k α)) =
          fun α => (Ppoly α * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) +
            cBs * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ))) +
            (dBm * clockHarmonic S.Mclock k α) * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) := by funext α; ring
      rw [hfn, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2, mul_add, mul_add]
      have hPc : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          Ppoly α * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) = pCoeff (k : ℤ) := by
        have hP_exp : ∀ α : ℝ,
            Ppoly α * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) =
            ∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeff m *
              (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (α : ℂ))) := by
          intro α; dsimp only [Ppoly]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
        simp_rw [hP_exp]
        have hPm : ∀ m ∈ Finset.Icc (-(k : ℤ)) k, IntervalIntegrable
            (fun α : ℝ => pCoeff m *
              (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (α : ℂ))))
            volume 0 (2 * Real.pi) :=
          fun _ _ => (continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
        rw [intervalIntegral.integral_finsetSum hPm, Finset.mul_sum, Finset.sum_eq_single (k : ℤ)]
        · rw [intervalIntegral.integral_const_mul, mul_left_comm]
          have he := fourierCoeff2Pi_exp (k : ℤ) (k : ℤ); unfold fourierCoeff2Pi at he; simp only [↓reduceIte] at he
          rw [he, mul_one]
        · intro m _ hmk
          rw [intervalIntegral.integral_const_mul, mul_left_comm]
          have he := fourierCoeff2Pi_exp m (k : ℤ); unfold fourierCoeff2Pi at he; simp only [hmk, ↓reduceIte] at he
          rw [he, mul_zero]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h
      have hc0 : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          cBs * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) = 0 := by
        have h := fourierCoeff2Pi_const cBs (k : ℤ); unfold fourierCoeff2Pi at h
        have : (fun α : ℝ => cBs * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ))) =
            fun α : ℝ => cBs * Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * (α : ℂ)) := by funext α; push_cast; rfl
        have hk0 : k ≠ 0 := by omega
        rw [this, h]; simp [hk0]
      have hd0 : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          (dBm * clockHarmonic S.Mclock k α) * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) = 0 := by
        have hrew : ∀ α : ℝ,
            (dBm * clockHarmonic S.Mclock k α) * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) =
            (dBm * Complex.exp (-Complex.I * (k : ℂ) * (S.Mclock 0 : ℂ))) *
              Complex.exp (Complex.I * ((-(2 * (k : ℤ)) : ℤ) : ℂ) * (α : ℂ)) := by
          intro α; unfold clockHarmonic; rw [hM_aff α]
          have hexp : Complex.exp (-Complex.I * (k : ℂ) * ((α + S.Mclock 0 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) =
              Complex.exp (-Complex.I * (k : ℂ) * (S.Mclock 0 : ℂ)) *
                Complex.exp (Complex.I * ((-(2 * (k : ℤ)) : ℤ) : ℂ) * (α : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [mul_assoc, hexp, ← mul_assoc]
        simp_rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_twoPi (-(2 * (k : ℤ)))]
        simp [show -(2 * (k : ℤ)) ≠ 0 by omega]
      rw [hPc, hc0, hd0, add_zero, add_zero]
  rw [hval_C]
  dsimp only [pCoeff]
  simp only [sub_self, Int.toNat_zero, powDeficitCoeff_zero_zero]
  have hC1 : channelCoeff cfg 1 = cfg.Cminus := by simp [channelCoeff]
  rw [hC1, integral_mul_const]
  have hof : ∫ p : ℝ × Vec3, (p.1 : ℂ) ^ k ∂ρ = ((∫ p : ℝ × Vec3, p.1 ^ k ∂ρ : ℝ) : ℂ) := by
    rw [ofReal_integral]; congr 1; funext p; push_cast; rfl
  rw [hof, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hCpos : 0 < cfg.Cminus := by rw [← hC1]; exact channelCoeff_pos cfg 1
  have hCne : cfg.Cminus ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hCpos)
  field_simp [hCne]

/-- Uniform variance and `L¹` rate bound for `momentHat` across all `1 ≤ k ≤ 2 K`,
with constant `C_mom > 0` independent of `n > 0` and `b ∈ (0, S.b0]`. -/
lemma momentHat_rate (S : MinimaxSetup) (K : ℕ) (Mmax : ℝ) (hK : 1 ≤ K) (hMmax : 0 < Mmax) :
    ∃ C_mom : ℝ, 0 < C_mom ∧
      ∀ (n b : ℝ), 0 < n → ∀ (hb : 0 < b), b ≤ S.b0 →
        ∀ (ρ : Measure (ℝ × Vec3)) (B : ℝ → ℝ → ℝ → ℝ),
        IsCompactJointMeasure S.lamMin S.lamMax S.V ρ →
        (ρ Set.univ).toReal ≤ Mmax →
        IsAlwaysVisible S b hb ρ →
        B ∈ S.bg.carrier →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * K →
          ∫ ω, (momentHat S b hb n k ω - ∫ p, p.1 ^ k ∂ρ) ^ 2
            ∂(poissonObsMeasure S b hb n ρ B) ≤ C_mom * n⁻¹ * (b ^ (2 * k))⁻¹) ∧
        (∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (2 * K),
              |momentHat S b hb n k ω - ∫ p, p.1 ^ k ∂ρ|)
            ∂(poissonObsMeasure S b hb n ρ B) ≤
          ENNReal.ofReal (C_mom * n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)) := by
  -- Precompute uniform b-independent and n-independent bounds for each 1 ≤ k ≤ 2 K!
  have hC0_pos : 0 < S.a * (1 - inner ℝ S.e2 S.e3) / 2 := by
    have hd : inner ℝ S.e2 S.e3 < 1 := (abs_lt.mp S.hd).2
    have := S.ha; positivity
  set c0 : ℝ := S.a * (1 - inner ℝ S.e2 S.e3) / 2
  have hsqrt_int : IntegrableOn (fun E : ℝ => (Real.sqrt E)⁻¹) (Set.Icc S.T S.U) volume := by
    have h1 : IntervalIntegrable (fun E : ℝ => E ^ (-(1 / 2 : ℝ))) volume S.T S.U :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt S.hTU)] at h1
    refine h1.congr_fun (fun E hE => ?_) measurableSet_Icc
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_trans S.hT hE.1)]
  set I_R : ℝ := (S.U - S.T) * S.bg.Bmax + Mmax * ∫ E in Set.Icc S.T S.U, (Real.sqrt E)⁻¹
  have hIR_nn : 0 ≤ I_R := add_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt S.hTU)) (le_of_lt S.bg.hBmax))
    (mul_nonneg (le_of_lt hMmax) (integral_nonneg fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hex_k : ∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧
      (1 ≤ k →
        ∀ (n b : ℝ) (hn : 0 < n) (hb : 0 < b) (hb_le : b ≤ S.b0)
          (ρ : Measure (ℝ × Vec3)) (B : ℝ → ℝ → ℝ → ℝ),
          IsCompactJointMeasure S.lamMin S.lamMax S.V ρ →
          (ρ Set.univ).toReal ≤ Mmax →
          IsAlwaysVisible S b hb ρ →
          B ∈ S.bg.carrier →
          ∫ ω, (momentHat S b hb n k ω - ∫ p, p.1 ^ k ∂ρ) ^ 2
            ∂(poissonObsMeasure S b hb n ρ B) ≤ C_k * n⁻¹ * (b ^ (2 * k))⁻¹) := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (momentEnergyWeight_continuousOn (U := S.U) S.hT hk)
      obtain ⟨Mφ, hMφ0, hMφ⟩ := momentPhaseKernel_bdd S.Mclock S.hMclock k
      set Mw' : ℝ := max 1 Mw
      set Mφ' : ℝ := max 1 Mφ
      set C_k : ℝ := ((Mw' * Mφ') ^ 2 / (S.pMin * S.AMin * c0 ^ (2 * k))) * (I_R + 1)
      have hCk_pos : 0 < C_k := by
        have : 0 < Mw' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have : 0 < Mφ' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have := S.hpMin; have := S.hAMin
        positivity
      refine ⟨C_k, hCk_pos, fun _ n b hn hb hb_le ρ B hρ hρ_le hvis hB => ?_⟩
      have : IsFiniteMeasure ρ := hρ.isFinite
      have : IsFiniteMeasure (baseObsMeasure S.T S.U) := baseObsMeasure_isFinite (le_of_lt S.hTU)
      have : IsFiniteMeasure (poissonIntensity S b hb n ρ B) :=
        poissonIntensity_isFinite S hb hb_le hn hρ hB
      obtain ⟨Mφ_bd, hMφ_bd0, hφ_bd⟩ := momentWeightFn_bdd S b hb n hn hk
      have hmean := momentHat_mean S hb hb_le hn hk hρ hvis hB
      have hmean_eq : ∫ x, momentWeightFn S b hb n k x ∂(poissonIntensity S b hb n ρ B) =
          ∫ p, p.1 ^ k ∂ρ := by
        rw [← hmean]; unfold momentHat poissonObsMeasure
        exact (poissonLaw_integral_linearStat _ (measurable_momentWeightFn S b hb n hk) hMφ_bd0 hφ_bd).symm
      rw [← hmean_eq]
      unfold momentHat poissonObsMeasure
      rw [poissonLaw_integral_sq_sub_mean _ (measurable_momentWeightFn S b hb n hk) hMφ_bd0 hφ_bd]
      -- Bound ∫ (momentWeightFn)^2 ∂(poissonIntensity) via integral_withDensity!
      set cfg := S.toTwoCycle b hb
      have hCminus_eq : cfg.Cminus = c0 * b := by
        dsimp only [cfg, MinimaxSetup.toTwoCycle, TwoCycleConfig.Cminus, TwoCycleConfig.d, c0]; ring
      -- Bound directly using lintegral (avoids repeating B AEMeasurable proof!)
      have hsq_int : Integrable (fun x => (momentWeightFn S b hb n k x) ^ 2) (poissonIntensity S b hb n ρ B) :=
        Integrable.mono' (integrable_const (Mφ_bd ^ 2))
          ((measurable_momentWeightFn S b hb n hk).pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd x) 2)
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        hsq_int.aestronglyMeasurable]
      unfold poissonIntensity
      -- Upper bound lintegral on poissonIntensity by lintegral of majorant on baseObsMeasure!
      have hle_lin : ∫⁻ x, ENNReal.ofReal ((momentWeightFn S b hb n k x) ^ 2)
          ∂((baseObsMeasure S.T S.U).withDensity fun x =>
            ENNReal.ofReal (n * S.p (x.2.1, x.2.2) * S.A x *
              recoilSpectrumPhase B ρ (twoCycleVel cfg) x.1 x.2.1 x.2.2)) ≤
          ENNReal.ofReal (C_k * n⁻¹ * (b ^ (2 * k))⁻¹) := by
        -- Use withDensity_apply / lintegral_withDensity_eq_lintegral_mul₀? Even simpler:
        -- poissonIntensity ≤ (baseObsMeasure S.T S.U).withDensity (majorant)!
        set maj : ℝ × ℝ × ℝ → ℝ := fun x =>
          n * S.p (x.2.1, x.2.2) * S.A x * (S.bg.Bmax + Mmax * (Real.sqrt x.1)⁻¹)
        have hmaj_meas : Measurable maj :=
          ((measurable_const.mul (S.hp_meas.comp measurable_snd)).mul S.hA_meas).mul
            (measurable_const.add (measurable_const.mul ((Real.continuous_sqrt.measurable.comp measurable_fst).inv)))
        have hle_meas : poissonIntensity S b hb n ρ B ≤
            (baseObsMeasure S.T S.U).withDensity (fun x => ENNReal.ofReal (maj x)) := by
          unfold poissonIntensity
          refine withDensity_mono ?_
          have hae_pos : ∀ᵐ x ∂(baseObsMeasure S.T S.U), 0 < x.1 := by
            unfold baseObsMeasure
            refine Measure.quasiMeasurePreserving_fst.ae ?_
            have hae_ne : ∀ᵐ E ∂(volume.restrict (Set.Icc S.T S.U)), E ≠ 0 :=
              ae_restrict_of_ae (ae_iff.mpr (by simp))
            filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with E hE hne
            exact lt_of_le_of_ne (le_trans S.hT hE.1) hne.symm
          filter_upwards [hae_pos] with x hxpos
          refine ENNReal.ofReal_le_ofReal ?_
          have hp_pos : 0 < S.p (x.2.1, x.2.2) := lt_of_lt_of_le S.hpMin (S.hp_bounds x.2.1 x.2.2).1
          have hA_pos : 0 < S.A x := lt_of_lt_of_le S.hAMin (S.hA_bounds x.1 x.2.1 x.2.2).1
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold recoilSpectrumPhase
          refine add_le_add (S.bg.nonneg B hB x.1 x.2.1 x.2.2).2 ?_
          have hint_k : Integrable (fun p : ℝ × Vec3 =>
              recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2)) ρ := by
            refine Integrable.mono' (integrable_const (Real.sqrt x.1)⁻¹)
              (measurable_recoilKernel.comp (measurable_const.prodMk
                (measurable_fst.mul (((measurable_snd.sub measurable_const).norm).pow_const 2)))).aestronglyMeasurable ?_
            filter_upwards with p
            rw [Real.norm_of_nonneg (recoilKernel_nonneg _ _)]
            exact recoilKernel_le_inv_sqrt _ _ hxpos
          calc ∫ p, recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2) ∂ρ
              ≤ ∫ _, (Real.sqrt x.1)⁻¹ ∂ρ := integral_mono hint_k (integrable_const _) fun p =>
                  recoilKernel_le_inv_sqrt _ _ hxpos
            _ = (ρ Set.univ).toReal * (Real.sqrt x.1)⁻¹ := by simp [Measure.real]
            _ ≤ Mmax * (Real.sqrt x.1)⁻¹ := mul_le_mul_of_nonneg_right hρ_le (by positivity)
        calc ∫⁻ x, ENNReal.ofReal ((momentWeightFn S b hb n k x) ^ 2) ∂(poissonIntensity S b hb n ρ B)
            ≤ ∫⁻ x, ENNReal.ofReal ((momentWeightFn S b hb n k x) ^ 2)
                ∂((baseObsMeasure S.T S.U).withDensity fun x => ENNReal.ofReal (maj x)) :=
              lintegral_mono' hle_meas le_rfl
          _ = ∫⁻ x, ENNReal.ofReal (maj x) * ENNReal.ofReal ((momentWeightFn S b hb n k x) ^ 2)
                ∂(baseObsMeasure S.T S.U) :=
              lintegral_withDensity_eq_lintegral_mul _ hmaj_meas.ennreal_ofReal
                ((measurable_momentWeightFn S b hb n hk).pow_const 2).ennreal_ofReal
          _ ≤ ∫⁻ x, ENNReal.ofReal (((Mw' * Mφ') ^ 2 / (S.pMin * S.AMin * c0 ^ (2 * k))) *
                n⁻¹ * (b ^ (2 * k))⁻¹ * (S.bg.Bmax + Mmax * (Real.sqrt x.1)⁻¹))
                ∂(baseObsMeasure S.T S.U) := by
              refine lintegral_mono_ae ?_
              have hae_Icc : ∀ᵐ x ∂(baseObsMeasure S.T S.U), x.1 ∈ Set.Icc S.T S.U := by
                unfold baseObsMeasure
                exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
              filter_upwards [hae_Icc] with x hx
              have hp := S.hp_bounds x.2.1 x.2.2
              have hA := S.hA_bounds x.1 x.2.1 x.2.2
              have hp_pos : 0 < S.p (x.2.1, x.2.2) := lt_of_lt_of_le S.hpMin hp.1
              have hA_pos : 0 < S.A x := lt_of_lt_of_le S.hAMin hA.1
              have hmaj_nn : 0 ≤ maj x := by dsimp only [maj]; have := S.bg.hBmax; positivity
              rw [← ENNReal.ofReal_mul hmaj_nn]
              refine ENNReal.ofReal_le_ofReal ?_
              unfold momentWeightFn
              simp only [hx, ↓reduceIte]
              dsimp only [maj]
              have hnum_sq : (momentEnergyWeight S.T k x.1 * momentPhaseKernel S.Mclock k x.2.1 x.2.2) ^ 2 ≤
                  (Mw' * Mφ') ^ 2 := by
                have h1 : |momentEnergyWeight S.T k x.1 * momentPhaseKernel S.Mclock k x.2.1 x.2.2| ≤ Mw' * Mφ' := by
                  rw [abs_mul]
                  exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hMw x.1 hx) (le_max_right _ _))
                    (le_trans (hMφ x.2.1 x.2.2) (le_max_right _ _)) (abs_nonneg _)
                    (le_trans zero_le_one (le_max_left _ _))
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              have hden_ge : n * S.pMin * S.AMin * (c0 * b) ^ (2 * k) ≤
                  n * S.p (x.2.1, x.2.2) * S.A x * (cfg.Cminus ^ k) ^ 2 := by
                rw [hCminus_eq, ← pow_mul, mul_comm k 2]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hp.1 (le_of_lt hn)) hA.1 (le_of_lt S.hAMin) (by positivity))
                  (by positivity)
              have hsimp : n * S.p (x.2.1, x.2.2) * S.A x * (S.bg.Bmax + Mmax * (Real.sqrt x.1)⁻¹) *
                  ((momentEnergyWeight S.T k x.1 * momentPhaseKernel S.Mclock k x.2.1 x.2.2) /
                    (n * S.p (x.2.1, x.2.2) * S.A x * cfg.Cminus ^ k)) ^ 2 =
                  ((momentEnergyWeight S.T k x.1 * momentPhaseKernel S.Mclock k x.2.1 x.2.2) ^ 2 /
                    (n * S.p (x.2.1, x.2.2) * S.A x * (cfg.Cminus ^ k) ^ 2)) *
                    (S.bg.Bmax + Mmax * (Real.sqrt x.1)⁻¹) := by
                have hne : n * S.p (x.2.1, x.2.2) * S.A x ≠ 0 := by positivity
                have hCne : cfg.Cminus ^ k ≠ 0 := by rw [hCminus_eq]; positivity
                field_simp [hne, hCne]
              rw [hsimp]
              refine mul_le_mul_of_nonneg_right ?_ (by have := S.bg.hBmax; positivity)
              have hfrac : (momentEnergyWeight S.T k x.1 * momentPhaseKernel S.Mclock k x.2.1 x.2.2) ^ 2 /
                  (n * S.p (x.2.1, x.2.2) * S.A x * (cfg.Cminus ^ k) ^ 2) ≤
                  (Mw' * Mφ') ^ 2 / (n * S.pMin * S.AMin * (c0 * b) ^ (2 * k)) :=
                div_le_div₀ (sq_nonneg _) hnum_sq (by have := S.hpMin; have := S.hAMin; positivity) hden_ge
              refine le_trans hfrac (le_of_eq ?_)
              rw [mul_pow]
              have := ne_of_gt hn; have := ne_of_gt S.hpMin; have := ne_of_gt S.hAMin
              have : c0 ^ (2 * k) ≠ 0 := by positivity
              have : b ^ (2 * k) ≠ 0 := by positivity
              field_simp; rw [mul_pow]; ring
          _ = ENNReal.ofReal (((Mw' * Mφ') ^ 2 / (S.pMin * S.AMin * c0 ^ (2 * k))) *
                n⁻¹ * (b ^ (2 * k))⁻¹ * I_R) := by
              have hfin_torus : IsFiniteMeasure
                  ((ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))).prod
                    (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))) := by
                constructor
                rw [← Set.univ_prod_univ, Measure.prod_prod]
                simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
                have hpi : ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi) = 1 := by
                  rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
                rw [hpi, mul_one]; exact ENNReal.one_lt_top
              have hprod_int : Integrable (fun x : ℝ × ℝ × ℝ =>
                  ((Mw' * Mφ') ^ 2 / (S.pMin * S.AMin * c0 ^ (2 * k))) *
                    n⁻¹ * (b ^ (2 * k))⁻¹ * (S.bg.Bmax + Mmax * (Real.sqrt x.1)⁻¹)) (baseObsMeasure S.T S.U) := by
                have hfst : Integrable (fun x : ℝ × ℝ × ℝ => (Real.sqrt x.1)⁻¹) (baseObsMeasure S.T S.U) := by
                  unfold baseObsMeasure; exact hsqrt_int.comp_fst _
                exact ((integrable_const S.bg.Bmax).add (hfst.const_mul Mmax)).const_mul _
              rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
                (Filter.Eventually.of_forall fun _ => by have := S.bg.hBmax; have := S.hpMin; have := S.hAMin; positivity)]
              congr 1
              rw [integral_const_mul]
              congr 1
              have hfst : Integrable (fun x : ℝ × ℝ × ℝ => (Real.sqrt x.1)⁻¹) (baseObsMeasure S.T S.U) := by
                unfold baseObsMeasure; exact hsqrt_int.comp_fst _
              rw [integral_add (integrable_const S.bg.Bmax) (hfst.const_mul Mmax),
                integral_const, smul_eq_mul, Measure.real, baseObsMeasure_univ (le_of_lt S.hTU),
                ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt S.hTU)), integral_const_mul]
              have hE_int : ∫ x : ℝ × ℝ × ℝ, (Real.sqrt x.1)⁻¹ ∂(baseObsMeasure S.T S.U) =
                  ∫ E in Set.Icc S.T S.U, (Real.sqrt E)⁻¹ := by
                unfold baseObsMeasure
                rw [integral_prod _ hfst]
                have hconst_int : ∀ E : ℝ, ∫ _ : ℝ × ℝ, (Real.sqrt E)⁻¹
                    ∂((ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc 0 (2 * Real.pi))).prod
                      (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc 0 (2 * Real.pi)))) =
                    (Real.sqrt E)⁻¹ := by
                  intro E
                  rw [integral_const, smul_eq_mul, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
                  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
                  have hpi : ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi) = 1 := by
                    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
                  rw [hpi, mul_one, ENNReal.toReal_one, one_mul]
                simp_rw [hconst_int]
              rw [hE_int]
          _ ≤ ENNReal.ofReal (C_k * n⁻¹ * (b ^ (2 * k))⁻¹) := by
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [C_k]
              have hnn : 0 ≤ ((Mw' * Mφ') ^ 2 / (S.pMin * S.AMin * c0 ^ (2 * k))) * n⁻¹ * (b ^ (2 * k))⁻¹ := by
                have := S.hpMin; have := S.hAMin; positivity
              nlinarith
      calc (∫⁻ x, ENNReal.ofReal ((momentWeightFn S b hb n k x) ^ 2) ∂(poissonIntensity S b hb n ρ B)).toReal
          ≤ (ENNReal.ofReal (C_k * n⁻¹ * (b ^ (2 * k))⁻¹)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lin
        _ = C_k * n⁻¹ * (b ^ (2 * k))⁻¹ := ENNReal.toReal_ofReal (by positivity)
    · exact ⟨1, zero_lt_one, fun h => absurd h hk⟩
  choose Ck hCk_pos hCk using hex_k
  set C_var : ℝ := ∑ k ∈ Finset.Icc 1 (2 * K), Ck k
  have hCvar_pos : 0 < C_var :=
    Finset.sum_pos (fun k _ => hCk_pos k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  set C_mom : ℝ := max C_var ((2 * (K : ℝ)) * Real.sqrt C_var)
  have hCmom_pos : 0 < C_mom := lt_of_lt_of_le hCvar_pos (le_max_left _ _)
  refine ⟨C_mom, hCmom_pos, fun n b hn hb hb_le ρ B hρ hρ_le hvis hB => ?_⟩
  have : IsFiniteMeasure ρ := hρ.isFinite
  have : IsFiniteMeasure (poissonIntensity S b hb n ρ B) :=
    poissonIntensity_isFinite S hb hb_le hn hρ hB
  have hfin_obs : IsFiniteMeasure (poissonObsMeasure S b hb n ρ B) := by
    unfold poissonObsMeasure; infer_instance
  have hvar_all : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * K →
      ∫ ω, (momentHat S b hb n k ω - ∫ p, p.1 ^ k ∂ρ) ^ 2
        ∂(poissonObsMeasure S b hb n ρ B) ≤ C_var * n⁻¹ * (b ^ (2 * k))⁻¹ := by
    intro k hk1 hk2
    have hle_sum : Ck k ≤ C_var :=
      Finset.single_le_sum (fun j _ => le_of_lt (hCk_pos j)) (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
    exact le_trans (hCk k hk1 n b hn hb hb_le ρ B hρ hρ_le hvis hB)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_sum (by positivity)) (by positivity))
  refine ⟨fun k hk1 hk2 => le_trans (hvar_all k hk1 hk2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)), ?_⟩
  -- Deduce L¹ bound for ∑_{k=1}^{2K} |momentHat k - μ_k| via Cauchy-Schwarz on each k!
  have hL1_k : ∀ k ∈ Finset.Icc 1 (2 * K),
      ∫⁻ ω, ENNReal.ofReal |momentHat S b hb n k ω - ∫ p, p.1 ^ k ∂ρ|
        ∂(poissonObsMeasure S b hb n ρ B) ≤
      ENNReal.ofReal (Real.sqrt C_var * n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2 : k ≤ 2 * K := (Finset.mem_Icc.mp hk).2
    obtain ⟨Mφ_bd, hMφ_bd0, hφ_bd⟩ := momentWeightFn_bdd S b hb n hn hk1
    set μk : ℝ := ∫ p, p.1 ^ k ∂ρ
    have hX_meas : Measurable (fun ω => |momentHat S b hb n k ω - μk|) :=
      ((measurable_momentHat S b hb n hk1).sub measurable_const).abs
    have hX_int : Integrable (fun ω => |momentHat S b hb n k ω - μk|) (poissonObsMeasure S b hb n ρ B) := by
      refine poissonLaw_integrable_of_poly_bound _ hX_meas (C := Mφ_bd + |μk|) (d := 1) (by positivity) fun ω => ?_
      rw [Real.norm_of_nonneg (abs_nonneg _), pow_one]
      have h1 : |momentHat S b hb n k ω| ≤ Mφ_bd * (ω.1 : ℝ) := by
        unfold momentHat linearStat
        calc |∑ i : Fin ω.1, momentWeightFn S b hb n k (ω.2 i)|
            ≤ ∑ i : Fin ω.1, |momentWeightFn S b hb n k (ω.2 i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin ω.1, Mφ_bd := Finset.sum_le_sum fun _ _ => hφ_bd _
          _ = (ω.1 : ℝ) * Mφ_bd := by simp
          _ = Mφ_bd * (ω.1 : ℝ) := mul_comm _ _
      calc |momentHat S b hb n k ω - μk| ≤ |momentHat S b hb n k ω| + |μk| := abs_sub _ _
        _ ≤ Mφ_bd * (ω.1 : ℝ) + |μk| := add_le_add_left h1 _
        _ ≤ (Mφ_bd + |μk|) * ((ω.1 : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) ω.1, abs_nonneg μk]
    have hX2_int : Integrable (fun ω => (momentHat S b hb n k ω - μk) ^ 2) (poissonObsMeasure S b hb n ρ B) := by
      refine poissonLaw_integrable_of_poly_bound _ (((measurable_momentHat S b hb n hk1).sub measurable_const).pow_const 2)
        (C := (Mφ_bd + |μk|) ^ 2) (d := 2) (by positivity) fun ω => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have h1 : |momentHat S b hb n k ω - μk| ≤ (Mφ_bd + |μk|) * ((ω.1 : ℝ) + 1) := by
        have h1' : |momentHat S b hb n k ω| ≤ Mφ_bd * (ω.1 : ℝ) := by
          unfold momentHat linearStat
          calc |∑ i : Fin ω.1, momentWeightFn S b hb n k (ω.2 i)|
              ≤ ∑ i : Fin ω.1, |momentWeightFn S b hb n k (ω.2 i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin ω.1, Mφ_bd := Finset.sum_le_sum fun _ _ => hφ_bd _
            _ = Mφ_bd * (ω.1 : ℝ) := by simp [mul_comm]
        calc |momentHat S b hb n k ω - μk| ≤ |momentHat S b hb n k ω| + |μk| := abs_sub _ _
          _ ≤ Mφ_bd * (ω.1 : ℝ) + |μk| := add_le_add_left h1' _
          _ ≤ (Mφ_bd + |μk|) * ((ω.1 : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) ω.1, abs_nonneg μk]
      calc |momentHat S b hb n k ω - μk| ^ 2 ≤ ((Mφ_bd + |μk|) * ((ω.1 : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (Mφ_bd + |μk|) ^ 2 * ((ω.1 : ℝ) + 1) ^ 2 := by ring
    -- Cauchy-Schwarz on probability measure P: (∫ |X| dP)^2 ≤ ∫ X^2 dP!
    have hCS : (∫ ω, |momentHat S b hb n k ω - μk| ∂(poissonObsMeasure S b hb n ρ B)) ^ 2 ≤
        ∫ ω, (momentHat S b hb n k ω - μk) ^ 2 ∂(poissonObsMeasure S b hb n ρ B) := by
      set E1 := ∫ ω, |momentHat S b hb n k ω - μk| ∂(poissonObsMeasure S b hb n ρ B)
      have h0 : 0 ≤ ∫ ω, (|momentHat S b hb n k ω - μk| - E1) ^ 2 ∂(poissonObsMeasure S b hb n ρ B) :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun ω => (|momentHat S b hb n k ω - μk| - E1) ^ 2) =
          fun ω => ((momentHat S b hb n k ω - μk) ^ 2 - (2 * E1) * |momentHat S b hb n k ω - μk|) + E1 ^ 2 := by
        funext ω; rw [sub_sq, sq_abs]; ring
      have hsub_int : Integrable (fun ω => (momentHat S b hb n k ω - μk) ^ 2 - (2 * E1) * |momentHat S b hb n k ω - μk|)
          (poissonObsMeasure S b hb n ρ B) := hX2_int.sub (hX_int.const_mul (2 * E1))
      rw [hexp, integral_add hsub_int (integrable_const (E1 ^ 2)),
        integral_sub hX2_int (hX_int.const_mul (2 * E1)), integral_const_mul, integral_const, smul_eq_mul] at h0
      have hp : (poissonObsMeasure S b hb n ρ B).real Set.univ = 1 := by
        unfold poissonObsMeasure; simp [Measure.real]
      rw [hp] at h0
      linarith
    have hE1_le : ∫ ω, |momentHat S b hb n k ω - μk| ∂(poissonObsMeasure S b hb n ρ B) ≤
        Real.sqrt C_var * n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹ := by
      have hb_pow : b ^ (4 * K) ≤ b ^ (2 * k) :=
        pow_le_pow_of_le_one (le_of_lt hb) (le_trans hb_le S.hb0_le) (by omega)
      have hvar_k : ∫ ω, (momentHat S b hb n k ω - μk) ^ 2 ∂(poissonObsMeasure S b hb n ρ B) ≤
          (Real.sqrt C_var * n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) ^ 2 := by
        have hsq_rhs : (Real.sqrt C_var * n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) ^ 2 =
            C_var * n⁻¹ * (b ^ (2 * K))⁻¹ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hCvar_pos)]
          have hn_rpow : (n ^ (-(1 / 2 : ℝ))) ^ 2 = n⁻¹ := by
            rw [← Real.rpow_natCast (n ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul (le_of_lt hn)]
            norm_num; exact Real.rpow_neg_one n
          rw [hn_rpow]
        have hinv_le : (b ^ (2 * k))⁻¹ ≤ (b ^ (2 * K))⁻¹ ^ 2 := by
          have h4k : (b ^ (2 * K))⁻¹ ^ 2 = (b ^ (4 * K))⁻¹ := by
            rw [inv_pow, ← pow_mul]; congr 2; ring
          rw [h4k]
          exact inv_anti₀ (pow_pos hb _) hb_pow
        rw [hsq_rhs]
        exact le_trans (hvar_all k hk1 hk2) (mul_le_mul_of_nonneg_left hinv_le (by positivity))
      exact le_of_sq_le_sq (le_trans hCS hvar_k) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hX_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hE1_le
  -- Sum over k ∈ Finset.Icc 1 (2 * K)!
  have hsum_ofReal : ∀ ω : PPPConfig,
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (2 * K), |momentHat S b hb n k ω - ∫ p, p.1 ^ k ∂ρ|) =
      ∑ k ∈ Finset.Icc 1 (2 * K), ENNReal.ofReal |momentHat S b hb n k ω - ∫ p, p.1 ^ k ∂ρ| :=
    fun ω => ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
  simp_rw [hsum_ofReal]
  have hmeas_sum : ∀ k ∈ Finset.Icc 1 (2 * K),
      Measurable (fun ω : PPPConfig => ENNReal.ofReal |momentHat S b hb n k ω - ∫ p, p.1 ^ k ∂ρ|) :=
    fun k hk => (((measurable_momentHat S b hb n (Finset.mem_Icc.mp hk).1).sub measurable_const).abs).ennreal_ofReal
  rw [lintegral_finsetSum _ hmeas_sum]
  calc ∑ k ∈ Finset.Icc 1 (2 * K),
        ∫⁻ ω, ENNReal.ofReal |momentHat S b hb n k ω - ∫ p, p.1 ^ k ∂ρ|
          ∂(poissonObsMeasure S b hb n ρ B)
      ≤ ∑ _ ∈ Finset.Icc 1 (2 * K),
          ENNReal.ofReal (Real.sqrt C_var * n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) :=
        Finset.sum_le_sum hL1_k
    _ = ENNReal.ofReal ((2 * (K : ℝ)) * (Real.sqrt C_var * n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard : 2 * K + 1 - 1 = 2 * K := by omega
        rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
    _ ≤ ENNReal.ofReal (C_mom * n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : (2 * (K : ℝ)) * Real.sqrt C_var ≤ C_mom := le_max_right _ _
        have hnn : 0 ≤ n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹ := by positivity
        calc (2 * (K : ℝ)) * (Real.sqrt C_var * n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)
            = ((2 * (K : ℝ)) * Real.sqrt C_var) * (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) := by ring
          _ ≤ C_mom * (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) := mul_le_mul_of_nonneg_right hle hnn
          _ = C_mom * n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹ := by ring

/-! ## Section 4: Smooth Radial Shell Bump (`exists_radial_shell_bump`) -/

/-- Existence of a smooth nonnegative normalized radial shell bump `η₀` supported in `(L, L + δ₀)`
satisfying all hypotheses of `thm5_almost_coincident_halos`. -/
lemma exists_radial_shell_bump {L δ0 : ℝ} (hL : 0 < L) (hδ0 : 0 < δ0) (m : ℕ) :
    ∃ η0 : ℝ → ℝ,
      ContDiff ℝ (2 * m + 2) (fun v : Vec3 => η0 ‖v‖) ∧
      (∀ u, 0 ≤ η0 u) ∧
      (∀ u, u ≤ L ∨ L + δ0 ≤ u → η0 u = 0) ∧
      (∫ v : Vec3, η0 ‖v‖ = 1) := by
  let b : ContDiffBump (L + δ0 / 2) :=
    { rIn := δ0 / 4
      rOut := δ0 / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hb_zero_out : ∀ u : ℝ, u ≤ L ∨ L + δ0 ≤ u → b u = 0 := by
    intro u hu
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq]
    rcases hu with h1 | h2
    · rw [abs_of_nonpos (by linarith)]; dsimp only [b]; linarith
    · rw [abs_of_nonneg (by linarith)]; dsimp only [b]; linarith
  have hb_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun v : Vec3 => b ‖v‖) := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v = 0
    · -- Near v = 0, ‖w‖ < L so b ‖w‖ = 0 identically!
      have hev : (fun w : Vec3 => b ‖w‖) =ᶠ[nhds v] (fun _ => (0 : ℝ)) := by
        filter_upwards [Metric.ball_mem_nhds v hL] with w hw
        rw [hv, Metric.mem_ball, dist_zero_right] at hw
        exact hb_zero_out ‖w‖ (Or.inl (le_of_lt hw))
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact (b.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp v (contDiffAt_norm ℝ hv)
  have hb_int : Integrable (fun v : Vec3 => b ‖v‖) volume := by
    refine Continuous.integrable_of_hasCompactSupport (hb_smooth.continuous) ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) (L + δ0)) ?_
    intro v hv
    rw [Function.mem_support] at hv
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hv (hb_zero_out ‖v‖ (Or.inr (le_of_lt hgt)))
  -- Show I := ∫ v : Vec3, b ‖v‖ > 0!
  set I : ℝ := ∫ v : Vec3, b ‖v‖
  have hI_pos : 0 < I := by
    set v₀ : Vec3 := WithLp.toLp 2 ![L + δ0 / 2, 0, 0]
    have hv₀_norm : ‖v₀‖ = L + δ0 / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [v₀, Fin.sum_univ_three, Real.sqrt_sq (by positivity : 0 ≤ L + δ0 / 2)]
    have hpos_v₀ : 0 < b ‖v₀‖ := by
      rw [hv₀_norm]
      exact b.pos_of_mem_ball (Metric.mem_ball_self (by dsimp only [b]; positivity))
    exact integral_pos_of_integrable_nonneg_nonzero hb_smooth.continuous hb_int
      (fun _ => b.nonneg) (ne_of_gt hpos_v₀)
  refine ⟨fun u => I⁻¹ * b u, ?_, fun u => mul_nonneg (inv_nonneg.mpr (le_of_lt hI_pos)) b.nonneg,
    fun u hu => by dsimp only; rw [hb_zero_out u hu, mul_zero], ?_⟩
  · exact contDiff_const.mul (hb_smooth.of_le (WithTop.coe_le_coe.mpr le_top))
  · rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hI_pos)]

end DarkMatterRotation
