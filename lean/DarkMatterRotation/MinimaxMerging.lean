/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DarkMatterRotation.Core
public import DarkMatterRotation.AlmostCoincidentHalos
public import DarkMatterRotation.MinimaxCommon

/-!
# Theorem 7: minimax rate for merging masses

Proves `thm7_minimax_merging_masses`.
-/

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators
open MeasureTheory Filter Topology Real

/-! ## Part 1A: Basic Kantorovich--Rubinstein `wasserstein1` Properties -/

section Wasserstein1Basics

private lemma lipschitzWith_one_abs_sub_le {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x y : ℝ) :
    |f x - f y| ≤ |x - y| := by
  have h := hf.dist_le_mul x y
  simpa [Real.dist_eq] using h

private lemma lipschitzWith_one_integrable {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun x : ℝ => x) μ) :
    Integrable f μ := by
  have hdom : Integrable (fun x : ℝ => |f 0| + |x|) μ :=
    (integrable_const |f 0|).add hint.abs
  refine hdom.mono' hf.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  have h1 := lipschitzWith_one_abs_sub_le hf x 0
  rw [sub_zero] at h1
  have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
  linarith

private lemma wasserstein1_bddAbove {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    BddAbove { r : ℝ | ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| } := by
  refine ⟨(∫ x, |x| ∂μ) + (∫ x, |x| ∂ν), ?_⟩
  rintro r ⟨f, hf, rfl⟩
  have hfμ : Integrable f μ := lipschitzWith_one_integrable hf hμ
  have hfν : Integrable f ν := lipschitzWith_one_integrable hf hν
  have hsub_eq : (∫ x, f x ∂μ) - (∫ x, f x ∂ν) =
      (∫ x, (f x - f 0) ∂μ) - (∫ x, (f x - f 0) ∂ν) := by
    rw [integral_sub hfμ (integrable_const _), integral_sub hfν (integrable_const _),
      integral_const, integral_const, Measure.real, Measure.real,
      measure_univ, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  rw [hsub_eq]
  have hb1 : |∫ x, (f x - f 0) ∂μ| ≤ ∫ x, |x| ∂μ := by
    calc |∫ x, (f x - f 0) ∂μ|
        = ‖∫ x, (f x - f 0) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖f x - f 0‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, |x| ∂μ := integral_mono (hfμ.sub (integrable_const _)).norm hμ.abs fun x => by
          simpa [Real.norm_eq_abs] using lipschitzWith_one_abs_sub_le hf x 0
  have hb2 : |∫ x, (f x - f 0) ∂ν| ≤ ∫ x, |x| ∂ν := by
    calc |∫ x, (f x - f 0) ∂ν|
        = ‖∫ x, (f x - f 0) ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖f x - f 0‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x, |x| ∂ν := integral_mono (hfν.sub (integrable_const _)).norm hν.abs fun x => by
          simpa [Real.norm_eq_abs] using lipschitzWith_one_abs_sub_le hf x 0
  have htri := abs_sub (∫ x, (f x - f 0) ∂μ) (∫ x, (f x - f 0) ∂ν)
  linarith

private lemma wasserstein1_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    0 ≤ wasserstein1 μ ν := by
  unfold wasserstein1
  refine le_csSup (wasserstein1_bddAbove hμ hν) ⟨fun _ => 0, (LipschitzWith.const 0).weaken (zero_le (a := (1 : NNReal))), ?_⟩
  simp

private lemma wasserstein1_symm (μ ν : Measure ℝ) :
    wasserstein1 μ ν = wasserstein1 ν μ := by
  unfold wasserstein1
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, abs_sub_comm _ _⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, abs_sub_comm _ _⟩

private lemma wasserstein1_ge_of_lipschitz {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ wasserstein1 μ ν :=
  le_csSup (wasserstein1_bddAbove hμ hν) ⟨f, hf, rfl⟩

private lemma wasserstein1_triangle {μ ν τ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν)
    (hτ : Integrable (fun x : ℝ => x) τ) :
    wasserstein1 μ τ ≤ wasserstein1 μ ν + wasserstein1 ν τ := by
  unfold wasserstein1
  refine csSup_le ⟨0, fun _ => 0, (LipschitzWith.const 0).weaken (zero_le (a := (1 : NNReal))), by simp⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  have h1 : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ wasserstein1 μ ν :=
    wasserstein1_ge_of_lipschitz hμ hν hf
  have h2 : |∫ x, f x ∂ν - ∫ x, f x ∂τ| ≤ wasserstein1 ν τ :=
    wasserstein1_ge_of_lipschitz hν hτ hf
  have htri : |∫ x, f x ∂μ - ∫ x, f x ∂τ| ≤
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| + |∫ x, f x ∂ν - ∫ x, f x ∂τ| := by
    have := abs_add_le ((∫ x, f x ∂μ) - (∫ x, f x ∂ν)) ((∫ x, f x ∂ν) - (∫ x, f x ∂τ))
    simpa [sub_add_sub_cancel] using this
  exact le_trans htri (add_le_add h1 h2)

private lemma integrable_id_of_Icc_support {a b : ℝ} (_hab : a ≤ b) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc a b)ᶜ = 0) :
    Integrable (fun x : ℝ => x) μ := by
  refine (integrable_const (max |a| |b|)).mono' continuous_id.aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by rw [ae_iff]; convert hsupp using 1
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs]
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    exact le_trans hx.2 (le_trans (le_abs_self b) (le_max_right _ _))
  · rw [abs_of_neg hx0]
    have ha : -a ≤ |a| := neg_le_abs a
    exact le_trans (by linarith [hx.1]) (le_trans ha (le_max_left _ _))

private lemma wasserstein1_le_of_anchored {a C : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν)
    (hbound : ∀ f : ℝ → ℝ, LipschitzWith 1 f → f a = 0 →
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ C) :
    wasserstein1 μ ν ≤ C := by
  unfold wasserstein1
  refine csSup_le ⟨0, fun _ => 0, (LipschitzWith.const 0).weaken (zero_le (a := (1 : NNReal))), by simp⟩ ?_
  rintro r ⟨g, hg, rfl⟩
  let f : ℝ → ℝ := fun x => g x - g a
  have hf : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [f, Real.dist_eq, sub_sub_sub_cancel_right] using hg.dist_le_mul x y
  have hfa : f a = 0 := sub_self (g a)
  have hgμ : Integrable g μ := lipschitzWith_one_integrable hg hμ
  have hgν : Integrable g ν := lipschitzWith_one_integrable hg hν
  have heq : (∫ x, g x ∂μ) - (∫ x, g x ∂ν) = (∫ x, f x ∂μ) - (∫ x, f x ∂ν) := by
    dsimp only [f]
    rw [integral_sub hgμ (integrable_const _), integral_sub hgν (integrable_const _),
      integral_const, integral_const, Measure.real, Measure.real,
      measure_univ, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  rw [heq]
  exact hbound f hf hfa

private lemma wasserstein1_le_two_mul_diam {a b : ℝ} (hab : a ≤ b) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Icc a b)ᶜ = 0) (hν : ν (Set.Icc a b)ᶜ = 0) :
    wasserstein1 μ ν ≤ 2 * (b - a) := by
  have hintμ := integrable_id_of_Icc_support hab hμ
  have hintν := integrable_id_of_Icc_support hab hν
  refine wasserstein1_le_of_anchored (a := a) hintμ hintν fun f hf hfa => ?_
  have hbd_Icc : ∀ x ∈ Set.Icc a b, |f x| ≤ b - a := fun x hx => by
    have h1 := lipschitzWith_one_abs_sub_le hf x a
    rw [hfa, sub_zero, abs_of_nonneg (sub_nonneg.mpr hx.1)] at h1
    linarith [hx.2]
  have h1 : |∫ x, f x ∂μ| ≤ b - a := by
    have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by rw [ae_iff]; convert hμ using 1
    calc |∫ x, f x ∂μ| = ‖∫ x, f x ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (b - a) ∂μ := integral_mono_ae (lipschitzWith_one_integrable hf hintμ).norm
            (integrable_const _) (by filter_upwards [hae] with x hx; rw [Real.norm_eq_abs]; exact hbd_Icc x hx)
      _ = b - a := by rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have h2 : |∫ x, f x ∂ν| ≤ b - a := by
    have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc a b := by rw [ae_iff]; convert hν using 1
    calc |∫ x, f x ∂ν| = ‖∫ x, f x ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖f x‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (b - a) ∂ν := integral_mono_ae (lipschitzWith_one_integrable hf hintν).norm
            (integrable_const _) (by filter_upwards [hae] with x hx; rw [Real.norm_eq_abs]; exact hbd_Icc x hx)
      _ = b - a := by rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have htri := abs_sub (∫ x, f x ∂μ) (∫ x, f x ∂ν)
  linarith

/-- Alternating-support 1-Wasserstein lower bound: if probability measures `μ` and `ν` are
supported on sets separated by at least `ε > 0`, then `wasserstein1 μ ν ≥ ε`. -/
private lemma wasserstein1_ge_of_separated_supports {S1 S2 : Set ℝ} {ε : ℝ}
    (_hε : 0 ≤ ε) (hS2_ne : S2.Nonempty)
    (hsep : ∀ x ∈ S1, ∀ y ∈ S2, ε ≤ |x - y|)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_int : Integrable (fun x : ℝ => x) μ) (hν_int : Integrable (fun x : ℝ => x) ν)
    (hμ_supp : μ S1ᶜ = 0) (hν_supp : ν S2ᶜ = 0) :
    ε ≤ wasserstein1 μ ν := by
  let f : ℝ → ℝ := fun t => Metric.infDist t S2
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, f]
    rw [abs_le]
    have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := S2)
    have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := S2)
    rw [dist_comm] at h2
    rw [Real.dist_eq] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hf_le := wasserstein1_ge_of_lipschitz hμ_int hν_int hf_lip
  have hint_ν : ∫ t, f t ∂ν = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hae : ∀ᵐ t ∂ν, t ∈ S2 := by rw [ae_iff]; convert hν_supp using 1
    filter_upwards [hae] with t ht
    exact Metric.infDist_zero_of_mem ht
  have hint_μ : ε ≤ ∫ t, f t ∂μ := by
    have hae : ∀ᵐ t ∂μ, t ∈ S1 := by rw [ae_iff]; convert hμ_supp using 1
    have hge_ae : ∀ᵐ t ∂μ, ε ≤ f t := by
      filter_upwards [hae] with t ht
      exact (Metric.le_infDist hS2_ne).mpr fun y hy => by
        rw [Real.dist_eq]; exact hsep t ht y hy
    calc ε = ∫ _t, ε ∂μ := by rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      _ ≤ ∫ t, f t ∂μ := integral_mono_ae (integrable_const ε) (lipschitzWith_one_integrable hf_lip hμ_int) hge_ae
  calc ε ≤ ∫ t, f t ∂μ := hint_μ
    _ = (∫ t, f t ∂μ) - (∫ t, f t ∂ν) := by rw [hint_ν, sub_zero]
    _ ≤ |∫ t, f t ∂μ - ∫ t, f t ∂ν| := le_abs_self _
    _ ≤ wasserstein1 μ ν := hf_le

end Wasserstein1Basics

/-! ## Part 1B: Iterated Moving-Average Smoother `boxAvg^[N]` -/

section BoxAverageSmoothing

/-- Centered moving average `(boxAvg h g)(x) = (2h)⁻¹ ∫_{x-h}^{x+h} g(t) dt`. -/
private noncomputable def boxAvg (h : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 * h)⁻¹ * ∫ t in (x - h)..(x + h), g t

private lemma boxAvg_eq_shift (h : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    boxAvg h g x = (2 * h)⁻¹ * ∫ u in (-h)..h, g (u + x) := by
  unfold boxAvg
  congr 1
  have h1 := intervalIntegral.integral_comp_add_right (f := g) (a := -h) (b := h) (d := x)
  have ha : -h + x = x - h := by ring
  have hb : h + x = x + h := by ring
  rw [ha, hb] at h1
  exact h1.symm

private lemma boxAvg_lipschitz {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    LipschitzWith 1 (boxAvg h g) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hint_x : IntervalIntegrable (fun u : ℝ => g (u + x)) volume (-h) h :=
    (hg.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable (-h) h
  have hint_y : IntervalIntegrable (fun u : ℝ => g (u + y)) volume (-h) h :=
    (hg.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable (-h) h
  rw [boxAvg_eq_shift, boxAvg_eq_shift, ← mul_sub,
    ← intervalIntegral.integral_sub hint_x hint_y,
    abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
  have hbd : |∫ u in (-h)..h, (g (u + x) - g (u + y))| ≤ |x - y| * (h - -h) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -h) (b := h)
      (C := |x - y|) (f := fun u => g (u + x) - g (u + y)) (fun u _ => by
        rw [Real.norm_eq_abs]
        have hlip := lipschitzWith_one_abs_sub_le hg (u + x) (u + y)
        simpa [add_sub_add_left_eq_sub] using hlip)
    rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < h - -h)] at hnorm
    exact hnorm
  calc (2 * h)⁻¹ * |∫ u in (-h)..h, (g (u + x) - g (u + y))|
      ≤ (2 * h)⁻¹ * (|x - y| * (h - -h)) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (by linarith))
    _ = |x - y| := by
        have h2h : 2 * h ≠ 0 := by linarith
        have hsub : h - -h = 2 * h := by ring
        rw [hsub]; field_simp [h2h]

private lemma boxAvg_approx_le {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (x : ℝ) :
    |boxAvg h g x - g x| ≤ h := by
  rw [boxAvg_eq_shift]
  have hconst : g x = (2 * h)⁻¹ * ∫ _u in (-h)..h, g x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have h2h : 2 * h ≠ 0 := by linarith
    have hsub : h - -h = 2 * h := by ring
    rw [hsub]; field_simp [h2h]
  conv_lhs => rw [hconst]
  have hint_x : IntervalIntegrable (fun u : ℝ => g (u + x)) volume (-h) h :=
    (hg.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable (-h) h
  have hint_c : IntervalIntegrable (fun _u : ℝ => g x) volume (-h) h :=
    continuous_const.intervalIntegrable (-h) h
  rw [← mul_sub, ← intervalIntegral.integral_sub hint_x hint_c,
    abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
  have hbd : |∫ u in (-h)..h, (g (u + x) - g x)| ≤ h * (h - -h) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -h) (b := h)
      (C := h) (f := fun u => g (u + x) - g x) (fun u hu => by
        rw [Set.uIoc_of_le (by linarith : -h ≤ h)] at hu
        rw [Real.norm_eq_abs]
        have hlip := lipschitzWith_one_abs_sub_le hg (u + x) x
        rw [add_sub_cancel_right] at hlip
        exact le_trans hlip (abs_le.mpr ⟨hu.1.le, hu.2⟩))
    rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < h - -h)] at hnorm
    exact hnorm
  calc (2 * h)⁻¹ * |∫ u in (-h)..h, (g (u + x) - g x)|
      ≤ (2 * h)⁻¹ * (h * (h - -h)) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (by linarith))
    _ = h := by
        have h2h : 2 * h ≠ 0 := by linarith
        have hsub : h - -h = 2 * h := by ring
        rw [hsub]; field_simp [h2h]

private lemma hasDerivAt_boxAvg {h : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (boxAvg h g) ((2 * h)⁻¹ * (g (x + h) - g (x - h))) x := by
  have hrew : boxAvg h g = fun y =>
      (2 * h)⁻¹ * ((∫ t in (0 : ℝ)..(y + h), g t) - (∫ t in (0 : ℝ)..(y - h), g t)) := by
    funext y
    unfold boxAvg
    congr 1
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 (y - h)) (hg.intervalIntegrable (y - h) (y + h)) |>.symm]
    ring
  rw [hrew]
  have hd_r : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..(y + h), g t) (g (x + h)) x := by
    have hftc := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (x + h))
      (hg.stronglyMeasurableAtFilter volume (nhds (x + h))) hg.continuousAt
    have hcomp := hftc.comp x ((hasDerivAt_id x).add_const h)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  have hd_l : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..(y - h), g t) (g (x - h)) x := by
    have hftc := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (x - h))
      (hg.stronglyMeasurableAtFilter volume (nhds (x - h))) hg.continuousAt
    have hcomp := hftc.comp x ((hasDerivAt_id x).sub_const h)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  exact (hd_r.sub hd_l).const_mul (2 * h)⁻¹

private lemma iteratedDeriv_comp_add_const_aux (f : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => f (x + a)) = fun x => iteratedDeriv n f (x + a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact deriv_comp_add_const (iteratedDeriv n f) a x

private lemma iteratedDeriv_comp_sub_const_aux (f : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => f (x - a)) = fun x => iteratedDeriv n f (x - a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact deriv_comp_sub_const (iteratedDeriv n f) a x

private lemma boxAvg_contDiff_and_iteratedDeriv {h : ℝ} {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (n : ℕ) g) :
    ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (boxAvg h g) ∧
    ∀ k ≤ n, ∀ x : ℝ,
      iteratedDeriv (k + 1) (boxAvg h g) x =
        (2 * h)⁻¹ * (iteratedDeriv k g (x + h) - iteratedDeriv k g (x - h)) := by
  have hderiv : deriv (boxAvg h g) = fun x => (2 * h)⁻¹ * (g (x + h) - g (x - h)) :=
    funext fun x => (hasDerivAt_boxAvg hg.continuous x).deriv
  have hd_cd : ContDiff ℝ (n : ℕ) (deriv (boxAvg h g)) := by
    rw [hderiv]
    exact contDiff_const.mul
      ((hg.comp (contDiff_id.add contDiff_const)).sub (hg.comp (contDiff_id.sub contDiff_const)))
  have hcd_succ : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (boxAvg h g) := by
    have hdeg : ((n + 1 : ℕ) : WithTop ℕ∞) = ((n : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
    rw [hdeg, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_boxAvg hg.continuous x).differentiableAt, ?_, hd_cd⟩
    intro htop
    simp at htop
  refine ⟨hcd_succ, fun k hk x => ?_⟩
  rw [iteratedDeriv_succ', hderiv]
  have hmul : ∀ m : ℕ, iteratedDeriv m (fun y : ℝ => (2 * h)⁻¹ * (g (y + h) - g (y - h))) =
      fun y => (2 * h)⁻¹ * iteratedDeriv m (fun y => g (y + h) - g (y - h)) y := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      funext y
      rw [iteratedDeriv_succ, iteratedDeriv_succ, ih, deriv_const_mul_field]
  rw [hmul k]
  dsimp only
  congr 1
  have hsub : ∀ m ≤ n,
      iteratedDeriv m (fun y : ℝ => g (y + h) - g (y - h)) =
        fun y => iteratedDeriv m g (y + h) - iteratedDeriv m g (y - h) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      funext y
      rw [iteratedDeriv_succ, iteratedDeriv_succ, ih (Nat.le_of_succ_le hm)]
      have h1 : DifferentiableAt ℝ (fun z => iteratedDeriv m g (z + h)) y :=
        ((contDiff_nat_iff_iteratedDeriv.mp hg).2 m (by omega) (y + h)).comp y
          (differentiableAt_id.add (differentiableAt_const h))
      have h2 : DifferentiableAt ℝ (fun z => iteratedDeriv m g (z - h)) y :=
        ((contDiff_nat_iff_iteratedDeriv.mp hg).2 m (by omega) (y - h)).comp y
          (differentiableAt_id.sub (differentiableAt_const h))
      have hsub_d : deriv (fun z => iteratedDeriv m g (z + h) - iteratedDeriv m g (z - h)) y =
          deriv (fun z => iteratedDeriv m g (z + h)) y - deriv (fun z => iteratedDeriv m g (z - h)) y :=
        deriv_sub h1 h2
      rw [hsub_d, deriv_comp_add_const, deriv_comp_sub_const]
  exact congrFun (hsub k hk) x

/-- Iterated moving average `(boxAvg h)^[N] f` of a `1`-Lipschitz function `f` is `C^N`,
`1`-Lipschitz, `N * h`-close to `f`, and has `|iteratedDeriv j| ≤ (h^(j-1))⁻¹` for `1 ≤ j ≤ N`. -/
private lemma boxAvg_iter_props (N : ℕ) {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    let fN := (boxAvg h)^[N] f
    LipschitzWith 1 fN ∧
    ContDiff ℝ (N : ℕ) fN ∧
    (∀ x : ℝ, |fN x - f x| ≤ (N : ℝ) * h) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x : ℝ, |iteratedDeriv j fN x| ≤ (h ^ (j - 1))⁻¹) := by
  induction N with
  | zero =>
    refine ⟨hf, contDiff_zero.mpr hf.continuous, fun x => by simp, fun j hj1 hj0 => by omega⟩
  | succ N ih =>
    rcases ih with ⟨hlipN, hcdN, happroxN, hderivN⟩
    have hstep : (boxAvg h)^[N + 1] f = boxAvg h ((boxAvg h)^[N] f) := Function.iterate_succ_apply' _ _ _
    dsimp only
    rw [hstep]
    have hcd_next := boxAvg_contDiff_and_iteratedDeriv (h := h) hcdN
    refine ⟨boxAvg_lipschitz hh hlipN, hcd_next.1, fun x => ?_, fun j hj1 hjle x => ?_⟩
    · have h1 := boxAvg_approx_le hh hlipN x
      have h2 := happroxN x
      have htri := abs_add_le (boxAvg h ((boxAvg h)^[N] f) x - (boxAvg h)^[N] f x)
        ((boxAvg h)^[N] f x - f x)
      rw [sub_add_sub_cancel] at htri
      push_cast; linarith
    · cases j with
      | zero => omega
      | succ k =>
        rw [hcd_next.2 k (by omega) x]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [iteratedDeriv_zero, Nat.sub_self, pow_zero, inv_one]
          rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
          have hlip := lipschitzWith_one_abs_sub_le hlipN (x + h) (x - h)
          have hdiff : |(x + h) - (x - h)| = 2 * h := by
            rw [show (x + h) - (x - h) = 2 * h by ring, abs_of_pos (by linarith)]
          rw [hdiff] at hlip
          have h2h : 2 * h ≠ 0 := by linarith
          calc (2 * h)⁻¹ * |(boxAvg h)^[N] f (x + h) - (boxAvg h)^[N] f (x - h)|
              ≤ (2 * h)⁻¹ * (2 * h) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (by linarith))
            _ = 1 := inv_mul_cancel₀ h2h
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hkN : k ≤ N := by omega
          have h1 := hderivN k hk1 hkN (x + h)
          have h2 := hderivN k hk1 hkN (x - h)
          rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
          have htri := abs_sub (iteratedDeriv k ((boxAvg h)^[N] f) (x + h))
            (iteratedDeriv k ((boxAvg h)^[N] f) (x - h))
          have hpow : (2 * h)⁻¹ * ((h ^ (k - 1))⁻¹ + (h ^ (k - 1))⁻¹) = (h ^ k)⁻¹ := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_rhs => rw [hk_eq, pow_succ]
            have hh0 : h ≠ 0 := hh.ne'
            have hp0 : h ^ (k - 1) ≠ 0 := pow_ne_zero _ hh0
            field_simp [hh0, hp0]; ring
          calc (2 * h)⁻¹ * |iteratedDeriv k ((boxAvg h)^[N] f) (x + h) -
                iteratedDeriv k ((boxAvg h)^[N] f) (x - h)|
              ≤ (2 * h)⁻¹ * ((h ^ (k - 1))⁻¹ + (h ^ (k - 1))⁻¹) :=
                mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith))
            _ = (h ^ k)⁻¹ := hpow

end BoxAverageSmoothing

/-! ## Part 1C: Repeated Rolle's Theorem and Lagrange--Newton Interpolation Bound -/

section LagrangeNewtonInterpolation

/-- Repeated Rolle's theorem: a `C^r` function vanishing at `r + 1` strictly increasing nodes
has a zero of its `r`-th derivative inside `[t 0, t (Fin.last r)]`. -/
private lemma exists_iteratedDeriv_eq_zero_of_roots (r : ℕ) :
    ∀ (t : Fin (r + 1) → ℝ) (g : ℝ → ℝ),
      StrictMono t →
      ContDiff ℝ (r : ℕ) g →
      (∀ i : Fin (r + 1), g (t i) = 0) →
      ∃ ξ ∈ Set.Icc (t 0) (t (Fin.last r)), iteratedDeriv r g ξ = 0 := by
  induction r with
  | zero =>
    intro t g _ _ hzero
    exact ⟨t 0, ⟨le_rfl, le_rfl⟩, by simpa using hzero 0⟩
  | succ r ih =>
    intro t g ht hcd hzero
    have hg_cont : Continuous g := hcd.continuous
    have hex_mid : ∀ i : Fin (r + 1),
        ∃ c ∈ Set.Ioo (t i.castSucc) (t i.succ), deriv g c = 0 := fun i =>
      exists_deriv_eq_zero (ht (Fin.castSucc_lt_succ (i := i))) hg_cont.continuousOn
        (by rw [hzero i.castSucc, hzero i.succ])
    let s : Fin (r + 1) → ℝ := fun i => Classical.choose (hex_mid i)
    have hs_mem : ∀ i : Fin (r + 1), s i ∈ Set.Ioo (t i.castSucc) (t i.succ) :=
      fun i => (Classical.choose_spec (hex_mid i)).1
    have hs_zero : ∀ i : Fin (r + 1), deriv g (s i) = 0 :=
      fun i => (Classical.choose_spec (hex_mid i)).2
    have hs_mono : StrictMono s := by
      intro i j hij
      have h1 : s i < t i.succ := (hs_mem i).2
      have h2 : t i.succ ≤ t j.castSucc := ht.monotone (by
        change i.1 + 1 ≤ j.1; exact hij)
      have h3 : t j.castSucc < s j := (hs_mem j).1
      linarith
    have hd_cd : ContDiff ℝ (r : ℕ) (deriv g) := by
      have hdeg : ((r + 1 : ℕ) : WithTop ℕ∞) = ((r : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
      rw [hdeg, contDiff_succ_iff_deriv] at hcd
      exact hcd.2.2
    rcases ih s (deriv g) hs_mono hd_cd hs_zero with ⟨ξ, hξ_mem, hξ_zero⟩
    refine ⟨ξ, ⟨?_, ?_⟩, ?_⟩
    · have h0 : t 0 < s 0 := (hs_mem 0).1
      linarith [hξ_mem.1]
    · have hl : s (Fin.last r) < t (Fin.last (r + 1)) := (hs_mem (Fin.last r)).2
      linarith [hξ_mem.2]
    · rwa [iteratedDeriv_succ']

private lemma polynomial_contDiff_eval (P : Polynomial ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => P.eval y) := by
  have heq : (fun y : ℝ => P.eval y) = fun y => ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * y ^ k :=
    funext fun y => Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree) y
  rw [heq]
  exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)

private lemma iteratedDeriv_polynomial_eval_eq_leading (r : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ r) (x : ℝ) :
    iteratedDeriv r (fun y : ℝ => P.eval y) x = (Nat.factorial r : ℝ) * P.coeff r := by
  induction r generalizing P with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)]
    simp
  | succ r ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun y : ℝ => P.eval y) = fun y => (Polynomial.derivative P).eval y :=
      funext fun y => (Polynomial.hasDerivAt P y).deriv
    rw [hderiv]
    have hdeg' : (Polynomial.derivative P).natDegree ≤ r := by
      have := Polynomial.natDegree_derivative_le P
      omega
    rw [ih (Polynomial.derivative P) hdeg', Polynomial.coeff_derivative, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

/-- Bound on the degree-`r` leading coefficient of the Lagrange interpolating polynomial of `F`
at `r + 1` strictly increasing nodes `t : Fin (r + 1) → ℝ`. -/
private lemma lagrange_coeff_le_of_deriv_bound (r : ℕ) (t : Fin (r + 1) → ℝ) (ht : StrictMono t)
    (F : ℝ → ℝ) (hF : ContDiff ℝ (r : ℕ) F) {M : ℝ} (hM : ∀ x : ℝ, |iteratedDeriv r F x| ≤ M) :
    let P := Lagrange.interpolate Finset.univ t (F ∘ t)
    |P.coeff r| ≤ M / (Nat.factorial r : ℝ) := by
  intro P
  have hdeg : P.natDegree ≤ r := by
    have hlt := Lagrange.degree_interpolate_lt (F ∘ t) (s := Finset.univ) (v := t)
      (fun a _ b _ hab => ht.injective hab)
    have hcard : (Finset.univ : Finset (Fin (r + 1))).card = r + 1 := Fintype.card_fin (r + 1)
    rw [hcard] at hlt
    by_cases hP0 : P = 0
    · simp [hP0]
    · have := Polynomial.degree_eq_natDegree hP0
      rw [this] at hlt
      exact_mod_cast Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hP_cd : ContDiff ℝ (r : ℕ) (fun y : ℝ => P.eval y) :=
    (polynomial_contDiff_eval P).of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_cd : ContDiff ℝ (r : ℕ) (fun y : ℝ => F y - P.eval y) := hF.sub hP_cd
  have hg_zero : ∀ i : Fin (r + 1), F (t i) - P.eval (t i) = 0 := fun i => by
    have hev := Lagrange.eval_interpolate_at_node (F ∘ t)
      (fun a _ b _ hab => ht.injective hab) (Finset.mem_univ i)
    change F (t i) - (Lagrange.interpolate Finset.univ t (F ∘ t)).eval (t i) = 0
    rw [hev, Function.comp_apply, sub_self]
  rcases exists_iteratedDeriv_eq_zero_of_roots r t (fun y => F y - P.eval y) ht hg_cd hg_zero with
    ⟨ξ, _, hξ⟩
  have hsub_iter : ∀ n ≤ r, iteratedDeriv n (fun y : ℝ => F y - P.eval y) ξ =
      iteratedDeriv n F ξ - iteratedDeriv n (fun y : ℝ => P.eval y) ξ := by
    intro n
    have hfun : ∀ m ≤ r, iteratedDeriv m (fun y : ℝ => F y - P.eval y) =
        fun y => iteratedDeriv m F y - iteratedDeriv m (fun y : ℝ => P.eval y) y := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        funext y
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, ihm (Nat.le_of_succ_le hm)]
        have h1 : DifferentiableAt ℝ (iteratedDeriv m F) y :=
          (contDiff_nat_iff_iteratedDeriv.mp hF).2 m (by omega) y
        have h2 : DifferentiableAt ℝ (iteratedDeriv m (fun z : ℝ => P.eval z)) y :=
          (contDiff_nat_iff_iteratedDeriv.mp hP_cd).2 m (by omega) y
        exact deriv_sub h1 h2
    intro hn; exact congrFun (hfun n hn) ξ
  rw [hsub_iter r le_rfl, iteratedDeriv_polynomial_eval_eq_leading r P hdeg ξ] at hξ
  have hfact_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by positivity
  have hval : P.coeff r = iteratedDeriv r F ξ / (Nat.factorial r : ℝ) := by
    field_simp [hfact_pos.ne']
    linarith
  rw [hval, abs_div, abs_of_pos hfact_pos]
  exact div_le_div_of_nonneg_right (hM ξ) hfact_pos.le

/-- Sum of absolute monomial coefficients of `∏_{i ∈ s} (X - C (t i))` is at most
`∏_{i ∈ s} (1 + |t i|)`. -/
private lemma prod_X_sub_C_coeff_abs_sum_le {ι : Type*} (s : Finset ι) (t : ι → ℝ) :
    let Q : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (t i))
    ∀ N : ℕ, s.card ≤ N →
      (∑ k ∈ Finset.range (N + 1), |Q.coeff k|) ≤ ∏ i ∈ s, (1 + |t i|) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Q N _
    have hQ : Q = 1 := Finset.prod_empty
    rw [hQ, Finset.prod_empty]
    have hsum : ∑ k ∈ Finset.range (N + 1), |(1 : Polynomial ℝ).coeff k| = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_one, hk]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    rw [hsum]
  | insert a s ha ih =>
    intro Q N hN
    let Q' : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (t i))
    have hQ : Q = (Polynomial.X - Polynomial.C (t a)) * Q' := Finset.prod_insert ha
    have hdegQ' : Q'.natDegree ≤ s.card := by
      have h1 := Polynomial.natDegree_prod_le s (fun i => Polynomial.X - Polynomial.C (t i))
      refine le_trans h1 ?_
      calc ∑ i ∈ s, (Polynomial.X - Polynomial.C (t i)).natDegree
          ≤ ∑ _i ∈ s, (1 : ℕ) := Finset.sum_le_sum (f := fun i => (Polynomial.X - Polynomial.C (t i)).natDegree)
            fun i _ => by simp
        _ = s.card := by simp
    have hQ'_zero : ∀ k, N ≤ k → Q'.coeff k = 0 := fun k hk => by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Finset.card_insert_of_notMem ha] at hN
      omega
    have hcoeff : ∀ k : ℕ, |Q.coeff k| ≤
        (if k = 0 then 0 else |Q'.coeff (k - 1)|) + |t a| * |Q'.coeff k| := by
      intro k
      rw [hQ, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero =>
        simp [abs_mul]
      | succ k =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Polynomial.coeff_X_mul]
        calc |Q'.coeff k - t a * Q'.coeff (k + 1)|
            ≤ |Q'.coeff k| + |t a * Q'.coeff (k + 1)| := abs_sub _ _
          _ = |Q'.coeff k| + |t a| * |Q'.coeff (k + 1)| := by rw [abs_mul]
    have hsum_le : (∑ k ∈ Finset.range (N + 1), |Q.coeff k|) ≤
        (∑ k ∈ Finset.range (N + 1), if k = 0 then 0 else |Q'.coeff (k - 1)|) +
        |t a| * ∑ k ∈ Finset.range (N + 1), |Q'.coeff k| := by
      calc ∑ k ∈ Finset.range (N + 1), |Q.coeff k|
          ≤ ∑ k ∈ Finset.range (N + 1), ((if k = 0 then 0 else |Q'.coeff (k - 1)|) + |t a| * |Q'.coeff k|) :=
            Finset.sum_le_sum fun k _ => hcoeff k
        _ = (∑ k ∈ Finset.range (N + 1), if k = 0 then 0 else |Q'.coeff (k - 1)|) +
            ∑ k ∈ Finset.range (N + 1), |t a| * |Q'.coeff k| := Finset.sum_add_distrib
        _ = _ := by rw [Finset.mul_sum]
    have hshift : (∑ k ∈ Finset.range (N + 1), if k = 0 then 0 else |Q'.coeff (k - 1)|) ≤
        ∑ k ∈ Finset.range (N + 1), |Q'.coeff k| := by
      rw [Finset.sum_range_succ']
      simp only [ite_true, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ]
      linarith [abs_nonneg (Q'.coeff N)]
    have hcard_le : s.card ≤ N := by
      rw [Finset.card_insert_of_notMem ha] at hN; omega
    have hih := ih N hcard_le
    rw [Finset.prod_insert ha]
    calc ∑ k ∈ Finset.range (N + 1), |Q.coeff k|
        ≤ (1 + |t a|) * ∑ k ∈ Finset.range (N + 1), |Q'.coeff k| := by linarith
      _ ≤ (1 + |t a|) * ∏ i ∈ s, (1 + |t i|) :=
          mul_le_mul_of_nonneg_left hih (by positivity)

/-- Newton-basis moment discrepancy bound: if `μ, ν` are probability measures supported on
`{t 0, ..., t (d-1)} ⊆ [-B, B]` (`1 ≤ d`, `StrictMono t`) whose moments `1 ≤ k ≤ d - 1` differ
by at most `η`, and `F` is `C^{d-1}` with `|F^{(j)}| ≤ M j` (`1 ≤ j ≤ d - 1`), then
`|∫ F dμ - ∫ F dν| ≤ η * ∑_{j=1}^{d-1} (M j / j!) * (1 + B)^j`. -/
private lemma integral_diff_le_of_newton_interp {d : ℕ} (hd : 1 ≤ d)
    (t : Fin d → ℝ) (ht : StrictMono t) {B : ℝ} (hB : 0 ≤ B) (htB : ∀ i, |t i| ≤ B)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ((d - 1 : ℕ) : WithTop ℕ∞) F)
    (M : ℕ → ℝ) (hM_nn : ∀ j, 0 ≤ M j)
    (hM : ∀ j, 1 ≤ j → j ≤ d - 1 → ∀ x : ℝ, |iteratedDeriv j F x| ≤ M j)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (Set.range t)ᶜ = 0) (hν_supp : ν (Set.range t)ᶜ = 0)
    {η : ℝ} (hη : 0 ≤ η)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → |∫ x, x ^ k ∂μ - ∫ x, x ^ k ∂ν| ≤ η) :
    |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤
      η * ∑ j ∈ Finset.Icc 1 (d - 1), (M j / (Nat.factorial j : ℝ)) * (1 + B) ^ j := by
  -- Define prefix nodes t_j : Fin (j + 1) → ℝ and Lagrange interpolants P_j
  let tPref : ∀ (j : ℕ), j < d → (Fin (j + 1) → ℝ) := fun j hj i => t ⟨i.1, by omega⟩
  have htPref_mono : ∀ j (hj : j < d), StrictMono (tPref j hj) := fun j hj a b hab =>
    ht (by change a.1 < b.1; exact hab)
  let P : ∀ (j : ℕ), j < d → Polynomial ℝ := fun j hj =>
    Lagrange.interpolate Finset.univ (tPref j hj) (F ∘ tPref j hj)
  have hP_eval : ∀ j (hj : j < d) (i : Fin (j + 1)), (P j hj).eval (t ⟨i.1, by omega⟩) = F (t ⟨i.1, by omega⟩) :=
    fun j hj i => by
      simpa only [Function.comp_apply, tPref] using
        Lagrange.eval_interpolate_at_node (F ∘ tPref j hj)
          (fun a _ b _ hab => (htPref_mono j hj).injective hab) (Finset.mem_univ i)
  have hP_deg : ∀ j (hj : j < d), (P j hj).natDegree ≤ j := fun j hj => by
    have hlt := Lagrange.degree_interpolate_lt (F ∘ tPref j hj) (s := Finset.univ) (v := tPref j hj)
      (fun a _ b _ hab => (htPref_mono j hj).injective hab)
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    by_cases h0 : P j hj = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hlt
      exact_mod_cast Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  -- Step 1: Newton difference identity P_{j+1} - P_j = C ((P_{j+1}).coeff (j+1)) * ∏_{i : Fin (j+1)} (X - C (t i))
  have hNewton_step : ∀ j (hj : j + 1 < d),
      P (j + 1) hj - P j (by omega) =
        Polynomial.C ((P (j + 1) hj).coeff (j + 1)) *
          ∏ i : Fin (j + 1), (Polynomial.X - Polynomial.C (t ⟨i.1, by omega⟩)) := by
    intro j hj
    let Q := ∏ i : Fin (j + 1), (Polynomial.X - Polynomial.C (t ⟨i.1, by omega⟩))
    let c := (P (j + 1) hj).coeff (j + 1)
    let R : Polynomial ℝ := P (j + 1) hj - P j (by omega) - Polynomial.C c * Q
    have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    have hQ_deg : Q.natDegree = j + 1 := by
      have h1 := Polynomial.natDegree_prod_of_monic (Finset.univ : Finset (Fin (j + 1)))
        (fun i => Polynomial.X - Polynomial.C (t ⟨i.1, by omega⟩))
        (fun i _ => Polynomial.monic_X_sub_C _)
      dsimp only [Q]
      rw [h1]
      simp
    have hQ_coeff : Q.coeff (j + 1) = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
    have hR_deg : R.natDegree < j + 1 ∨ R = 0 := by
      by_cases hR0 : R = 0
      · exact Or.inr hR0
      · left
        have hle : R.natDegree ≤ j + 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · exact le_trans (Polynomial.natDegree_sub_le _ _)
              (max_le (hP_deg (j + 1) hj) (le_trans (hP_deg j (by omega)) (Nat.le_succ j)))
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hQ_deg.le
        have htop : R.coeff (j + 1) = 0 := by
          dsimp only [R]
          rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hQ_coeff, mul_one]
          have h0 : (P j (by omega)).coeff (j + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hP_deg j (by omega)))
          rw [h0]; ring
        refine lt_of_le_of_ne hle fun heq => ?_
        have hlc : R.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq]; exact htop
        exact hR0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
    have hR_roots : ∀ i : Fin (j + 1), R.eval (t ⟨i.1, by omega⟩) = 0 := by
      intro i
      dsimp only [R]
      rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 := hP_eval (j + 1) hj ⟨i.1, by omega⟩
      have h2 := hP_eval j (by omega) i
      have hQ0 : Q.eval (t ⟨i.1, by omega⟩) = 0 := by
        dsimp only [Q]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [h1, h2, hQ0]; ring
    have hR_zero : R = 0 := by
      rcases hR_deg with hlt | h0
      · by_contra hne
        let roots_s : Finset ℝ := Finset.image (tPref j (by omega)) Finset.univ
        have hcard : roots_s.card = j + 1 := by
          rw [Finset.card_image_of_injective _ (htPref_mono j (by omega)).injective, Finset.card_univ, Fintype.card_fin]
        have hsub : roots_s.val ⊆ R.roots := by
          intro x hx
          have hx' : x ∈ roots_s := hx
          rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
          exact (Polynomial.mem_roots hne).mpr (hR_roots i)
        have hle_roots : roots_s.card ≤ R.roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset roots_s.nodup).mpr hsub)
        have := le_trans hle_roots (Polynomial.card_roots' R)
        omega
      · exact h0
    exact sub_eq_zero.mp hR_zero
  -- Step 2: Telescoping integral difference for P_{d-1}
  have hP_int_diff : ∀ (n : ℕ) (hn : n < d),
      |∫ x, (P n hn).eval x ∂μ - ∫ x, (P n hn).eval x ∂ν| ≤
        η * ∑ j ∈ Finset.Icc 1 n, (M j / (Nat.factorial j : ℝ)) * (1 + B) ^ j := by
    intro n
    induction n with
    | zero =>
      intro h0
      have hconst : P 0 h0 = Polynomial.C ((P 0 h0).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hP_deg 0 h0))
      rw [hconst]
      simp [integral_const, Measure.real, measure_univ]
    | succ n ih =>
      intro hn
      have hstep := hNewton_step n hn
      have hdecomp : P (n + 1) hn = P n (by omega) +
          Polynomial.C ((P (n + 1) hn).coeff (n + 1)) *
            ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (t ⟨i.1, by omega⟩)) := by
        calc P (n + 1) hn = P n (by omega) + (P (n + 1) hn - P n (by omega)) := (add_sub_cancel _ _).symm
          _ = P n (by omega) + Polynomial.C ((P (n + 1) hn).coeff (n + 1)) *
                ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (t ⟨i.1, by omega⟩)) := by rw [hstep]
      let Q := ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (t ⟨i.1, by omega⟩))
      let c := (P (n + 1) hn).coeff (n + 1)
      have hμ_id : Integrable (fun x : ℝ => x) μ := by
        refine integrable_id_of_Icc_support (a := -B) (b := B) (by linarith) ?_
        refine measure_mono_null (fun x hx => ?_) hμ_supp
        rintro ⟨i, rfl⟩; exact hx (abs_le.mp (htB i))
      have hν_id : Integrable (fun x : ℝ => x) ν := by
        refine integrable_id_of_Icc_support (a := -B) (b := B) (by linarith) ?_
        refine measure_mono_null (fun x hx => ?_) hν_supp
        rintro ⟨i, rfl⟩; exact hx (abs_le.mp (htB i))
      have hint_poly : ∀ (A : Polynomial ℝ) (ρ : Measure ℝ), [IsProbabilityMeasure ρ] →
          ρ (Set.range t)ᶜ = 0 → Integrable (fun x : ℝ => A.eval x) ρ := by
        intro A ρ _ hsupp
        rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-B) B) A.continuous.continuousOn with ⟨MA, hMA⟩
        refine (integrable_const MA).mono' A.continuous.aestronglyMeasurable ?_
        have hae : ∀ᵐ x ∂ρ, x ∈ Set.range t := by rw [ae_iff]; convert hsupp using 1
        filter_upwards [hae] with x hx
        rcases hx with ⟨i, rfl⟩
        exact hMA (t i) (abs_le.mp (htB i))
      have heval_add : (∫ x, (P (n + 1) hn).eval x ∂μ) - (∫ x, (P (n + 1) hn).eval x ∂ν) =
          ((∫ x, (P n (by omega)).eval x ∂μ) - (∫ x, (P n (by omega)).eval x ∂ν)) +
          c * ((∫ x, Q.eval x ∂μ) - (∫ x, Q.eval x ∂ν)) := by
        rw [hdecomp]
        have h1 : (fun x : ℝ => (P n (by omega) + Polynomial.C c * Q).eval x) =
            fun x => (P n (by omega)).eval x + c * Q.eval x := by
          funext x; simp
        rw [h1, integral_add (hint_poly _ μ hμ_supp) ((hint_poly _ μ hμ_supp).const_mul c),
          integral_add (hint_poly _ ν hν_supp) ((hint_poly _ ν hν_supp).const_mul c),
          integral_const_mul, integral_const_mul]
        ring
      -- Bound |∫ Q dμ - ∫ Q dν| ≤ η * (1 + B)^(n+1)
      have hQ_deg : Q.natDegree ≤ n + 1 := by
        have h1 := Polynomial.natDegree_prod_le (Finset.univ : Finset (Fin (n + 1)))
          (fun i => Polynomial.X - Polynomial.C (t ⟨i.1, by omega⟩))
        exact le_trans h1 (by simp)
      have hQ_int : |∫ x, Q.eval x ∂μ - ∫ x, Q.eval x ∂ν| ≤ η * (1 + B) ^ (n + 1) := by
        have hQ_sum : ∀ x : ℝ, Q.eval x = ∑ k ∈ Finset.range (n + 2), Q.coeff k * x ^ k := fun x =>
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg) x
        have hpow_int : ∀ (k : ℕ) (ρ : Measure ℝ), [IsProbabilityMeasure ρ] →
            ρ (Set.range t)ᶜ = 0 → Integrable (fun x : ℝ => Q.coeff k * x ^ k) ρ := fun k ρ _ hsupp => by
          have := hint_poly (Polynomial.C (Q.coeff k) * Polynomial.X ^ k) ρ hsupp
          simpa using this
        have hdiff_Q : (∫ x, Q.eval x ∂μ) - (∫ x, Q.eval x ∂ν) =
            ∑ k ∈ Finset.range (n + 2), Q.coeff k * ((∫ x, x ^ k ∂μ) - (∫ x, x ^ k ∂ν)) := by
          simp_rw [hQ_sum]
          rw [integral_finsetSum _ (fun k _ => hpow_int k μ hμ_supp),
            integral_finsetSum _ (fun k _ => hpow_int k ν hν_supp), ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_const_mul, integral_const_mul, ← mul_sub]
        rw [hdiff_Q]
        have hcoeff_bd := prod_X_sub_C_coeff_abs_sum_le (Finset.univ : Finset (Fin (n + 1)))
          (fun i => t ⟨i.1, by omega⟩) (n + 1) (by simp)
        have hprod_B : (∏ i : Fin (n + 1), (1 + |t ⟨i.1, by omega⟩|)) ≤ (1 + B) ^ (n + 1) := by
          calc ∏ i : Fin (n + 1), (1 + |t ⟨i.1, by omega⟩|)
              ≤ ∏ _i : Fin (n + 1), (1 + B) := by
                have hind : ∀ s : Finset (Fin (n + 1)),
                    (∏ i ∈ s, (1 + |t ⟨i.1, by omega⟩|)) ≤ (1 + B) ^ s.card := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => simp
                  | insert a s ha ihs =>
                    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm ((1 + B) ^ s.card)]
                    exact mul_le_mul (by linarith [htB ⟨a.1, by omega⟩]) ihs
                      (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
                simpa using hind Finset.univ
            _ = (1 + B) ^ (n + 1) := by simp
        calc |∑ k ∈ Finset.range (n + 2), Q.coeff k * ((∫ x, x ^ k ∂μ) - (∫ x, x ^ k ∂ν))|
            ≤ ∑ k ∈ Finset.range (n + 2), |Q.coeff k * ((∫ x, x ^ k ∂μ) - (∫ x, x ^ k ∂ν))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (n + 2), |Q.coeff k| * η := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              by_cases hk0 : k = 0
              · subst hk0; simp [integral_const, Measure.real, measure_univ, hη]
              · exact hmom k (Nat.one_le_iff_ne_zero.mpr hk0) (by have := Finset.mem_range.mp hk; omega)
          _ = (∑ k ∈ Finset.range (n + 2), |Q.coeff k|) * η := (Finset.sum_mul _ _ _).symm
          _ ≤ (1 + B) ^ (n + 1) * η := mul_le_mul_of_nonneg_right (le_trans hcoeff_bd hprod_B) hη
          _ = η * (1 + B) ^ (n + 1) := mul_comm _ _
      -- Bound |c| ≤ M (n+1) / (n+1)!
      have hc_bd : |c| ≤ M (n + 1) / (Nat.factorial (n + 1) : ℝ) :=
        lagrange_coeff_le_of_deriv_bound (n + 1) (tPref (n + 1) hn) (htPref_mono (n + 1) hn) F
          (hF.of_le (by exact_mod_cast (by omega : n + 1 ≤ d - 1)))
          (hM (n + 1) (Nat.succ_pos n) (by omega))
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [heval_add, hIcc, Finset.sum_insert hnotmem, mul_add]
      have htri := abs_add_le
        ((∫ x, (P n (by omega)).eval x ∂μ) - (∫ x, (P n (by omega)).eval x ∂ν))
        (c * ((∫ x, Q.eval x ∂μ) - (∫ x, Q.eval x ∂ν)))
      have hterm : |c * ((∫ x, Q.eval x ∂μ) - (∫ x, Q.eval x ∂ν))| ≤
          η * ((M (n + 1) / (Nat.factorial (n + 1) : ℝ)) * (1 + B) ^ (n + 1)) := by
        rw [abs_mul]
        calc |c| * |∫ x, Q.eval x ∂μ - ∫ x, Q.eval x ∂ν|
            ≤ (M (n + 1) / (Nat.factorial (n + 1) : ℝ)) * (η * (1 + B) ^ (n + 1)) :=
              mul_le_mul hc_bd hQ_int (abs_nonneg _) (div_nonneg (hM_nn _) (by positivity))
          _ = η * ((M (n + 1) / (Nat.factorial (n + 1) : ℝ)) * (1 + B) ^ (n + 1)) := by ring
      have hih := ih (by omega)
      linarith
  -- Step 3: P_{d-1} agrees with F a.e. under both μ and ν
  have hP_eq_F : ∀ (ρ : Measure ℝ), [IsProbabilityMeasure ρ] → ρ (Set.range t)ᶜ = 0 →
      (∫ x, F x ∂ρ) = ∫ x, (P (d - 1) (by omega)).eval x ∂ρ := by
    intro ρ _ hsupp
    refine integral_congr_ae ?_
    have hae : ∀ᵐ x ∂ρ, x ∈ Set.range t := by rw [ae_iff]; convert hsupp using 1
    filter_upwards [hae] with x hx
    rcases hx with ⟨i, rfl⟩
    exact (hP_eval (d - 1) (by omega) ⟨i.1, by omega⟩).symm
  rw [hP_eq_F μ hμ_supp, hP_eq_F ν hν_supp]
  exact hP_int_diff (d - 1) (by omega)

end LagrangeNewtonInterpolation

/-! ## Part 1D: Global `W₁` Moment-Stability Inequality for Merging Atomic Measures -/

section WassersteinMomentStability

/-- Pure probability version: if `μ, ν` are probability measures supported on a common finite
set `S ⊆ [lamMin, lamMax]` with `S.card ≤ 2 * K` (`1 ≤ K`) and moments `1 ≤ k ≤ 2 * K - 1`
agreeing within `η ≥ 0`, then `W₁(μ, ν) ≤ C * min 1 (η^(1/(2K-1)))`. -/
private lemma wasserstein1_prob_le_of_moment_diff
    (K : ℕ) (hK : 1 ≤ K) (lamMin lamMax : ℝ) (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (S : Finset ℝ),
        S.card ≤ 2 * K →
        (∀ x ∈ S, x ∈ Set.Icc lamMin lamMax) →
        μ (S : Set ℝ)ᶜ = 0 →
        ν (S : Set ℝ)ᶜ = 0 →
        ∀ η : ℝ, 0 ≤ η →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * K - 1 → |∫ x, x ^ k ∂μ - ∫ x, x ^ k ∂ν| ≤ η) →
        wasserstein1 μ ν ≤ C * min 1 (η ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))) := by
  have hlamMax : 0 < lamMax := lt_trans hlamMin hlam
  let C_poly : ℝ := ∑ j ∈ Finset.Icc 1 (2 * K - 1), (1 + lamMax) ^ j / (Nat.factorial j : ℝ)
  let C : ℝ := max (2 * (lamMax - lamMin)) (2 * ((2 * K - 1 : ℕ) : ℝ) + C_poly) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max (2 * (lamMax - lamMin)) (2 * ((2 * K - 1 : ℕ) : ℝ) + C_poly) :=
      le_trans (by linarith) (le_max_left _ _)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun μ ν _ _ S hScard hS_Icc hμS hνS η hη hmom => ?_⟩
  have hμ_Icc : μ (Set.Icc lamMin lamMax)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr fun x hx => hS_Icc x hx) hμS
  have hν_Icc : ν (Set.Icc lamMin lamMax)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr fun x hx => hS_Icc x hx) hνS
  have hμ_int := integrable_id_of_Icc_support hlam.le hμ_Icc
  have hν_int := integrable_id_of_Icc_support hlam.le hν_Icc
  -- If η ≥ 1, use diameter bound 2 * (lamMax - lamMin) ≤ C * 1
  by_cases hη1 : 1 ≤ η
  · have hexp_pos : (0 : ℝ) < (1 : ℝ) / (2 * (K : ℝ) - 1) := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hden : (0 : ℝ) < 2 * (K : ℝ) - 1 := by linarith
      positivity
    have hpow_ge : 1 ≤ η ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)) := Real.one_le_rpow hη1 hexp_pos.le
    rw [min_eq_left hpow_ge, mul_one]
    exact le_trans (wasserstein1_le_two_mul_diam hlam.le hμ_Icc hν_Icc)
      (by dsimp only [C]; linarith [le_max_left (2 * (lamMax - lamMin)) (2 * ((2 * K - 1 : ℕ) : ℝ) + C_poly)])
  · push Not at hη1
    -- S must be nonempty since μ is a probability measure supported on S
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp at hμS
    -- Enumerate S in strictly increasing order as t : Fin S.card → ℝ
    let d := S.card
    have hd1 : 1 ≤ d := Finset.card_pos.mpr hS_ne
    let e := S.orderIsoOfFin rfl
    let t : Fin d → ℝ := fun i => (e i : ℝ)
    have ht_mono : StrictMono t := fun a b hab => e.strictMono hab
    have ht_range : Set.range t = (S : Set ℝ) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, t]
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    have ht_B : ∀ i : Fin d, |t i| ≤ lamMax := fun i => by
      have hi := hS_Icc (t i) (e i).2
      rw [abs_of_pos (lt_of_lt_of_le hlamMin hi.1)]; exact hi.2
    -- For any 1-Lipschitz f and any h ∈ (0, 1], bound |∫ f dμ - ∫ f dν|
    have hbound_h : ∀ (f : ℝ → ℝ), LipschitzWith 1 f → ∀ h : ℝ, 0 < h → h ≤ 1 →
        |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤
          2 * ((2 * K - 1 : ℕ) : ℝ) * h + η * (h ^ (2 * K - 2))⁻¹ * C_poly := by
      intro f hf h hh hh1
      let F := (boxAvg h)^[2 * K - 1] f
      have hF_props := boxAvg_iter_props (2 * K - 1) hh hf
      have hF_lip : LipschitzWith 1 F := hF_props.1
      have hF_cd : ContDiff ℝ ((2 * K - 1 : ℕ) : WithTop ℕ∞) F := hF_props.2.1
      have hF_app : ∀ x, |F x - f x| ≤ ((2 * K - 1 : ℕ) : ℝ) * h := hF_props.2.2.1
      have hF_der : ∀ j, 1 ≤ j → j ≤ 2 * K - 1 → ∀ x, |iteratedDeriv j F x| ≤ (h ^ (j - 1))⁻¹ :=
        hF_props.2.2.2
      have hF_diff : |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ η * (h ^ (2 * K - 2))⁻¹ * C_poly := by
        have hnewton := integral_diff_le_of_newton_interp hd1 t ht_mono (by linarith) ht_B F
          (hF_cd.of_le (by exact_mod_cast (by dsimp only [d]; omega : d - 1 ≤ 2 * K - 1)))
          (fun j => (h ^ (j - 1))⁻¹) (fun j => by positivity)
          (fun j hj1 hjd x => hF_der j hj1 (by dsimp only [d] at hjd; omega) x)
          (by rwa [ht_range]) (by rwa [ht_range]) hη
          (fun k hk1 hkd => hmom k hk1 (by dsimp only [d] at hkd; omega))
        refine le_trans hnewton ?_
        have hsum_le : (∑ j ∈ Finset.Icc 1 (d - 1), ((h ^ (j - 1))⁻¹ / (Nat.factorial j : ℝ)) * (1 + lamMax) ^ j) ≤
            (h ^ (2 * K - 2))⁻¹ * C_poly := by
          dsimp only [C_poly]
          rw [Finset.mul_sum]
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (a := 1) (b₁ := d - 1) (b₂ := 2 * K - 1) (by omega))
            (fun j _ _ => by positivity)) ?_
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j - 1 ≤ 2 * K - 2 := by have := (Finset.mem_Icc.mp hj).2; omega
          have hpow_le : h ^ (2 * K - 2) ≤ h ^ (j - 1) := pow_le_pow_of_le_one hh.le hh1 hj_le
          have hinv_le : (h ^ (j - 1))⁻¹ ≤ (h ^ (2 * K - 2))⁻¹ := inv_anti₀ (pow_pos hh _) hpow_le
          calc ((h ^ (j - 1))⁻¹ / (Nat.factorial j : ℝ)) * (1 + lamMax) ^ j
              = (h ^ (j - 1))⁻¹ * ((1 + lamMax) ^ j / (Nat.factorial j : ℝ)) := by ring
            _ ≤ (h ^ (2 * K - 2))⁻¹ * ((1 + lamMax) ^ j / (Nat.factorial j : ℝ)) :=
                mul_le_mul_of_nonneg_right hinv_le (by positivity)
        calc η * ∑ j ∈ Finset.Icc 1 (d - 1), ((h ^ (j - 1))⁻¹ / (Nat.factorial j : ℝ)) * (1 + lamMax) ^ j
            ≤ η * ((h ^ (2 * K - 2))⁻¹ * C_poly) := mul_le_mul_of_nonneg_left hsum_le hη
          _ = η * (h ^ (2 * K - 2))⁻¹ * C_poly := by ring
      -- Triangle inequality with |F - f| ≤ (2K-1) * h
      have h1 : |∫ x, (f x - F x) ∂μ| ≤ ((2 * K - 1 : ℕ) : ℝ) * h := by
        calc |∫ x, (f x - F x) ∂μ| = ‖∫ x, (f x - F x) ∂μ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x, ‖f x - F x‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _x, ((2 * K - 1 : ℕ) : ℝ) * h ∂μ :=
              integral_mono ((lipschitzWith_one_integrable hf hμ_int).sub (lipschitzWith_one_integrable hF_lip hμ_int)).norm
                (integrable_const _) (fun x => by rw [Real.norm_eq_abs, abs_sub_comm]; exact hF_app x)
          _ = ((2 * K - 1 : ℕ) : ℝ) * h := by
              rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      have h2 : |∫ x, (f x - F x) ∂ν| ≤ ((2 * K - 1 : ℕ) : ℝ) * h := by
        calc |∫ x, (f x - F x) ∂ν| = ‖∫ x, (f x - F x) ∂ν‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x, ‖f x - F x‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _x, ((2 * K - 1 : ℕ) : ℝ) * h ∂ν :=
              integral_mono ((lipschitzWith_one_integrable hf hν_int).sub (lipschitzWith_one_integrable hF_lip hν_int)).norm
                (integrable_const _) (fun x => by rw [Real.norm_eq_abs, abs_sub_comm]; exact hF_app x)
          _ = ((2 * K - 1 : ℕ) : ℝ) * h := by
              rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      have hsplit : (∫ x, f x ∂μ) - (∫ x, f x ∂ν) =
          (∫ x, (f x - F x) ∂μ) - (∫ x, (f x - F x) ∂ν) + ((∫ x, F x ∂μ) - (∫ x, F x ∂ν)) := by
        rw [integral_sub (lipschitzWith_one_integrable hf hμ_int) (lipschitzWith_one_integrable hF_lip hμ_int),
          integral_sub (lipschitzWith_one_integrable hf hν_int) (lipschitzWith_one_integrable hF_lip hν_int)]
        ring
      rw [hsplit]
      have htri1 := abs_add_le ((∫ x, (f x - F x) ∂μ) - (∫ x, (f x - F x) ∂ν)) ((∫ x, F x ∂μ) - (∫ x, F x ∂ν))
      have htri2 := abs_sub (∫ x, (f x - F x) ∂μ) (∫ x, (f x - F x) ∂ν)
      linarith
    -- Optimize h: handle η = 0 vs 0 < η < 1
    by_cases hη0 : η = 0
    · subst hη0
      have hexp_pos : (0 : ℝ) < (1 : ℝ) / (2 * (K : ℝ) - 1) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have hden : (0 : ℝ) < 2 * (K : ℝ) - 1 := by linarith
        positivity
      rw [Real.zero_rpow hexp_pos.ne', min_eq_right zero_le_one, mul_zero]
      refine wasserstein1_le_of_anchored (a := lamMin) hμ_int hν_int fun f hf _ => ?_
      by_contra hpos
      push Not at hpos
      let h := min 1 (|∫ x, f x ∂μ - ∫ x, f x ∂ν| / (4 * ((2 * K - 1 : ℕ) : ℝ)))
      have h2K_pos : (0 : ℝ) < ((2 * K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * K - 1)
      have hh : 0 < h := lt_min zero_lt_one (div_pos hpos (by positivity))
      have hh1 : h ≤ 1 := min_le_left _ _
      have hb := hbound_h f hf h hh hh1
      simp only [zero_mul, add_zero] at hb
      have hle2 : h ≤ |∫ x, f x ∂μ - ∫ x, f x ∂ν| / (4 * ((2 * K - 1 : ℕ) : ℝ)) := min_le_right _ _
      have : 2 * ((2 * K - 1 : ℕ) : ℝ) * h ≤ |∫ x, f x ∂μ - ∫ x, f x ∂ν| / 2 := by
        have h4 : 0 < 4 * ((2 * K - 1 : ℕ) : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hle2 (by positivity : 0 ≤ 2 * ((2 * K - 1 : ℕ) : ℝ))
        have hsimp : 2 * ((2 * K - 1 : ℕ) : ℝ) * (|∫ x, f x ∂μ - ∫ x, f x ∂ν| / (4 * ((2 * K - 1 : ℕ) : ℝ))) =
            |∫ x, f x ∂μ - ∫ x, f x ∂ν| / 2 := by field_simp [h2K_pos.ne']; ring
        linarith
      linarith
    · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hden_pos : (0 : ℝ) < 2 * (K : ℝ) - 1 := by linarith
      let h : ℝ := η ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))
      have hh : 0 < h := Real.rpow_pos_of_pos hη_pos _
      have hh1 : h ≤ 1 := Real.rpow_le_one hη hη1.le (by positivity)
      rw [min_eq_right hh1]
      have hpow_eq : η * (h ^ (2 * K - 2))⁻¹ = h := by
        have h1 : h ^ (2 * K - 2) = η ^ (((2 * K - 2 : ℕ) : ℝ) / (2 * (K : ℝ) - 1)) := by
          dsimp only [h]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hη]
          congr 1; ring
        rw [h1, ← Real.rpow_neg hη, ← Real.rpow_one_add' hη (by
          have hcast : ((2 * K - 2 : ℕ) : ℝ) = 2 * (K : ℝ) - 2 := by
            have : (2 : ℕ) ≤ 2 * K := by omega
            rw [Nat.cast_sub this]; push_cast; ring
          rw [hcast]
          have : 1 + -((2 * (K : ℝ) - 2) / (2 * (K : ℝ) - 1)) = 1 / (2 * (K : ℝ) - 1) := by
            field_simp [hden_pos.ne']; ring
          rw [this]; positivity)]
        dsimp only [h]
        congr 1
        have hcast : ((2 * K - 2 : ℕ) : ℝ) = 2 * (K : ℝ) - 2 := by
          have : (2 : ℕ) ≤ 2 * K := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        rw [hcast]; field_simp [hden_pos.ne']; ring
      refine wasserstein1_le_of_anchored (a := lamMin) hμ_int hν_int fun f hf _ => ?_
      have hb := hbound_h f hf h hh hh1
      rw [hpow_eq] at hb
      have hC_ge : 2 * ((2 * K - 1 : ℕ) : ℝ) + C_poly ≤ C := by
        dsimp only [C]
        linarith [le_max_right (2 * (lamMax - lamMin)) (2 * ((2 * K - 1 : ℕ) : ℝ) + C_poly)]
      calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
          ≤ (2 * ((2 * K - 1 : ℕ) : ℝ) + C_poly) * h := by linarith
        _ ≤ C * h := mul_le_mul_of_nonneg_right hC_ge hh.le

/-- Full unnormalized-to-normalized `W₁` moment-stability inequality via tilting `dM̃ = x dM / μ₁(M)`:
for any two finite measures `M, M'` supported on `≤ K` points each in `[lamMin, lamMax]` with total
weights in `[sMin, sMax]` and moments `1 ≤ k ≤ 2 * K` differing by at most `δ ≥ 0`,
`W₁(M / M(I), M' / M'(I)) ≤ C * min 1 (δ^{1 / (2K - 1)})`. -/
private lemma wasserstein1_normalized_le_of_moment_diff
    (K : ℕ) (hK : 1 ≤ K) (lamMin lamMax sMin sMax : ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hsMin : 0 < sMin) (hs : sMin < sMax) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M M' : Measure ℝ) [IsFiniteMeasure M] [IsFiniteMeasure M']
        (S S' : Finset ℝ),
        S.card ≤ K → S'.card ≤ K →
        (∀ x ∈ S, x ∈ Set.Icc lamMin lamMax) →
        (∀ x ∈ S', x ∈ Set.Icc lamMin lamMax) →
        M (S : Set ℝ)ᶜ = 0 → M' (S' : Set ℝ)ᶜ = 0 →
        (M Set.univ).toReal ∈ Set.Icc sMin sMax →
        (M' Set.univ).toReal ∈ Set.Icc sMin sMax →
        ∀ δ : ℝ, 0 ≤ δ →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * K → |∫ x, x ^ k ∂M - ∫ x, x ^ k ∂M'| ≤ δ) →
        wasserstein1 ((M Set.univ)⁻¹ • M) ((M' Set.univ)⁻¹ • M') ≤
          C * min 1 (δ ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))) := by
  classical
  have hlamMax : 0 < lamMax := lt_trans hlamMin hlam
  have hsMax : 0 < sMax := lt_trans hsMin hs
  rcases wasserstein1_prob_le_of_moment_diff K hK lamMin lamMax hlamMin hlam with ⟨C_p, hCp_pos, hCp⟩
  let C_tilt : ℝ := (lamMin * sMin)⁻¹ + (sMax * (max 1 lamMax) ^ (2 * K)) * ((lamMin * sMin) ^ 2)⁻¹
  have hCtilt_pos : 0 < C_tilt := by
    have hm1 : 0 < max 1 lamMax := lt_of_lt_of_le zero_lt_one (le_max_left 1 lamMax)
    dsimp only [C_tilt]; positivity
  let L1 : ℝ := (lamMin ^ 2)⁻¹
  let L2 : ℝ := lamMax * (lamMin ^ 2)⁻¹
  let C_back : ℝ := lamMax * L2 + lamMax ^ 2 * ((lamMax - lamMin) * lamMin⁻¹) * L1
  have hCback_pos : 0 < C_back := by
    dsimp only [C_back, L1, L2]
    have hdiff : 0 < lamMax - lamMin := sub_pos.mpr hlam
    positivity
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / (2 * (K : ℝ) - 1) := by
    have : (0 : ℝ) < 2 * (K : ℝ) - 1 := by linarith
    positivity
  let C : ℝ := max (2 * (lamMax - lamMin))
    (C_back * C_p * max 1 (C_tilt ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)))) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max (2 * (lamMax - lamMin))
        (C_back * C_p * max 1 (C_tilt ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)))) :=
      le_trans (by linarith) (le_max_left _ _)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun M M' _ _ S S' hSc hS'c hS_Icc hS'_Icc hMS hM'S hMw hM'w δ hδ hmom => ?_⟩
  -- Basic probability properties of M̄ = (M univ)⁻¹ • M and M̄' = (M' univ)⁻¹ • M'
  have hM_pos : 0 < (M Set.univ).toReal := lt_of_lt_of_le hsMin hMw.1
  have hM'_pos : 0 < (M' Set.univ).toReal := lt_of_lt_of_le hsMin hM'w.1
  have hM_ne0 : M Set.univ ≠ 0 := fun h0 => by rw [h0, ENNReal.toReal_zero] at hM_pos; exact lt_irrefl 0 hM_pos
  have hM'_ne0 : M' Set.univ ≠ 0 := fun h0 => by rw [h0, ENNReal.toReal_zero] at hM'_pos; exact lt_irrefl 0 hM'_pos
  let MBar : Measure ℝ := (M Set.univ)⁻¹ • M
  let MBar' : Measure ℝ := (M' Set.univ)⁻¹ • M'
  have _ : IsProbabilityMeasure MBar := ⟨by
    simp only [MBar, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hM_ne0 (measure_ne_top M _)⟩
  have _ : IsProbabilityMeasure MBar' := ⟨by
    simp only [MBar', Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hM'_ne0 (measure_ne_top M' _)⟩
  have hM_Icc : M (Set.Icc lamMin lamMax)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr fun x hx => hS_Icc x hx) hMS
  have hM'_Icc : M' (Set.Icc lamMin lamMax)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr fun x hx => hS'_Icc x hx) hM'S
  have hMBar_Icc : MBar (Set.Icc lamMin lamMax)ᶜ = 0 := by
    simp only [MBar, Measure.smul_apply, smul_eq_mul, hM_Icc, mul_zero]
  have hMBar'_Icc : MBar' (Set.Icc lamMin lamMax)ᶜ = 0 := by
    simp only [MBar', Measure.smul_apply, smul_eq_mul, hM'_Icc, mul_zero]
  -- If δ ≥ 1, diameter bound finishes immediately
  by_cases hδ1 : 1 ≤ δ
  · have hpow_ge : 1 ≤ δ ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)) := Real.one_le_rpow hδ1 hexp_pos.le
    rw [min_eq_left hpow_ge, mul_one]
    exact le_trans (wasserstein1_le_two_mul_diam hlam.le hMBar_Icc hMBar'_Icc) (by
      have hle := le_max_left (2 * (lamMax - lamMin)) (C_back * C_p * max 1 (C_tilt ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))))
      dsimp only [C]; linarith)
  · push Not at hδ1
    -- Construct tilted probability measures M̃ = (μ1)⁻¹ • M.withDensity (ofReal ∘ id)
    have hM_int_x : Integrable (fun x : ℝ => x) M := by
      refine (integrable_const lamMax).mono' continuous_id.aestronglyMeasurable ?_
      have hae : ∀ᵐ x ∂M, x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM_Icc using 1
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hlamMin hx.1)]; exact hx.2
    have hM'_int_x : Integrable (fun x : ℝ => x) M' := by
      refine (integrable_const lamMax).mono' continuous_id.aestronglyMeasurable ?_
      have hae : ∀ᵐ x ∂M', x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM'_Icc using 1
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hlamMin hx.1)]; exact hx.2
    let μ1 : ℝ := ∫ x, x ∂M
    let μ1' : ℝ := ∫ x, x ∂M'
    have hμ1_bounds : lamMin * sMin ≤ μ1 ∧ μ1 ≤ lamMax * sMax := by
      have hae : ∀ᵐ x ∂M, x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM_Icc using 1
      refine ⟨?_, ?_⟩
      · calc lamMin * sMin ≤ lamMin * (M Set.univ).toReal := mul_le_mul_of_nonneg_left hMw.1 hlamMin.le
          _ = ∫ _x, lamMin ∂M := by rw [integral_const, Measure.real, smul_eq_mul, mul_comm]
          _ ≤ ∫ x, x ∂M := integral_mono_ae (integrable_const _) hM_int_x (by filter_upwards [hae] with x hx; exact hx.1)
      · calc ∫ x, x ∂M ≤ ∫ _x, lamMax ∂M :=
              integral_mono_ae hM_int_x (integrable_const _) (by filter_upwards [hae] with x hx; exact hx.2)
          _ = lamMax * (M Set.univ).toReal := by rw [integral_const, Measure.real, smul_eq_mul, mul_comm]
          _ ≤ lamMax * sMax := mul_le_mul_of_nonneg_left hMw.2 (by linarith)
    have hμ1'_bounds : lamMin * sMin ≤ μ1' ∧ μ1' ≤ lamMax * sMax := by
      have hae : ∀ᵐ x ∂M', x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM'_Icc using 1
      refine ⟨?_, ?_⟩
      · calc lamMin * sMin ≤ lamMin * (M' Set.univ).toReal := mul_le_mul_of_nonneg_left hM'w.1 hlamMin.le
          _ = ∫ _x, lamMin ∂M' := by rw [integral_const, Measure.real, smul_eq_mul, mul_comm]
          _ ≤ ∫ x, x ∂M' := integral_mono_ae (integrable_const _) hM'_int_x (by filter_upwards [hae] with x hx; exact hx.1)
      · calc ∫ x, x ∂M' ≤ ∫ _x, lamMax ∂M' :=
              integral_mono_ae hM'_int_x (integrable_const _) (by filter_upwards [hae] with x hx; exact hx.2)
          _ = lamMax * (M' Set.univ).toReal := by rw [integral_const, Measure.real, smul_eq_mul, mul_comm]
          _ ≤ lamMax * sMax := mul_le_mul_of_nonneg_left hM'w.2 (by linarith)
    have hμ1_pos : 0 < μ1 := lt_of_lt_of_le (mul_pos hlamMin hsMin) hμ1_bounds.1
    have hμ1'_pos : 0 < μ1' := lt_of_lt_of_le (mul_pos hlamMin hsMin) hμ1'_bounds.1
    let Mtil : Measure ℝ := M.withDensity fun x => ENNReal.ofReal (x / μ1)
    let Mtil' : Measure ℝ := M'.withDensity fun x => ENNReal.ofReal (x / μ1')
    have hMtil_prob : IsProbabilityMeasure Mtil := ⟨by
      simp only [Mtil, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have hae : ∀ᵐ x ∂M, 0 ≤ x / μ1 := by
        have hae' : ∀ᵐ x ∂M, x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM_Icc using 1
        filter_upwards [hae'] with x hx; exact div_nonneg (le_trans hlamMin.le hx.1) hμ1_pos.le
      rw [← ofReal_integral_eq_lintegral_ofReal (hM_int_x.div_const μ1) hae,
        integral_div, div_self hμ1_pos.ne', ENNReal.ofReal_one]⟩
    have hMtil'_prob : IsProbabilityMeasure Mtil' := ⟨by
      simp only [Mtil', withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have hae : ∀ᵐ x ∂M', 0 ≤ x / μ1' := by
        have hae' : ∀ᵐ x ∂M', x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM'_Icc using 1
        filter_upwards [hae'] with x hx; exact div_nonneg (le_trans hlamMin.le hx.1) hμ1'_pos.le
      rw [← ofReal_integral_eq_lintegral_ofReal (hM'_int_x.div_const μ1') hae,
        integral_div, div_self hμ1'_pos.ne', ENNReal.ofReal_one]⟩
    have hMtil_int_eq : ∀ g : ℝ → ℝ, (∫ x, g x ∂Mtil) = (∫ x, (x / μ1) * g x ∂M) := fun g => by
      simp only [Mtil]
      have hdm : Measurable (fun x : ℝ => ENNReal.ofReal (x / μ1)) :=
        ENNReal.measurable_ofReal.comp (measurable_id.div_const μ1)
      rw [integral_withDensity_eq_integral_toReal_smul hdm
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ x ∂M, x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM_Icc using 1
      filter_upwards [hae] with x hx
      rw [ENNReal.toReal_ofReal (div_nonneg (le_trans hlamMin.le hx.1) hμ1_pos.le), smul_eq_mul]
    have hMtil'_int_eq : ∀ g : ℝ → ℝ, (∫ x, g x ∂Mtil') = (∫ x, (x / μ1') * g x ∂M') := fun g => by
      simp only [Mtil']
      have hdm : Measurable (fun x : ℝ => ENNReal.ofReal (x / μ1')) :=
        ENNReal.measurable_ofReal.comp (measurable_id.div_const μ1')
      rw [integral_withDensity_eq_integral_toReal_smul hdm
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ x ∂M', x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM'_Icc using 1
      filter_upwards [hae] with x hx
      rw [ENNReal.toReal_ofReal (div_nonneg (le_trans hlamMin.le hx.1) hμ1'_pos.le), smul_eq_mul]
    -- Union support S ∪ S' has card ≤ 2*K and supports both Mtil and Mtil'
    let U : Finset ℝ := S ∪ S'
    have hU_card : U.card ≤ 2 * K := le_trans (Finset.card_union_le S S') (by omega)
    have hU_Icc : ∀ x ∈ U, x ∈ Set.Icc lamMin lamMax := fun x hx => by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact hS_Icc x h1
      · exact hS'_Icc x h2
    have hMtil_U : Mtil (U : Set ℝ)ᶜ = 0 := by
      have hsub : (U : Set ℝ)ᶜ ⊆ (S : Set ℝ)ᶜ :=
        Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_left)
      have hnull : M (U : Set ℝ)ᶜ = 0 := measure_mono_null hsub hMS
      simp only [Mtil, withDensity_apply _ (Finset.finite_toSet U).measurableSet.compl]
      exact setLIntegral_measure_zero _ _ hnull
    have hMtil'_U : Mtil' (U : Set ℝ)ᶜ = 0 := by
      have hsub : (U : Set ℝ)ᶜ ⊆ (S' : Set ℝ)ᶜ :=
        Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_right)
      have hnull : M' (U : Set ℝ)ᶜ = 0 := measure_mono_null hsub hM'S
      simp only [Mtil', withDensity_apply _ (Finset.finite_toSet U).measurableSet.compl]
      exact setLIntegral_measure_zero _ _ hnull
    -- Tilted moments 1 ≤ k ≤ 2*K - 1 agree within C_tilt * δ
    have htil_mom : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * K - 1 →
        |∫ x, x ^ k ∂Mtil - ∫ x, x ^ k ∂Mtil'| ≤ C_tilt * δ := by
      intro k hk1 hk2
      rw [hMtil_int_eq, hMtil'_int_eq]
      have hrew : ∀ (c : ℝ), (fun x : ℝ => (x / c) * x ^ k) = fun x => c⁻¹ * x ^ (k + 1) := fun c => by
        funext x; rw [pow_succ]; ring
      rw [hrew μ1, hrew μ1', integral_const_mul, integral_const_mul]
      set a := ∫ x, x ^ (k + 1) ∂M
      set a' := ∫ x, x ^ (k + 1) ∂M'
      have ha_diff : |a - a'| ≤ δ := hmom (k + 1) (by omega) (by omega)
      have hμ1_diff : |μ1 - μ1'| ≤ δ := by
        simpa [μ1, μ1'] using hmom 1 le_rfl (by omega)
      have ha'_bd : |a'| ≤ sMax * (max 1 lamMax) ^ (2 * K) := by
        have hae : ∀ᵐ x ∂M', x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM'_Icc using 1
        have hM1 : 1 ≤ max 1 lamMax := le_max_left 1 lamMax
        have hM_ge : lamMax ≤ max 1 lamMax := le_max_right 1 lamMax
        have hpow_le : ∀ x ∈ Set.Icc lamMin lamMax, |x ^ (k + 1)| ≤ (max 1 lamMax) ^ (2 * K) := fun x hx => by
          rw [abs_pow, abs_of_pos (lt_of_lt_of_le hlamMin hx.1)]
          calc x ^ (k + 1) ≤ (max 1 lamMax) ^ (k + 1) :=
                pow_le_pow_left₀ (le_trans hlamMin.le hx.1) (le_trans hx.2 hM_ge) _
            _ ≤ (max 1 lamMax) ^ (2 * K) := pow_le_pow_right₀ hM1 (by omega)
        have hint_p : Integrable (fun x : ℝ => x ^ (k + 1)) M' := by
          refine (integrable_const ((max 1 lamMax) ^ (2 * K))).mono' (continuous_pow (k + 1)).aestronglyMeasurable ?_
          filter_upwards [hae] with x hx
          rw [Real.norm_eq_abs]; exact hpow_le x hx
        calc |a'| = ‖∫ x, x ^ (k + 1) ∂M'‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x, ‖x ^ (k + 1)‖ ∂M' := norm_integral_le_integral_norm _
          _ ≤ ∫ _x, (max 1 lamMax) ^ (2 * K) ∂M' :=
              integral_mono_ae hint_p.norm (integrable_const _)
                (by filter_upwards [hae] with x hx; rw [Real.norm_eq_abs]; exact hpow_le x hx)
          _ = (M' Set.univ).toReal * (max 1 lamMax) ^ (2 * K) := by
              rw [integral_const, Measure.real, smul_eq_mul]
          _ ≤ sMax * (max 1 lamMax) ^ (2 * K) :=
              mul_le_mul_of_nonneg_right hM'w.2 (pow_nonneg (by positivity) _)
      have hident : μ1⁻¹ * a - μ1'⁻¹ * a' = (a - a') / μ1 + a' * (μ1' - μ1) / (μ1 * μ1') := by
        field_simp [hμ1_pos.ne', hμ1'_pos.ne']; ring
      rw [hident]
      have htri := abs_add_le ((a - a') / μ1) (a' * (μ1' - μ1) / (μ1 * μ1'))
      have ht1 : |(a - a') / μ1| ≤ (lamMin * sMin)⁻¹ * δ := by
        rw [abs_div, abs_of_pos hμ1_pos]
        calc |a - a'| / μ1 ≤ δ / (lamMin * sMin) :=
              div_le_div₀ hδ ha_diff (mul_pos hlamMin hsMin) hμ1_bounds.1
          _ = (lamMin * sMin)⁻¹ * δ := by ring
      have ht2 : |a' * (μ1' - μ1) / (μ1 * μ1')| ≤
          (sMax * (max 1 lamMax) ^ (2 * K)) * ((lamMin * sMin) ^ 2)⁻¹ * δ := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hμ1_pos, abs_of_pos hμ1'_pos, abs_sub_comm]
        have hden : (lamMin * sMin) ^ 2 ≤ μ1 * μ1' := by
          rw [sq]; exact mul_le_mul hμ1_bounds.1 hμ1'_bounds.1 (mul_pos hlamMin hsMin).le hμ1_pos.le
        calc |a'| * |μ1 - μ1'| / (μ1 * μ1')
            ≤ (sMax * (max 1 lamMax) ^ (2 * K)) * δ / (lamMin * sMin) ^ 2 :=
              div_le_div₀ (by positivity)
                (mul_le_mul ha'_bd hμ1_diff (abs_nonneg _) (by positivity))
                (sq_pos_of_pos (mul_pos hlamMin hsMin)) hden
          _ = (sMax * (max 1 lamMax) ^ (2 * K)) * ((lamMin * sMin) ^ 2)⁻¹ * δ := by ring
      dsimp only [C_tilt]
      linarith
    -- Apply hCp to Mtil, Mtil'
    have hW1_til : wasserstein1 Mtil Mtil' ≤ C_p * min 1 ((C_tilt * δ) ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))) :=
      hCp Mtil Mtil' U hU_card hU_Icc hMtil_U hMtil'_U (C_tilt * δ) (mul_nonneg hCtilt_pos.le hδ) htil_mom
    -- Pass back from W₁(Mtil, Mtil') to W₁(MBar, MBar') via anchored 1-Lipschitz tests
    have hW1_back : wasserstein1 MBar MBar' ≤ C_back * wasserstein1 Mtil Mtil' := by
      have hMtil_Icc : Mtil (Set.Icc lamMin lamMax)ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr fun x hx => hU_Icc x hx) hMtil_U
      have hMtil'_Icc : Mtil' (Set.Icc lamMin lamMax)ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr fun x hx => hU_Icc x hx) hMtil'_U
      have hMtil_int := integrable_id_of_Icc_support hlam.le hMtil_Icc
      have hMtil'_int := integrable_id_of_Icc_support hlam.le hMtil'_Icc
      have hMBar_int := integrable_id_of_Icc_support hlam.le hMBar_Icc
      have hMBar'_int := integrable_id_of_Icc_support hlam.le hMBar'_Icc
      -- Clamping helper clamp x = max lamMin (min lamMax x) is 1-Lipschitz
      let cl : ℝ → ℝ := fun x => max lamMin (min lamMax x)
      have hcl_lip : LipschitzWith 1 cl := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, cl]
        have h1 : |max lamMin (min lamMax x) - max lamMin (min lamMax y)| ≤ |min lamMax x - min lamMax y| := by
          rw [max_comm lamMin, max_comm lamMin]
          exact abs_max_sub_max_le_abs _ _ _
        have h2 : |min lamMax x - min lamMax y| ≤ |x - y| := by
          have hm : ∀ u : ℝ, min lamMax u = -max (-u) (-lamMax) := fun u => by
            rw [max_comm, ← min_neg_neg, neg_neg, neg_neg]
          rw [hm x, hm y, neg_sub_neg, abs_sub_comm]
          have h1 := abs_max_sub_max_le_abs (-x) (-y) (-lamMax)
          have hsub : -x - -y = -(x - y) := by ring
          rw [hsub, abs_neg] at h1
          exact h1
        exact le_trans h1 h2
      have hcl_mem : ∀ x : ℝ, cl x ∈ Set.Icc lamMin lamMax := fun x =>
        ⟨le_max_left _ _, max_le hlam.le (min_le_left _ _)⟩
      have hcl_eq : ∀ x ∈ Set.Icc lamMin lamMax, cl x = x := fun x hx => by
        simp only [cl, min_eq_right hx.2, max_eq_right hx.1]
      -- g1(x) = (cl x)⁻¹ is L1-Lipschitz
      let g1 : ℝ → ℝ := fun x => (cl x)⁻¹
      have hg1_lip : LipschitzWith ⟨L1, by positivity⟩ g1 := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        simp only [Real.dist_eq, g1]
        have hx_pos : 0 < cl x := lt_of_lt_of_le hlamMin (hcl_mem x).1
        have hy_pos : 0 < cl y := lt_of_lt_of_le hlamMin (hcl_mem y).1
        rw [inv_sub_inv hx_pos.ne' hy_pos.ne', abs_div, abs_mul,
          abs_of_pos hx_pos, abs_of_pos hy_pos, abs_sub_comm]
        have hdenom : lamMin ^ 2 ≤ cl x * cl y := by
          rw [sq]; exact mul_le_mul (hcl_mem x).1 (hcl_mem y).1 hlamMin.le hx_pos.le
        have hnum : |cl x - cl y| ≤ |x - y| := lipschitzWith_one_abs_sub_le hcl_lip x y
        calc |cl x - cl y| / (cl x * cl y)
            ≤ |x - y| / (lamMin ^ 2) := div_le_div₀ (abs_nonneg _) hnum (sq_pos_of_pos hlamMin) hdenom
          _ = L1 * |x - y| := by dsimp only [L1]; ring
      have hg1_Mtil : ∫ x, g1 x ∂Mtil = (M Set.univ).toReal / μ1 := by
        rw [hMtil_int_eq]
        have hcongr : (∫ x, (x / μ1) * g1 x ∂M) = ∫ _x, μ1⁻¹ ∂M := by
          refine integral_congr_ae ?_
          have hae : ∀ᵐ x ∂M, x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM_Icc using 1
          filter_upwards [hae] with x hx
          have hx_pos : 0 < x := lt_of_lt_of_le hlamMin hx.1
          simp only [g1, hcl_eq x hx]
          field_simp [hx_pos.ne', hμ1_pos.ne']
        rw [hcongr, integral_const, Measure.real, smul_eq_mul, mul_comm, div_eq_inv_mul]
      have hg1_Mtil' : ∫ x, g1 x ∂Mtil' = (M' Set.univ).toReal / μ1' := by
        rw [hMtil'_int_eq]
        have hcongr : (∫ x, (x / μ1') * g1 x ∂M') = ∫ _x, μ1'⁻¹ ∂M' := by
          refine integral_congr_ae ?_
          have hae : ∀ᵐ x ∂M', x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM'_Icc using 1
          filter_upwards [hae] with x hx
          have hx_pos : 0 < x := lt_of_lt_of_le hlamMin hx.1
          simp only [g1, hcl_eq x hx]
          field_simp [hx_pos.ne', hμ1'_pos.ne']
        rw [hcongr, integral_const, Measure.real, smul_eq_mul, mul_comm, div_eq_inv_mul]
      have hdiff_g1 : |(M Set.univ).toReal / μ1 - (M' Set.univ).toReal / μ1'| ≤ L1 * wasserstein1 Mtil Mtil' := by
        rw [← hg1_Mtil, ← hg1_Mtil']
        have hL1_pos : 0 < L1 := by dsimp only [L1]; positivity
        have hsc_lip : LipschitzWith 1 (fun x => L1⁻¹ * g1 x) := by
          refine LipschitzWith.of_dist_le_mul fun x y => ?_
          simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
            abs_of_pos (inv_pos.mpr hL1_pos)]
          have hg := hg1_lip.dist_le_mul x y
          simp only [Real.dist_eq] at hg
          calc L1⁻¹ * |g1 x - g1 y| ≤ L1⁻¹ * (L1 * |x - y|) :=
                mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hL1_pos.le)
            _ = |x - y| := by field_simp [hL1_pos.ne']
        have h1 := wasserstein1_ge_of_lipschitz hMtil_int hMtil'_int hsc_lip
        rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hL1_pos)] at h1
        exact (inv_mul_le_iff₀ hL1_pos).mp h1
      -- Now apply wasserstein1_le_of_anchored
      refine wasserstein1_le_of_anchored (a := lamMin) hMBar_int hMBar'_int fun f hf hfa => ?_
      let g2 : ℝ → ℝ := fun x => f (cl x) / cl x
      have hf_cl_bd : ∀ x : ℝ, |f (cl x)| ≤ lamMax - lamMin := fun x => by
        have h1 := lipschitzWith_one_abs_sub_le hf (cl x) lamMin
        rw [hfa, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hcl_mem x).1)] at h1
        linarith [(hcl_mem x).2]
      have hg2_lip : LipschitzWith ⟨L2, by positivity⟩ g2 := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        simp only [Real.dist_eq, g2]
        have hx_pos : 0 < cl x := lt_of_lt_of_le hlamMin (hcl_mem x).1
        have hy_pos : 0 < cl y := lt_of_lt_of_le hlamMin (hcl_mem y).1
        have hident : f (cl x) / cl x - f (cl y) / cl y =
            (f (cl x) - f (cl y)) / cl x + f (cl y) * (cl y - cl x) / (cl x * cl y) := by
          field_simp [hx_pos.ne', hy_pos.ne']; ring
        rw [hident]
        have htri := abs_add_le ((f (cl x) - f (cl y)) / cl x) (f (cl y) * (cl y - cl x) / (cl x * cl y))
        have hcl_d : |cl x - cl y| ≤ |x - y| := lipschitzWith_one_abs_sub_le hcl_lip x y
        have h1 : |(f (cl x) - f (cl y)) / cl x| ≤ lamMin⁻¹ * |x - y| := by
          rw [abs_div, abs_of_pos hx_pos]
          calc |f (cl x) - f (cl y)| / cl x ≤ |cl x - cl y| / lamMin :=
                div_le_div₀ (abs_nonneg _) (lipschitzWith_one_abs_sub_le hf _ _) hlamMin (hcl_mem x).1
            _ ≤ |x - y| / lamMin := div_le_div_of_nonneg_right hcl_d hlamMin.le
            _ = lamMin⁻¹ * |x - y| := by ring
        have h2 : |f (cl y) * (cl y - cl x) / (cl x * cl y)| ≤ (lamMax - lamMin) * (lamMin ^ 2)⁻¹ * |x - y| := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos hx_pos, abs_of_pos hy_pos, abs_sub_comm]
          have hdenom : lamMin ^ 2 ≤ cl x * cl y := by
            rw [sq]; exact mul_le_mul (hcl_mem x).1 (hcl_mem y).1 hlamMin.le hx_pos.le
          calc |f (cl y)| * |cl x - cl y| / (cl x * cl y)
              ≤ (lamMax - lamMin) * |x - y| / (lamMin ^ 2) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (hf_cl_bd y) hcl_d (abs_nonneg _) (by linarith))
                  (sq_pos_of_pos hlamMin) hdenom
            _ = (lamMax - lamMin) * (lamMin ^ 2)⁻¹ * |x - y| := by ring
        have hsum_L2 : lamMin⁻¹ + (lamMax - lamMin) * (lamMin ^ 2)⁻¹ = L2 := by
          dsimp only [L2]; field_simp [hlamMin.ne']; ring
        calc |(f (cl x) - f (cl y)) / cl x + f (cl y) * (cl y - cl x) / (cl x * cl y)|
            ≤ lamMin⁻¹ * |x - y| + (lamMax - lamMin) * (lamMin ^ 2)⁻¹ * |x - y| := by linarith
          _ = L2 * |x - y| := by rw [← add_mul, hsum_L2]
      have hg2_Mtil : ∫ x, g2 x ∂Mtil = (∫ x, f x ∂M) / μ1 := by
        rw [hMtil_int_eq, ← integral_div]
        refine integral_congr_ae ?_
        have hae : ∀ᵐ x ∂M, x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM_Icc using 1
        filter_upwards [hae] with x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hlamMin hx.1
        simp only [g2, hcl_eq x hx]; field_simp [hx_pos.ne', hμ1_pos.ne']
      have hg2_Mtil' : ∫ x, g2 x ∂Mtil' = (∫ x, f x ∂M') / μ1' := by
        rw [hMtil'_int_eq, ← integral_div]
        refine integral_congr_ae ?_
        have hae : ∀ᵐ x ∂M', x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM'_Icc using 1
        filter_upwards [hae] with x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hlamMin hx.1
        simp only [g2, hcl_eq x hx]; field_simp [hx_pos.ne', hμ1'_pos.ne']
      have hdiff_g2 : |(∫ x, f x ∂M) / μ1 - (∫ x, f x ∂M') / μ1'| ≤ L2 * wasserstein1 Mtil Mtil' := by
        rw [← hg2_Mtil, ← hg2_Mtil']
        have hL2_pos : 0 < L2 := by dsimp only [L2]; positivity
        have hsc_lip : LipschitzWith 1 (fun x => L2⁻¹ * g2 x) := by
          refine LipschitzWith.of_dist_le_mul fun x y => ?_
          simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
            abs_of_pos (inv_pos.mpr hL2_pos)]
          have hg := hg2_lip.dist_le_mul x y
          simp only [Real.dist_eq] at hg
          calc L2⁻¹ * |g2 x - g2 y| ≤ L2⁻¹ * (L2 * |x - y|) :=
                mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hL2_pos.le)
            _ = |x - y| := by field_simp [hL2_pos.ne']
        have h1 := wasserstein1_ge_of_lipschitz hMtil_int hMtil'_int hsc_lip
        rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hL2_pos)] at h1
        exact (inv_mul_le_iff₀ hL2_pos).mp h1
      -- Express ∫ f dMBar = ((∫ f dM)/μ1) / ((M univ).toReal / μ1)
      have hMBar_eq : ∫ x, f x ∂MBar = ((∫ x, f x ∂M) / μ1) / ((M Set.univ).toReal / μ1) := by
        simp only [MBar, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
        field_simp [hM_pos.ne', hμ1_pos.ne']
      have hMBar'_eq : ∫ x, f x ∂MBar' = ((∫ x, f x ∂M') / μ1') / ((M' Set.univ).toReal / μ1') := by
        simp only [MBar', integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
        field_simp [hM'_pos.ne', hμ1'_pos.ne']
      set p1 := (M Set.univ).toReal / μ1
      set p1' := (M' Set.univ).toReal / μ1'
      set q2 := (∫ x, f x ∂M) / μ1
      set q2' := (∫ x, f x ∂M') / μ1'
      have hp1_lo : lamMax⁻¹ ≤ p1 := by
        have hae : ∀ᵐ x ∂M, x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM_Icc using 1
        have hle : μ1 ≤ lamMax * (M Set.univ).toReal := by
          calc μ1 = ∫ x, x ∂M := rfl
            _ ≤ ∫ _x, lamMax ∂M := integral_mono_ae hM_int_x (integrable_const _)
                  (by filter_upwards [hae] with x hx; exact hx.2)
            _ = lamMax * (M Set.univ).toReal := by rw [integral_const, Measure.real, smul_eq_mul, mul_comm]
        dsimp only [p1]
        rw [inv_le_iff_one_le_mul₀' hlamMax, mul_div_assoc', le_div_iff₀ hμ1_pos, one_mul]
        exact hle
      have hp1'_lo : lamMax⁻¹ ≤ p1' := by
        have hae : ∀ᵐ x ∂M', x ∈ Set.Icc lamMin lamMax := by rw [ae_iff]; convert hM'_Icc using 1
        have hle : μ1' ≤ lamMax * (M' Set.univ).toReal := by
          calc μ1' = ∫ x, x ∂M' := rfl
            _ ≤ ∫ _x, lamMax ∂M' := integral_mono_ae hM'_int_x (integrable_const _)
                  (by filter_upwards [hae] with x hx; exact hx.2)
            _ = lamMax * (M' Set.univ).toReal := by rw [integral_const, Measure.real, smul_eq_mul, mul_comm]
        dsimp only [p1']
        rw [inv_le_iff_one_le_mul₀' hlamMax, mul_div_assoc', le_div_iff₀ hμ1'_pos, one_mul]
        exact hle
      have hp1_pos : 0 < p1 := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hp1_lo
      have hp1'_pos : 0 < p1' := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hp1'_lo
      have hq2'_bd : |q2'| ≤ (lamMax - lamMin) * lamMin⁻¹ := by
        rw [← hg2_Mtil']
        calc |∫ x, g2 x ∂Mtil'| = ‖∫ x, g2 x ∂Mtil'‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x, ‖g2 x‖ ∂Mtil' := norm_integral_le_integral_norm _
          _ ≤ ∫ _x, ((lamMax - lamMin) * lamMin⁻¹) ∂Mtil' := by
              have hg2_int : Integrable g2 Mtil' := by
                have hL2_pos : 0 < L2 := by dsimp only [L2]; positivity
                have hsc_lip : LipschitzWith 1 (fun x => L2⁻¹ * g2 x) := by
                  refine LipschitzWith.of_dist_le_mul fun x y => ?_
                  simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
                    abs_of_pos (inv_pos.mpr hL2_pos)]
                  have hg := hg2_lip.dist_le_mul x y
                  simp only [Real.dist_eq] at hg
                  calc L2⁻¹ * |g2 x - g2 y| ≤ L2⁻¹ * (L2 * |x - y|) :=
                        mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hL2_pos.le)
                    _ = |x - y| := by field_simp [hL2_pos.ne']
                have hmul := (lipschitzWith_one_integrable hsc_lip hMtil'_int).const_mul L2
                refine hmul.congr (Filter.Eventually.of_forall fun x => ?_)
                dsimp only; field_simp [hL2_pos.ne']
              refine integral_mono hg2_int.norm (integrable_const _) fun x => ?_
              rw [Real.norm_eq_abs]; dsimp only [g2]
              rw [abs_div, abs_of_pos (lt_of_lt_of_le hlamMin (hcl_mem x).1)]
              calc |f (cl x)| / cl x ≤ (lamMax - lamMin) / lamMin :=
                    div_le_div₀ (by linarith) (hf_cl_bd x) hlamMin (hcl_mem x).1
                _ = (lamMax - lamMin) * lamMin⁻¹ := by ring
          _ = (lamMax - lamMin) * lamMin⁻¹ := by
              rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      rw [hMBar_eq, hMBar'_eq]
      have hquot : q2 / p1 - q2' / p1' = (q2 - q2') / p1 + q2' * (p1' - p1) / (p1 * p1') := by
        field_simp [hp1_pos.ne', hp1'_pos.ne']; ring
      rw [hquot]
      have hW1_nn : 0 ≤ wasserstein1 Mtil Mtil' := wasserstein1_nonneg hMtil_int hMtil'_int
      have htri := abs_add_le ((q2 - q2') / p1) (q2' * (p1' - p1) / (p1 * p1'))
      have ht1 : |(q2 - q2') / p1| ≤ lamMax * (L2 * wasserstein1 Mtil Mtil') := by
        rw [abs_div, abs_of_pos hp1_pos]
        calc |q2 - q2'| / p1 ≤ (L2 * wasserstein1 Mtil Mtil') / lamMax⁻¹ :=
              div_le_div₀ (by positivity) hdiff_g2 (inv_pos.mpr hlamMax) hp1_lo
          _ = lamMax * (L2 * wasserstein1 Mtil Mtil') := by rw [div_inv_eq_mul, mul_comm]
      have ht2 : |q2' * (p1' - p1) / (p1 * p1')| ≤
          lamMax ^ 2 * ((lamMax - lamMin) * lamMin⁻¹) * (L1 * wasserstein1 Mtil Mtil') := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hp1_pos, abs_of_pos hp1'_pos, abs_sub_comm]
        have hden : (lamMax⁻¹) ^ 2 ≤ p1 * p1' := by
          rw [sq]; exact mul_le_mul hp1_lo hp1'_lo (inv_nonneg.mpr hlamMax.le) hp1_pos.le
        have hdiff_lm : 0 ≤ lamMax - lamMin := by linarith
        calc |q2'| * |p1 - p1'| / (p1 * p1')
            ≤ ((lamMax - lamMin) * lamMin⁻¹) * (L1 * wasserstein1 Mtil Mtil') / (lamMax⁻¹) ^ 2 :=
              div_le_div₀ (by positivity)
                (mul_le_mul hq2'_bd hdiff_g1 (abs_nonneg _) (by positivity))
                (sq_pos_of_pos (inv_pos.mpr hlamMax)) hden
          _ = lamMax ^ 2 * ((lamMax - lamMin) * lamMin⁻¹) * (L1 * wasserstein1 Mtil Mtil') := by
              rw [inv_pow, div_inv_eq_mul]; ring
      dsimp only [C_back]
      linarith
    -- Combine hW1_back and hW1_til
    have hpow_le : δ ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)) ≤ 1 := Real.rpow_le_one hδ hδ1.le hexp_pos.le
    rw [min_eq_right hpow_le]
    have hmul_pow : min 1 ((C_tilt * δ) ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))) ≤
        max 1 (C_tilt ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))) * δ ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)) := by
      calc min 1 ((C_tilt * δ) ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)))
          ≤ (C_tilt * δ) ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)) := min_le_right _ _
        _ = C_tilt ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)) * δ ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)) :=
            Real.mul_rpow hCtilt_pos.le hδ
        _ ≤ max 1 (C_tilt ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))) * δ ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ _)
    have hC_ge : C_back * C_p * max 1 (C_tilt ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))) ≤ C := by
      dsimp only [C]
      linarith [le_max_right (2 * (lamMax - lamMin))
        (C_back * C_p * max 1 (C_tilt ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))))]
    calc wasserstein1 MBar MBar'
        ≤ C_back * wasserstein1 Mtil Mtil' := hW1_back
      _ ≤ C_back * (C_p * min 1 ((C_tilt * δ) ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)))) :=
          mul_le_mul_of_nonneg_left hW1_til hCback_pos.le
      _ ≤ C_back * (C_p * (max 1 (C_tilt ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))) *
            δ ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul_pow hCp_pos.le) hCback_pos.le
      _ = (C_back * C_p * max 1 (C_tilt ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)))) *
            δ ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)) := by ring
      _ ≤ C * δ ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hδ _)

end WassersteinMomentStability

/-! ## Part 2: Finite-Net Minimum-Distance Estimator and Merging Upper Bound -/

section MergingUpperBound

/-- Measurable argmin over a nonempty finite index set `Fin m`. -/
private noncomputable def argminFin : ∀ {m : ℕ}, 0 < m → (Fin m → ℝ) → Fin m
  | 0, hm, _ => absurd hm (lt_irrefl 0)
  | 1, _, _ => 0
  | m + 2, _, f =>
    let best := argminFin (Nat.succ_pos m) (fun i : Fin (m + 1) => f i.castSucc)
    if f (Fin.last (m + 1)) < f best.castSucc then Fin.last (m + 1) else best.castSucc

private lemma argminFin_le : ∀ {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (j : Fin m),
    f (argminFin hm f) ≤ f j
  | 0, hm, _, _ => absurd hm (lt_irrefl 0)
  | 1, _, f, j => by rw [Subsingleton.elim (argminFin _ f) j]
  | m + 2, _, f, j => by
    dsimp only [argminFin]
    set best := argminFin (Nat.succ_pos m) (fun i : Fin (m + 1) => f i.castSucc)
    have hih : ∀ i : Fin (m + 1), f best.castSucc ≤ f i.castSucc :=
      argminFin_le (Nat.succ_pos m) (fun i : Fin (m + 1) => f i.castSucc)
    by_cases hlt : f (Fin.last (m + 1)) < f best.castSucc
    · rw [ite_eq_left hlt]
      refine Fin.lastCases le_rfl (fun i => le_trans hlt.le (hih i)) j
    · rw [ite_eq_right hlt]
      push Not at hlt
      refine Fin.lastCases hlt (fun i => hih i) j

private lemma measurable_argminFin {α : Type*} [MeasurableSpace α] :
    ∀ {m : ℕ} (hm : 0 < m) (F : Fin m → α → ℝ),
      (∀ j, Measurable (F j)) →
      Measurable (fun ω => argminFin hm (fun j => F j ω))
  | 0, hm, _, _ => absurd hm (lt_irrefl 0)
  | 1, _, _, _ => measurable_const
  | m + 2, _, F, hF => by
    have hih : Measurable (fun ω => argminFin (Nat.succ_pos m) (fun i : Fin (m + 1) => F i.castSucc ω)) :=
      measurable_argminFin (Nat.succ_pos m) (fun i => F i.castSucc) (fun i => hF i.castSucc)
    have hval_best : Measurable (fun ω =>
        F (argminFin (Nat.succ_pos m) (fun i : Fin (m + 1) => F i.castSucc ω)).castSucc ω) := by
      have heq : (fun ω => F (argminFin (Nat.succ_pos m) (fun i : Fin (m + 1) => F i.castSucc ω)).castSucc ω) =
          fun ω => ∑ i : Fin (m + 1),
            if argminFin (Nat.succ_pos m) (fun k : Fin (m + 1) => F k.castSucc ω) = i then F i.castSucc ω else 0 := by
        funext ω
        rw [Finset.sum_ite_eq Finset.univ (argminFin (Nat.succ_pos m) (fun k : Fin (m + 1) => F k.castSucc ω))]
        simp
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun i _ => ?_
      exact Measurable.ite (measurableSet_eq_fun hih measurable_const) (hF i.castSucc) measurable_const
    have hcond : MeasurableSet {ω | F (Fin.last (m + 1)) ω <
        F (argminFin (Nat.succ_pos m) (fun i : Fin (m + 1) => F i.castSucc ω)).castSucc ω} :=
      measurableSet_lt (hF (Fin.last (m + 1))) hval_best
    change Measurable (fun ω =>
      if F (Fin.last (m + 1)) ω <
          F (argminFin (Nat.succ_pos m) (fun i : Fin (m + 1) => F i.castSucc ω)).castSucc ω
      then Fin.last (m + 1)
      else (argminFin (Nat.succ_pos m) (fun i : Fin (m + 1) => F i.castSucc ω)).castSucc)
    exact Measurable.ite hcond measurable_const ((measurable_of_countable Fin.castSucc).comp hih)

/-- Elementary concave tangent bound for `α ∈ (0, 1]`: `u^α ≤ t^α + t^(α - 1) * u` for `u ≥ 0, t > 0`. -/
private lemma rpow_le_tangent {α u t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : 0 ≤ u) (ht : 0 < t) :
    u ^ α ≤ t ^ α + t ^ (α - 1) * u := by
  by_cases hut : u ≤ t
  · have h1 : u ^ α ≤ t ^ α := Real.rpow_le_rpow hu hut hα0.le
    have h2 : 0 ≤ t ^ (α - 1) * u := mul_nonneg (Real.rpow_nonneg ht.le _) hu
    linarith
  · push Not at hut
    have hratio : 1 ≤ u / t := (one_le_div ht).mpr hut.le
    have h1 : (u / t) ^ α ≤ (u / t) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hratio hα1
    rw [Real.rpow_one, Real.div_rpow hu ht.le] at h1
    have h2 : u ^ α ≤ t ^ (α - 1) * u := by
      have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos ht α)).mp h1
      calc u ^ α ≤ (u / t) * t ^ α := hmul
        _ = (t ^ α / t) * u := by ring
        _ = t ^ (α - 1) * u := by
            rw [Real.rpow_sub ht, Real.rpow_one]
    linarith [Real.rpow_nonneg ht.le α]

/-- Atomic measure on `ℝ` with atoms `x : Fin K → ℝ` and nonnegative weights `w : Fin K → ℝ`. -/
private noncomputable def atomMeas {K : ℕ} (x w : Fin K → ℝ) : Measure ℝ :=
  ∑ i : Fin K, ENNReal.ofReal (w i) • Measure.dirac (x i)

private lemma atomMeas_univ_toReal {K : ℕ} (x w : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (atomMeas x w Set.univ).toReal = ∑ i : Fin K, w i := by
  unfold atomMeas
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => by
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
    ENNReal.toReal_ofReal (hw i)]

private lemma atomMeas_isFinite {K : ℕ} (x w : Fin K → ℝ) :
    IsFiniteMeasure (atomMeas x w) := by
  refine ⟨?_⟩
  unfold atomMeas
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ => by
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.ofReal_lt_top

private lemma atomMeas_support_image {K : ℕ} (x w : Fin K → ℝ) :
    atomMeas x w (Finset.image x Finset.univ : Set ℝ)ᶜ = 0 := by
  classical
  unfold atomMeas
  rw [Measure.finsetSum_apply, Finset.sum_eq_zero_iff]
  intro i _
  simp only [Measure.smul_apply, smul_eq_mul]
  have hmem : x i ∈ (Finset.image x Finset.univ : Set ℝ) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i))
  rw [Measure.dirac_apply' _ (Finset.finite_toSet _).measurableSet.compl]
  simp

private lemma atomMeas_integral_pow {K : ℕ} (x w : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) (r : ℕ) :
    ∫ t : ℝ, t ^ r ∂(atomMeas x w) = ∑ i : Fin K, w i * (x i) ^ r := by
  unfold atomMeas
  rw [integral_finsetSum_measure (fun i _ => by
    have _ : IsFiniteMeasure (ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
      ⟨by simp [Measure.smul_apply, ENNReal.ofReal_lt_top]⟩
    refine (integrable_const (|(x i) ^ r|)).mono' (continuous_pow r).aestronglyMeasurable ?_
    rw [ae_iff, Measure.smul_apply, smul_eq_mul]
    have h0 : Measure.dirac (x i) {t : ℝ | ¬‖t ^ r‖ ≤ |(x i) ^ r|} = 0 := by
      have hm : MeasurableSet {t : ℝ | ¬‖t ^ r‖ ≤ |(x i) ^ r|} :=
        (measurableSet_le (continuous_pow r).norm.measurable measurable_const).compl
      rw [Measure.dirac_apply' _ hm]; simp [Real.norm_eq_abs]
    rw [h0, mul_zero])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), integral_dirac, smul_eq_mul]

private lemma mergingClass_isCompactJointMeasure (S : MinimaxSetup) {K : ℕ} {sMin sMax b : ℝ}
    {hb : 0 < b} {ρ : Measure (ℝ × Vec3)} (hρ : ρ ∈ MergingClass S K sMin sMax b hb) :
    IsCompactJointMeasure S.lamMin S.lamMax S.V ρ := by
  rcases hρ with ⟨k, _, lam, vel, rfl, hspec, _, _⟩
  refine ⟨?_, ?_⟩
  · refine ⟨?_⟩
    unfold finiteMixture
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun j _ => by
      have _ := hspec.isFinite j
      exact measure_lt_top _ _
  · unfold finiteMixture
    rw [Measure.finsetSum_apply, Finset.sum_eq_zero_iff]
    intro j _
    have _ := hspec.isFinite j
    have hsub : (Set.Icc S.lamMin S.lamMax ×ˢ Metric.closedBall (0 : Vec3) S.V)ᶜ ⊆
        ({lam j}ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.closedBall (0 : Vec3) S.V)ᶜ) := by
      rintro ⟨l, v⟩ hlv
      by_cases hl : l = lam j
      · subst hl
        refine Or.inr ⟨trivial, fun hv => hlv ⟨hspec.mem_Icc j, hv⟩⟩
      · exact Or.inl ⟨hl, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
    · rw [Measure.prod_prod, hspec.support_vel j, mul_zero]

private lemma finiteMixture_map_fst {k : ℕ} (lam : Fin k → ℝ) (vel : Fin k → Measure Vec3)
    (hfin : ∀ j, IsFiniteMeasure (vel j)) :
    (finiteMixture lam vel).map Prod.fst = ∑ j : Fin k, (vel j Set.univ) • Measure.dirac (lam j) := by
  ext s hs
  unfold finiteMixture
  rw [Measure.map_apply measurable_fst hs, Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have _ := hfin j
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Vec3) := by ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod, Measure.smul_apply, smul_eq_mul, mul_comm]

/-- Theorem 7 upper bound: finite `δ₀`-net minimum-distance estimator achieving
`O(min(1, (n^{-1/2} b^{-2K})^{1/(2K-1)}))` expected 1-Wasserstein error over `MergingClass`. -/
private lemma thm7_upper_bound
    (S : MinimaxSetup) (K : ℕ) (sMin sMax : ℝ)
    (hK : 1 ≤ K) (hsMin : 0 < sMin) (hs : sMin < sMax) :
    ∃ C_up : ℝ, 0 < C_up ∧
      ∀ (n b : ℝ) (_hn : 0 < n) (hb : 0 < b) (_hb_le : b ≤ S.b0),
        ∃ MBarHat : PPPConfig → Measure ℝ,
          (∀ ω, IsProbabilityMeasure (MBarHat ω) ∧
            MBarHat ω (Set.Icc S.lamMin S.lamMax)ᶜ = 0) ∧
          (∀ μ : Measure ℝ, Measurable (fun ω => wasserstein1 (MBarHat ω) μ)) ∧
          ∀ ρ ∈ MergingClass S K sMin sMax b hb, ∀ B ∈ S.bg.carrier,
            let rate := min 1 ((n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) ^
              ((1 : ℝ) / (2 * (K : ℝ) - 1)))
            ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρ))
              ∂(poissonObsMeasure S b hb n ρ B) ≤ ENNReal.ofReal (C_up * rate) := by
  classical
  have hsMax : 0 < sMax := lt_trans hsMin hs
  rcases wasserstein1_normalized_le_of_moment_diff K hK S.lamMin S.lamMax sMin sMax
    S.hlamMin S.hlam hsMin hs with ⟨C_stab, hCstab_pos, hCstab⟩
  rcases momentHat_rate S K sMax hK hsMax with ⟨C_mom, hCmom_pos, hCmom⟩
  let C_up : ℝ := C_stab * (1 + 2 * (K : ℝ) + 2 * C_mom)
  have hCup_pos : 0 < C_up := by dsimp only [C_up]; positivity
  refine ⟨C_up, hCup_pos, fun n b hn hb hb_le => ?_⟩
  let δ0 : ℝ := n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹
  have hδ0_pos : 0 < δ0 := by dsimp only [δ0]; positivity
  let α : ℝ := (1 : ℝ) / (2 * (K : ℝ) - 1)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hα_pos : 0 < α := by
    have hden : (0 : ℝ) < 2 * (K : ℝ) - 1 := by linarith
    dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by dsimp only [α]; exact div_le_one_of_le₀ (by linarith) (by linarith)
  -- Compact parameter set Θ ⊆ (Fin K → ℝ) × (Fin K → ℝ)
  let Θ : Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
    { p | (∀ i, p.1 i ∈ Set.Icc S.lamMin S.lamMax) ∧
          (∀ i, 0 ≤ p.2 i) ∧ (∑ i : Fin K, p.2 i) ∈ Set.Icc sMin sMax }
  have hΘ_compact : IsCompact Θ := by
    let Box : Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
      (Set.pi Set.univ fun _ : Fin K => Set.Icc S.lamMin S.lamMax) ×ˢ
      (Set.pi Set.univ fun _ : Fin K => Set.Icc (0 : ℝ) sMax)
    have hBox : IsCompact Box :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hsub : Θ ⊆ Box := by
      rintro ⟨x, w⟩ ⟨hx, hw0, hws⟩
      refine ⟨fun i _ => hx i, fun i _ => ⟨hw0 i, ?_⟩⟩
      exact le_trans (Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)) hws.2
    have hclosed : IsClosed Θ := by
      have h1 : IsClosed (⋂ i : Fin K, (fun p : (Fin K → ℝ) × (Fin K → ℝ) => p.1 i) ⁻¹' Set.Icc S.lamMin S.lamMax) :=
        isClosed_iInter fun i =>
          isClosed_Icc.preimage ((continuous_apply i).comp continuous_fst : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) => p.1 i)
      have h2 : IsClosed (⋂ i : Fin K, {p : (Fin K → ℝ) × (Fin K → ℝ) | 0 ≤ p.2 i}) :=
        isClosed_iInter fun i =>
          isClosed_le continuous_const ((continuous_apply i).comp continuous_snd : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) => p.2 i)
      have h3 : IsClosed {p : (Fin K → ℝ) × (Fin K → ℝ) | (∑ i : Fin K, p.2 i) ∈ Set.Icc sMin sMax} :=
        isClosed_Icc.preimage (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd)
      have hΘ_eq : Θ =
          ((⋂ i : Fin K, (fun p : (Fin K → ℝ) × (Fin K → ℝ) => p.1 i) ⁻¹' Set.Icc S.lamMin S.lamMax) ∩
           (⋂ i : Fin K, {p : (Fin K → ℝ) × (Fin K → ℝ) | 0 ≤ p.2 i})) ∩
          {p : (Fin K → ℝ) × (Fin K → ℝ) | (∑ i : Fin K, p.2 i) ∈ Set.Icc sMin sMax} := by
        ext p
        simp only [Θ, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, and_assoc]
      rw [hΘ_eq]
      exact (h1.inter h2).inter h3
    exact hBox.of_isClosed_subset hclosed hsub
  let θ0 : (Fin K → ℝ) × (Fin K → ℝ) :=
    (fun _ => S.lamMin, fun i => if i.1 = 0 then sMin else 0)
  have hθ0_mem : θ0 ∈ Θ := by
    refine ⟨fun _ => ⟨le_rfl, S.hlam.le⟩, fun i => by dsimp only [θ0]; split_ifs <;> linarith, ?_⟩
    have hsum : ∑ i : Fin K, (if i.1 = 0 then sMin else 0) = sMin := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin K)]
      · simp
      · intro i _ hi
        have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [θ0]; rw [hsum]; exact ⟨le_rfl, hs.le⟩
  -- Continuous moment map Φ : Θ → (Fin (2*K) → ℝ)
  let Φ : (Fin K → ℝ) × (Fin K → ℝ) → Fin (2 * K) → ℝ :=
    fun p r => ∑ i : Fin K, p.2 i * (p.1 i) ^ (r.1 + 1)
  have hΦ_cont : ∀ r : Fin (2 * K), Continuous (fun p => Φ p r) := fun r =>
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).mul
        (((continuous_apply i).comp continuous_fst).pow (r.1 + 1))
  -- Finite δ0-net G ⊆ Θ by compactness
  let U : ((Fin K → ℝ) × (Fin K → ℝ)) → Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
    fun θ => ⋂ r : Fin (2 * K), { p | |Φ p r - Φ θ r| < δ0 }
  have hU_open : ∀ θ, IsOpen (U θ) := fun θ =>
    isOpen_iInter_of_finite fun r =>
      isOpen_lt ((hΦ_cont r).sub continuous_const).abs continuous_const
  have hcover : Θ ⊆ ⋃ θ ∈ Θ, U θ := fun θ hθ =>
    Set.mem_biUnion hθ (Set.mem_iInter.mpr fun r => by simp [hδ0_pos])
  rcases hΘ_compact.elim_finite_subcover_image (fun θ _ => hU_open θ) hcover with
    ⟨G0, hG0_sub, hG0_fin, hG0_cov⟩
  let G : Finset ((Fin K → ℝ) × (Fin K → ℝ)) := insert θ0 hG0_fin.toFinset
  have hG_ne : 0 < G.card := Finset.card_pos.mpr ⟨θ0, Finset.mem_insert_self _ _⟩
  have hG_mem : ∀ g ∈ G, g ∈ Θ := fun g hg => by
    rcases Finset.mem_insert.mp hg with rfl | hg0
    · exact hθ0_mem
    · exact hG0_sub (hG0_fin.mem_toFinset.mp hg0)
  have hG_net : ∀ θ ∈ Θ, ∃ g ∈ G, ∀ r : Fin (2 * K), |Φ g r - Φ θ r| < δ0 := fun θ hθ => by
    rcases Set.mem_iUnion₂.mp (hG0_cov hθ) with ⟨g, hg0, hgU⟩
    refine ⟨g, Finset.mem_insert_of_mem (hG0_fin.mem_toFinset.mpr hg0), fun r => ?_⟩
    have hr := Set.mem_iInter.mp hgU r
    simpa [abs_sub_comm] using hr
  -- Enumerate G as gSeq : Fin G.card → (Fin K → ℝ) × (Fin K → ℝ)
  let eG := G.equivFin
  let gSeq : Fin G.card → (Fin K → ℝ) × (Fin K → ℝ) := fun j => (eG.symm j).1
  have hgSeq_mem : ∀ j : Fin G.card, gSeq j ∈ Θ := fun j => hG_mem _ (eG.symm j).2
  -- Define score(j, ω) = ∑ r : Fin (2*K), |Φ (gSeq j) r - momentHat S b hb n (r.1 + 1) ω|
  let score : Fin G.card → PPPConfig → ℝ := fun j ω =>
    ∑ r : Fin (2 * K), |Φ (gSeq j) r - momentHat S b hb n (r.1 + 1) ω|
  have hscore_meas : ∀ j : Fin G.card, Measurable (score j) := fun j =>
    Finset.measurable_sum Finset.univ fun r _ =>
      (measurable_const.sub (measurable_momentHat S b hb n (Nat.succ_pos r.1))).abs
  let jHat : PPPConfig → Fin G.card := fun ω => argminFin hG_ne (fun j => score j ω)
  have hjHat_meas : Measurable jHat := measurable_argminFin hG_ne score hscore_meas
  let normG : Fin G.card → Measure ℝ := fun j =>
    let M := atomMeas (gSeq j).1 (gSeq j).2
    (M Set.univ)⁻¹ • M
  let MBarHat : PPPConfig → Measure ℝ := fun ω => normG (jHat ω)
  -- Verify probability & support properties of normG j
  have hnormG_props : ∀ j : Fin G.card,
      IsProbabilityMeasure (normG j) ∧ normG j (Set.Icc S.lamMin S.lamMax)ᶜ = 0 := by
    intro j
    have hmem := hgSeq_mem j
    let M := atomMeas (gSeq j).1 (gSeq j).2
    have _ : IsFiniteMeasure M := atomMeas_isFinite _ _
    have hM_tot : (M Set.univ).toReal = ∑ i : Fin K, (gSeq j).2 i := atomMeas_univ_toReal _ _ hmem.2.1
    have hM_pos : 0 < (M Set.univ).toReal := by rw [hM_tot]; exact lt_of_lt_of_le hsMin hmem.2.2.1
    have hM_ne0 : M Set.univ ≠ 0 := fun h0 => by rw [h0, ENNReal.toReal_zero] at hM_pos; exact lt_irrefl 0 hM_pos
    refine ⟨⟨?_⟩, ?_⟩
    · simp only [normG, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hM_ne0 (measure_ne_top _ _)
    · simp only [normG, Measure.smul_apply, smul_eq_mul]
      have hsub : (Set.Icc S.lamMin S.lamMax)ᶜ ⊆ (Finset.image (gSeq j).1 Finset.univ : Set ℝ)ᶜ :=
        Set.compl_subset_compl.mpr fun x hx => by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
          exact hmem.1 i
      rw [measure_mono_null hsub (atomMeas_support_image _ _), mul_zero]
  refine ⟨MBarHat, fun ω => hnormG_props (jHat ω), fun μ => ?_, fun ρ hρ B hB => ?_⟩
  · -- Measurability of ω ↦ wasserstein1 (MBarHat ω) μ
    exact (measurable_of_countable (fun j : Fin G.card => wasserstein1 (normG j) μ)).comp hjHat_meas
  · -- Risk bound for ρ ∈ MergingClass S K sMin sMax b hb
    rcases hρ with ⟨k, hk, lam, vel, hρ_eq, hspec, hρ_tot, hvis⟩
    have hρ_mem : ρ ∈ MergingClass S K sMin sMax b hb :=
      ⟨k, hk, lam, vel, hρ_eq, hspec, hρ_tot, hvis⟩
    have hρ_comp := mergingClass_isCompactJointMeasure S hρ_mem
    have _ : IsFiniteMeasure ρ := hρ_comp.isFinite
    have _ : IsFiniteMeasure (poissonIntensity S b hb n ρ B) :=
      poissonIntensity_isFinite S hb hb_le hn hρ_comp hB
    have hP_univ : poissonObsMeasure S b hb n ρ B Set.univ = 1 :=
      poissonLaw_univ (poissonIntensity S b hb n ρ B)
    -- Embed ρ.map Prod.fst into Θ
    let xTrue : Fin K → ℝ := fun i => if hi : i.1 < k then lam ⟨i.1, hi⟩ else S.lamMin
    let wTrue : Fin K → ℝ := fun i => if hi : i.1 < k then (vel ⟨i.1, hi⟩ Set.univ).toReal else 0
    have hwTrue_nn : ∀ i, 0 ≤ wTrue i := fun i => by
      dsimp only [wTrue]; split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    have hmap_eq : ρ.map Prod.fst = atomMeas xTrue wTrue := by
      rw [hρ_eq, finiteMixture_map_fst lam vel hspec.isFinite]
      unfold atomMeas
      have hsplit : ∑ i : Fin K, ENNReal.ofReal (wTrue i) • Measure.dirac (xTrue i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.1 < k),
            ENNReal.ofReal (wTrue i) • Measure.dirac (xTrue i) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        have hnot : ¬(i.1 < k) := by simpa using hi
        simp [wTrue, hnot]
      rw [hsplit]
      symm
      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (congrArg (fun q : Fin k => q.1) hab))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun i hi => ?_)
      have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
      have _ := hspec.isFinite ⟨i.1, hlt⟩
      simp only [xTrue, wTrue, dite_eq_left hlt, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hθTrue_mem : (xTrue, wTrue) ∈ Θ := by
      refine ⟨fun i => by dsimp only [xTrue]; split_ifs with hi; exact hspec.mem_Icc _; exact ⟨le_rfl, S.hlam.le⟩,
        hwTrue_nn, ?_⟩
      have htot_eq : ∑ i : Fin K, wTrue i = (ρ Set.univ).toReal := by
        rw [← atomMeas_univ_toReal xTrue wTrue hwTrue_nn, ← hmap_eq,
          Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
      rw [htot_eq]; exact hρ_tot
    have hnorm_eq : normalizedMarginal ρ = ((atomMeas xTrue wTrue) Set.univ)⁻¹ • atomMeas xTrue wTrue := by
      unfold normalizedMarginal
      rw [hmap_eq]
      congr 2
      rw [← hmap_eq, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
    have hmom_true : ∀ r : Fin (2 * K), Φ (xTrue, wTrue) r = ∫ p : ℝ × Vec3, p.1 ^ (r.1 + 1) ∂ρ := fun r => by
      have h1 : ∫ p : ℝ × Vec3, p.1 ^ (r.1 + 1) ∂ρ = ∫ t : ℝ, t ^ (r.1 + 1) ∂(ρ.map Prod.fst) := by
        rw [integral_map measurable_fst.aemeasurable (continuous_pow (r.1 + 1)).aestronglyMeasurable]
      rw [h1, hmap_eq, atomMeas_integral_pow xTrue wTrue hwTrue_nn (r.1 + 1)]
    -- Pick nearest net point g* ∈ G to (xTrue, wTrue)
    rcases hG_net (xTrue, wTrue) hθTrue_mem with ⟨gStar, hgStar_G, hgStar_close⟩
    let jStar : Fin G.card := eG ⟨gStar, hgStar_G⟩
    have hgSeq_star : gSeq jStar = gStar := by simp [gSeq, jStar]
    -- Pointwise W₁ bound in terms of err ω = ∑ k ∈ Icc 1 (2K), |momentHat k ω - ∫ p.1^k ∂ρ|
    let err : PPPConfig → ℝ := fun ω =>
      ∑ r ∈ Finset.Icc 1 (2 * K), |momentHat S b hb n r ω - ∫ p : ℝ × Vec3, p.1 ^ r ∂ρ|
    have herr_nn : ∀ ω, 0 ≤ err ω := fun ω => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have herr_fin : ∀ ω, (∑ r : Fin (2 * K), |Φ (xTrue, wTrue) r - momentHat S b hb n (r.1 + 1) ω|) = err ω := by
      intro ω
      dsimp only [err]
      refine Finset.sum_bij (fun r _ => r.1 + 1)
        (fun r _ => Finset.mem_Icc.mpr ⟨Nat.succ_pos r.1, by omega⟩)
        (fun a _ b _ hab => Fin.ext (by omega))
        (fun k hk => ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
          Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1⟩)
        (fun r _ => by rw [hmom_true r, abs_sub_comm])
    have hpt_W1 : ∀ ω : PPPConfig,
        wasserstein1 (MBarHat ω) (normalizedMarginal ρ) ≤
          C_stab * min 1 (((2 * (K : ℝ)) * δ0 + 2 * err ω) ^ α) := by
      intro ω
      let j := jHat ω
      have hj_mem := hgSeq_mem j
      have hsc_le : score j ω ≤ score jStar ω := argminFin_le hG_ne (fun i => score i ω) jStar
      have hsc_star : score jStar ω ≤ (2 * (K : ℝ)) * δ0 + err ω := by
        dsimp only [score]
        rw [hgSeq_star, ← herr_fin ω]
        calc ∑ r : Fin (2 * K), |Φ gStar r - momentHat S b hb n (r.1 + 1) ω|
            ≤ ∑ r : Fin (2 * K), (|Φ gStar r - Φ (xTrue, wTrue) r| +
                |Φ (xTrue, wTrue) r - momentHat S b hb n (r.1 + 1) ω|) :=
              Finset.sum_le_sum fun r _ => by
                have := abs_add_le (Φ gStar r - Φ (xTrue, wTrue) r)
                  (Φ (xTrue, wTrue) r - momentHat S b hb n (r.1 + 1) ω)
                simpa [sub_add_sub_cancel] using this
          _ = (∑ r : Fin (2 * K), |Φ gStar r - Φ (xTrue, wTrue) r|) +
              ∑ r : Fin (2 * K), |Φ (xTrue, wTrue) r - momentHat S b hb n (r.1 + 1) ω| :=
              Finset.sum_add_distrib
          _ ≤ (∑ _r : Fin (2 * K), δ0) +
              ∑ r : Fin (2 * K), |Φ (xTrue, wTrue) r - momentHat S b hb n (r.1 + 1) ω| :=
              add_le_add (Finset.sum_le_sum fun r _ => (hgStar_close r).le) le_rfl
          _ = (2 * (K : ℝ)) * δ0 +
              ∑ r : Fin (2 * K), |Φ (xTrue, wTrue) r - momentHat S b hb n (r.1 + 1) ω| := by
              simp [Nat.cast_mul]
      have hmom_diff : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * K →
          |∫ t, t ^ r ∂(atomMeas (gSeq j).1 (gSeq j).2) - ∫ t, t ^ r ∂(atomMeas xTrue wTrue)| ≤
            (2 * (K : ℝ)) * δ0 + 2 * err ω := by
        intro r hr1 hr2
        rw [atomMeas_integral_pow _ _ hj_mem.2.1 r, atomMeas_integral_pow _ _ hwTrue_nn r]
        let idx : Fin (2 * K) := ⟨r - 1, by omega⟩
        have hr_eq : idx.1 + 1 = r := by dsimp only [idx]; omega
        have h1 : |Φ (gSeq j) idx - Φ (xTrue, wTrue) idx| ≤
            |Φ (gSeq j) idx - momentHat S b hb n (idx.1 + 1) ω| +
            |Φ (xTrue, wTrue) idx - momentHat S b hb n (idx.1 + 1) ω| := by
          have := abs_add_le (Φ (gSeq j) idx - momentHat S b hb n (idx.1 + 1) ω)
            (momentHat S b hb n (idx.1 + 1) ω - Φ (xTrue, wTrue) idx)
          rw [sub_add_sub_cancel, abs_sub_comm (momentHat S b hb n (idx.1 + 1) ω)] at this
          exact this
        have h2 : |Φ (gSeq j) idx - momentHat S b hb n (idx.1 + 1) ω| ≤ score j ω :=
          Finset.single_le_sum (f := fun q : Fin (2 * K) => |Φ (gSeq j) q - momentHat S b hb n (q.1 + 1) ω|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ idx)
        have h3 : |Φ (xTrue, wTrue) idx - momentHat S b hb n (idx.1 + 1) ω| ≤ err ω := by
          rw [← herr_fin ω]
          exact Finset.single_le_sum (f := fun q : Fin (2 * K) => |Φ (xTrue, wTrue) q - momentHat S b hb n (q.1 + 1) ω|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ idx)
        have hΦ_eq1 : Φ (gSeq j) idx = ∑ i : Fin K, (gSeq j).2 i * (gSeq j).1 i ^ r := by
          dsimp only [Φ]; simp_rw [hr_eq]
        have hΦ_eq2 : Φ (xTrue, wTrue) idx = ∑ i : Fin K, wTrue i * xTrue i ^ r := by
          dsimp only [Φ]; simp_rw [hr_eq]
        rw [← hΦ_eq1, ← hΦ_eq2]
        linarith
      have _ : IsFiniteMeasure (atomMeas (gSeq j).1 (gSeq j).2) := atomMeas_isFinite _ _
      have _ : IsFiniteMeasure (atomMeas xTrue wTrue) := atomMeas_isFinite _ _
      rw [hnorm_eq]
      exact hCstab (atomMeas (gSeq j).1 (gSeq j).2) (atomMeas xTrue wTrue)
        (Finset.image (gSeq j).1 Finset.univ) (Finset.image xTrue Finset.univ)
        (le_trans Finset.card_image_le (by simp)) (le_trans Finset.card_image_le (by simp))
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hj_mem.1 i)
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hθTrue_mem.1 i)
        (atomMeas_support_image _ _) (atomMeas_support_image _ _)
        (by rw [atomMeas_univ_toReal _ _ hj_mem.2.1]; exact hj_mem.2.2)
        (by rw [atomMeas_univ_toReal _ _ hwTrue_nn]; exact hθTrue_mem.2.2)
        ((2 * (K : ℝ)) * δ0 + 2 * err ω) (by positivity) hmom_diff
    -- Integrate over poissonObsMeasure: min of bound 1 (C_stab * 1) and tangent bound (C_up * δ0^α)
    dsimp only
    by_cases hrate : 1 ≤ δ0 ^ α
    · rw [min_eq_left hrate, mul_one]
      calc ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρ))
              ∂(poissonObsMeasure S b hb n ρ B)
          ≤ ∫⁻ _ω, ENNReal.ofReal C_up ∂(poissonObsMeasure S b hb n ρ B) := by
            refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
            have h1 := le_trans (hpt_W1 ω) (mul_le_mul_of_nonneg_left (min_le_left _ _) hCstab_pos.le)
            have hC_ge : C_stab ≤ C_up := by
              dsimp only [C_up]
              have hnn : 0 ≤ 2 * (K : ℝ) + 2 * C_mom := by positivity
              nlinarith
            linarith
        _ = ENNReal.ofReal C_up := by rw [lintegral_const, hP_univ, mul_one]
    · push Not at hrate
      rw [min_eq_right hrate.le]
      have herr_int := (hCmom n b hn hb hb_le ρ B hρ_comp hρ_tot.2 hvis hB).2
      have hpt_tan : ∀ ω : PPPConfig,
          ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρ)) ≤
            ENNReal.ofReal (C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α) +
            ENNReal.ofReal (2 * C_stab * δ0 ^ (α - 1)) * ENNReal.ofReal (err ω) := by
        intro ω
        have h1 : wasserstein1 (MBarHat ω) (normalizedMarginal ρ) ≤
            C_stab * ((2 * (K : ℝ)) * δ0 + 2 * err ω) ^ α :=
          le_trans (hpt_W1 ω) (mul_le_mul_of_nonneg_left (min_le_right _ _) hCstab_pos.le)
        have h2 := rpow_le_tangent hα_pos hα_le1 (by positivity : 0 ≤ (2 * (K : ℝ)) * δ0 + 2 * err ω) hδ0_pos
        have hpow_mul : δ0 ^ (α - 1) * δ0 = δ0 ^ α := by
          rw [Real.rpow_sub hδ0_pos, Real.rpow_one, div_mul_cancel₀ _ hδ0_pos.ne']
        have h3 : C_stab * ((2 * (K : ℝ)) * δ0 + 2 * err ω) ^ α ≤
            C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α + (2 * C_stab * δ0 ^ (α - 1)) * err ω := by
          calc C_stab * ((2 * (K : ℝ)) * δ0 + 2 * err ω) ^ α
              ≤ C_stab * (δ0 ^ α + δ0 ^ (α - 1) * ((2 * (K : ℝ)) * δ0 + 2 * err ω)) :=
                mul_le_mul_of_nonneg_left h2 hCstab_pos.le
            _ = C_stab * (δ0 ^ α + (2 * (K : ℝ)) * (δ0 ^ (α - 1) * δ0) + 2 * δ0 ^ (α - 1) * err ω) := by ring
            _ = C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α + (2 * C_stab * δ0 ^ (α - 1)) * err ω := by
                rw [hpow_mul]; ring
        have hcoeff_nn : 0 ≤ 2 * C_stab * δ0 ^ (α - 1) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg hδ0_pos.le _)
        have hconst_nn : 0 ≤ C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α :=
          mul_nonneg (by positivity) (Real.rpow_nonneg hδ0_pos.le _)
        calc ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρ))
            ≤ ENNReal.ofReal (C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α + (2 * C_stab * δ0 ^ (α - 1)) * err ω) :=
              ENNReal.ofReal_le_ofReal (le_trans h1 h3)
          _ = ENNReal.ofReal (C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α) +
              ENNReal.ofReal ((2 * C_stab * δ0 ^ (α - 1)) * err ω) :=
              ENNReal.ofReal_add hconst_nn (mul_nonneg hcoeff_nn (herr_nn ω))
          _ = ENNReal.ofReal (C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α) +
              ENNReal.ofReal (2 * C_stab * δ0 ^ (α - 1)) * ENNReal.ofReal (err ω) := by
              rw [ENNReal.ofReal_mul hcoeff_nn]
      have herr_meas : Measurable (fun ω => ENNReal.ofReal (err ω)) :=
        ENNReal.measurable_ofReal.comp
          (Finset.measurable_sum _ fun r hr =>
            ((measurable_momentHat S b hb n (Finset.mem_Icc.mp hr).1).sub measurable_const).abs)
      have herr_int' : ∫⁻ ω, ENNReal.ofReal (err ω) ∂(poissonObsMeasure S b hb n ρ B) ≤
          ENNReal.ofReal (C_mom * δ0) := by
        simpa only [err, δ0, mul_assoc] using herr_int
      calc ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρ))
              ∂(poissonObsMeasure S b hb n ρ B)
          ≤ ∫⁻ ω, (ENNReal.ofReal (C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α) +
              ENNReal.ofReal (2 * C_stab * δ0 ^ (α - 1)) * ENNReal.ofReal (err ω))
              ∂(poissonObsMeasure S b hb n ρ B) := lintegral_mono hpt_tan
        _ = ENNReal.ofReal (C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α) +
              ENNReal.ofReal (2 * C_stab * δ0 ^ (α - 1)) *
                ∫⁻ ω, ENNReal.ofReal (err ω) ∂(poissonObsMeasure S b hb n ρ B) := by
            rw [lintegral_add_left measurable_const, lintegral_const, hP_univ, mul_one,
              lintegral_const_mul _ herr_meas]
        _ ≤ ENNReal.ofReal (C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α) +
              ENNReal.ofReal (2 * C_stab * δ0 ^ (α - 1)) * ENNReal.ofReal (C_mom * δ0) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left herr_int' zero_le)
        _ = ENNReal.ofReal (C_up * δ0 ^ α) := by
            have hcoeff_nn : 0 ≤ 2 * C_stab * δ0 ^ (α - 1) :=
              mul_nonneg (by positivity) (Real.rpow_nonneg hδ0_pos.le _)
            have hconst_nn : 0 ≤ C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α :=
              mul_nonneg (by positivity) (Real.rpow_nonneg hδ0_pos.le _)
            rw [← ENNReal.ofReal_mul hcoeff_nn, ← ENNReal.ofReal_add hconst_nn (by positivity)]
            congr 1
            have hpow_mul : δ0 ^ (α - 1) * δ0 = δ0 ^ α := by
              rw [Real.rpow_sub hδ0_pos, Real.rpow_one, div_mul_cancel₀ _ hδ0_pos.ne']
            dsimp only [C_up]
            calc C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α + 2 * C_stab * δ0 ^ (α - 1) * (C_mom * δ0)
                = C_stab * (1 + 2 * (K : ℝ)) * δ0 ^ α + 2 * C_stab * C_mom * (δ0 ^ (α - 1) * δ0) := by ring
              _ = C_stab * (1 + 2 * (K : ℝ) + 2 * C_mom) * δ0 ^ α := by rw [hpow_mul]; ring

end MergingUpperBound

/-! ## Part 3: Equispaced `2K`-Node Merging Lower Bound via Theorem 5 & Hellinger Le Cam -/

section MergingLowerBound

/-- Equispaced nodes `X 0 = 0`, `X (i + 1) = x0 + i * ε` (`0 ≤ i < m`). -/
private def equispacedNodes (m : ℕ) (x0 ε : ℝ) : Fin (m + 1) → ℝ :=
  fun l => if l.1 = 0 then 0 else x0 + ((l.1 - 1 : ℕ) : ℝ) * ε

/-- Exact denominator formula for `|confluentWeight (equispacedNodes m x0 ε) j|`. -/
private lemma equispaced_confluentWeight_abs {m : ℕ} (_hm : 1 ≤ m) {x0 ε : ℝ} (hx0 : 0 < x0) (hε : 0 < ε)
    (j : Fin (m + 1)) (hj : j ≠ 0) :
    |confluentWeight (equispacedNodes m x0 ε) j| =
      (equispacedNodes m x0 ε j * (Nat.factorial (j.1 - 1) : ℝ) * (Nat.factorial (m - j.1) : ℝ) * ε ^ (m - 1))⁻¹ := by
  let X := equispacedNodes m x0 ε
  have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr (fun h0 => hj (Fin.ext h0))
  let i : ℕ := j.1 - 1
  have hi_lt : i < m := by omega
  have hXj_pos : 0 < X j := by
    have hne : j.1 ≠ 0 := by omega
    simp only [X, equispacedNodes, ite_eq_right hne]; positivity
  change |confluentWeight X j| = _
  unfold confluentWeight
  rw [abs_inv, Finset.abs_prod]
  congr 1
  have h0mem : (0 : Fin (m + 1)) ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ 0⟩
  rw [← Finset.mul_prod_erase _ _ h0mem]
  have hX0 : |X j - X 0| = X j := by
    have : X 0 = 0 := by simp [X, equispacedNodes]
    rw [this, sub_zero, abs_of_pos hXj_pos]
  rw [hX0]
  let S := (Finset.univ.erase j).erase (0 : Fin (m + 1))
  let S_L := S.filter (fun l : Fin (m + 1) => l < j)
  let S_R := S.filter (fun l : Fin (m + 1) => j < l)
  have hS_part : S = S_L ∪ S_R := by
    ext l
    simp only [S, S_L, S_R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hl0, hlj⟩
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · exact Or.inl ⟨⟨hl0, hlj⟩, hlt⟩
      · exact Or.inr ⟨⟨hl0, hlj⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hS_disj : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]; intro l h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hprod_L : ∏ l ∈ S_L, |X j - X l| = (Nat.factorial i : ℝ) * ε ^ i := by
    have hbij : ∏ l ∈ S_L, |X j - X l| = ∏ k ∈ Finset.range i, (((k + 1 : ℕ) : ℝ) * ε) := by
      refine Finset.prod_bij (fun l hl => j.1 - l.1 - 1)
        (fun l hl => Finset.mem_range.mpr (by
          have hmem := Finset.mem_filter.mp hl
          have h0 : l.1 ≠ 0 := fun h => (Finset.mem_erase.mp hmem.1).1 (Fin.ext h)
          have hlt : l.1 < j.1 := hmem.2
          omega))
        (fun a ha b hb hab => by
          have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
          have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha'.1).1 (Fin.ext h)
          have hb0 : b.1 ≠ 0 := fun h => (Finset.mem_erase.mp hb'.1).1 (Fin.ext h)
          have hal : a.1 < j.1 := ha'.2; have hbl : b.1 < j.1 := hb'.2
          exact Fin.ext (by omega))
        (fun k hk => by
          have hk' := Finset.mem_range.mp hk
          refine ⟨⟨j.1 - k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,
            Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, ?_⟩, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · show j.1 - k - 1 < j.1; omega
          · dsimp; omega)
        (fun l hl => by
          have hmem := Finset.mem_filter.mp hl
          have hl0 : l.1 ≠ 0 := fun h => (Finset.mem_erase.mp hmem.1).1 (Fin.ext h)
          have hj0 : j.1 ≠ 0 := by omega
          have hlt : l.1 < j.1 := hmem.2
          simp only [X, equispacedNodes, ite_eq_right hj0, ite_eq_right hl0]
          have hsub_nat : ((j.1 - 1 : ℕ) : ℝ) - ((l.1 - 1 : ℕ) : ℝ) = ((j.1 - l.1 - 1 + 1 : ℕ) : ℝ) := by
            have h1 : j.1 - 1 = (l.1 - 1) + (j.1 - l.1 - 1 + 1) := by omega
            rw [h1]; push_cast; ring
          have heq : x0 + ((j.1 - 1 : ℕ) : ℝ) * ε - (x0 + ((l.1 - 1 : ℕ) : ℝ) * ε) =
              ((j.1 - l.1 - 1 + 1 : ℕ) : ℝ) * ε := by
            linear_combination ε * hsub_nat
          rw [heq, abs_of_pos (by positivity)])
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    clear hbij
    induction i with
    | zero => simp
    | succ k ihk => rw [Finset.prod_range_succ, ihk, Nat.factorial_succ, Nat.cast_mul, mul_comm]
  have hprod_R : ∏ l ∈ S_R, |X j - X l| = (Nat.factorial (m - j.1) : ℝ) * ε ^ (m - j.1) := by
    have hbij : ∏ l ∈ S_R, |X j - X l| = ∏ k ∈ Finset.range (m - j.1), (((k + 1 : ℕ) : ℝ) * ε) := by
      refine Finset.prod_bij (fun l hl => l.1 - j.1 - 1)
        (fun l hl => Finset.mem_range.mpr (by
          have hlt : j.1 < l.1 := (Finset.mem_filter.mp hl).2
          omega))
        (fun a ha b hb hab => by
          have ha' : j.1 < a.1 := (Finset.mem_filter.mp ha).2
          have hb' : j.1 < b.1 := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega))
        (fun k hk => by
          have hk' := Finset.mem_range.mp hk
          refine ⟨⟨j.1 + k + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,
            Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, ?_⟩, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · show j.1 < j.1 + k + 1; omega
          · dsimp; omega)
        (fun l hl => by
          have hlt : j.1 < l.1 := (Finset.mem_filter.mp hl).2
          have hl0 : l.1 ≠ 0 := by omega
          have hj0 : j.1 ≠ 0 := by omega
          simp only [X, equispacedNodes, ite_eq_right hj0, ite_eq_right hl0]
          have hsub_nat : ((l.1 - 1 : ℕ) : ℝ) - ((j.1 - 1 : ℕ) : ℝ) = ((l.1 - j.1 - 1 + 1 : ℕ) : ℝ) := by
            have h1 : l.1 - 1 = (j.1 - 1) + (l.1 - j.1 - 1 + 1) := by omega
            rw [h1]; push_cast; ring
          have heq : x0 + ((j.1 - 1 : ℕ) : ℝ) * ε - (x0 + ((l.1 - 1 : ℕ) : ℝ) * ε) =
              -(((l.1 - j.1 - 1 + 1 : ℕ) : ℝ) * ε) := by
            linear_combination -ε * hsub_nat
          rw [heq, abs_neg, abs_of_pos (by positivity)])
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    clear hbij
    generalize m - j.1 = q
    induction q with
    | zero => simp
    | succ k ihk => rw [Finset.prod_range_succ, ihk, Nat.factorial_succ, Nat.cast_mul, mul_comm]
  change X j * ∏ l ∈ S, |X j - X l| = _
  rw [hS_part, Finset.prod_union hS_disj, hprod_L, hprod_R]
  have hexp : i + (m - j.1) = m - 1 := by omega
  calc X j * (((Nat.factorial i : ℝ) * ε ^ i) * ((Nat.factorial (m - j.1) : ℝ) * ε ^ (m - j.1)))
      = X j * (Nat.factorial i : ℝ) * (Nat.factorial (m - j.1) : ℝ) * (ε ^ i * ε ^ (m - j.1)) := by ring
    _ = X j * (Nat.factorial i : ℝ) * (Nat.factorial (m - j.1) : ℝ) * ε ^ (m - 1) := by rw [← pow_add, hexp]

/-- Symmetry identity for even/odd inverse factorial sums when `m = 2 * K`. -/
private lemma even_odd_inv_factorial_sum_eq (K : ℕ) :
    (∑ k : Fin K, ((Nat.factorial (2 * k.1 + 1) : ℝ) * (Nat.factorial (2 * K - (2 * k.1 + 2)) : ℝ))⁻¹) =
    (∑ k : Fin K, ((Nat.factorial (2 * k.1) : ℝ) * (Nat.factorial (2 * K - (2 * k.1 + 1)) : ℝ))⁻¹) := by
  refine Finset.sum_bij (fun k _ => ⟨K - 1 - k.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
    (fun k _ => ⟨⟨K - 1 - k.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun k _ => ?_)
  have h1 : 2 * k.1 + 1 = 2 * K - (2 * (K - 1 - k.1) + 1) := by omega
  have h2 : 2 * K - (2 * k.1 + 2) = 2 * (K - 1 - k.1) := by omega
  dsimp only
  rw [← h1, ← h2, mul_comm]

/-- Both positive and negative total weights on equispaced `2K` nodes stay inside `[sMin, sMax]`
when `ε ≤ ((sMax - sMin)/2) * x0 / (((sMin + sMax)/2) * (2 * K))`. -/
private lemma equispaced_total_weights_mem_Icc
    (K : ℕ) (hK : 1 ≤ K) {x0 sMin sMax ε : ℝ} (hx0 : 0 < x0) (hsMin : 0 < sMin) (hs : sMin < sMax)
    (hε : 0 < ε)
    (hε_w : ε ≤ ((sMax - sMin) / 2) * x0 / (((sMin + sMax) / 2) * ((2 * K : ℕ) : ℝ))) :
    let m : ℕ := 2 * K
    let sStar : ℝ := (sMin + sMax) / 2
    let S_bin : ℝ := ∑ k : Fin K, ((Nat.factorial (2 * k.1) : ℝ) * (Nat.factorial (2 * K - (2 * k.1 + 1)) : ℝ))⁻¹
    let h : ℝ := (sStar * x0 / S_bin) * ε ^ (m - 1)
    (∑ i : Fin K, h * |confluentWeight (equispacedNodes m x0 ε) (evenPosIdx i)|) ∈ Set.Icc sMin sMax ∧
    (∑ i : Fin K, h * |confluentWeight (equispacedNodes m x0 ε) (oddNegIdx i)|) ∈ Set.Icc sMin sMax := by
  intro m sStar S_bin h
  let X := equispacedNodes m x0 ε
  let gap_s : ℝ := (sMax - sMin) / 2
  have hsStar_pos : 0 < sStar := by dsimp only [sStar]; linarith
  have hSbin_pos : 0 < S_bin :=
    Finset.sum_pos (fun k _ => by positivity) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let c0 : ℝ := sStar * x0 / S_bin
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; positivity
  refine ⟨?_, ?_⟩
  · have hterm : ∀ i : Fin K,
        h * |confluentWeight X (evenPosIdx i)| =
          c0 / (X (evenPosIdx i) * (Nat.factorial (2 * i.1 + 1) : ℝ) * (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ)) := by
      intro i
      have hne : evenPosIdx i ≠ 0 := fun heq => by have := congrArg Fin.val heq; simp [evenPosIdx] at this
      have hcw := equispaced_confluentWeight_abs (m := m) (by omega) hx0 hε (evenPosIdx i) hne
      change h * |confluentWeight (equispacedNodes m x0 ε) (evenPosIdx i)| = _
      rw [hcw]
      have hev1 : (evenPosIdx i).1 - 1 = 2 * i.1 + 1 := by simp [evenPosIdx]
      have hev2 : m - (evenPosIdx i).1 = 2 * K - (2 * i.1 + 2) := by simp [evenPosIdx, m]
      rw [hev1, hev2]
      have hXp : 0 < X (evenPosIdx i) := by
        have hne0 : (evenPosIdx i).1 ≠ 0 := by simp [evenPosIdx]
        simp only [X, equispacedNodes, ite_eq_right hne0]; positivity
      have hεp : ε ^ (m - 1) ≠ 0 := pow_ne_zero _ hε.ne'
      have hf1 : (Nat.factorial (2 * i.1 + 1) : ℝ) ≠ 0 := by positivity
      have hf2 : (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ) ≠ 0 := by positivity
      change (c0 * ε ^ (m - 1)) * (X (evenPosIdx i) * (Nat.factorial (2 * i.1 + 1) : ℝ) *
        (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ) * ε ^ (m - 1))⁻¹ = _
      field_simp [hεp, hXp.ne', hf1, hf2]
    change (∑ i : Fin K, h * |confluentWeight X (evenPosIdx i)|) ∈ Set.Icc sMin sMax
    simp_rw [hterm]
    have hsStar_eq : sStar = ∑ i : Fin K,
        c0 / (x0 * (Nat.factorial (2 * i.1 + 1) : ℝ) * (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ)) := by
      have hpull : (∑ i : Fin K, c0 / (x0 * (Nat.factorial (2 * i.1 + 1) : ℝ) *
            (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ))) =
          (c0 / x0) * ∑ i : Fin K, ((Nat.factorial (2 * i.1 + 1) : ℝ) * (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ))⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, even_odd_inv_factorial_sum_eq K]
      change sStar = (c0 / x0) * S_bin
      dsimp only [c0]; field_simp [hx0.ne', hSbin_pos.ne']
    have hdiff : |(∑ i : Fin K, c0 / (X (evenPosIdx i) * (Nat.factorial (2 * i.1 + 1) : ℝ) *
          (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ))) - sStar| ≤ gap_s := by
      conv_lhs => rw [hsStar_eq]
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin K, (c0 / (X (evenPosIdx i) * (Nat.factorial (2 * i.1 + 1) : ℝ) *
                (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ)) -
              c0 / (x0 * (Nat.factorial (2 * i.1 + 1) : ℝ) *
                (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ)))|
          ≤ ∑ i : Fin K, |c0 / (X (evenPosIdx i) * (Nat.factorial (2 * i.1 + 1) : ℝ) *
                (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ)) -
              c0 / (x0 * (Nat.factorial (2 * i.1 + 1) : ℝ) *
                (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin K, (c0 * (m : ℝ) * ε / x0 ^ 2) *
              ((Nat.factorial (2 * i.1 + 1) : ℝ) * (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ))⁻¹ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hX_val : X (evenPosIdx i) = x0 + ((2 * i.1 + 1 : ℕ) : ℝ) * ε := by
              have hne0 : (evenPosIdx i).1 ≠ 0 := by simp [evenPosIdx]
              have hsub : (evenPosIdx i).1 - 1 = 2 * i.1 + 1 := by simp [evenPosIdx]
              change (if (evenPosIdx i).1 = 0 then 0 else x0 + (((evenPosIdx i).1 - 1 : ℕ) : ℝ) * ε) = _
              rw [ite_eq_right hne0, hsub]
            have hX_ge : x0 ≤ X (evenPosIdx i) := by
              rw [hX_val]; linarith [show 0 ≤ ((2 * i.1 + 1 : ℕ) : ℝ) * ε by positivity]
            have hXp : 0 < X (evenPosIdx i) := lt_of_lt_of_le hx0 hX_ge
            have hf_pos : 0 < (Nat.factorial (2 * i.1 + 1) : ℝ) * (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ) := by positivity
            have hrew : c0 / (X (evenPosIdx i) * (Nat.factorial (2 * i.1 + 1) : ℝ) *
                  (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ)) -
                c0 / (x0 * (Nat.factorial (2 * i.1 + 1) : ℝ) *
                  (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ)) =
                -(c0 * (((2 * i.1 + 1 : ℕ) : ℝ) * ε) / (x0 * X (evenPosIdx i))) *
                  ((Nat.factorial (2 * i.1 + 1) : ℝ) * (Nat.factorial (2 * K - (2 * i.1 + 2)) : ℝ))⁻¹ := by
              rw [hX_val]
              have hXne : x0 + ((2 * i.1 + 1 : ℕ) : ℝ) * ε ≠ 0 := by rw [← hX_val]; exact hXp.ne'
              field_simp [hx0.ne', hXne, hf_pos.ne']; ring
            have hpos_num : 0 < c0 * (((2 * i.1 + 1 : ℕ) : ℝ) * ε) / (x0 * X (evenPosIdx i)) :=
              div_pos (mul_pos hc0_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hε)) (mul_pos hx0 hXp)
            rw [hrew, abs_mul, abs_neg, abs_of_pos hpos_num, abs_of_pos (inv_pos.mpr hf_pos)]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hf_pos.le)
            have hi_le : ((2 * i.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by dsimp only [m]; omega : 2 * i.1 + 1 ≤ m)
            have hden : x0 ^ 2 ≤ x0 * X (evenPosIdx i) := by rw [sq]; exact mul_le_mul_of_nonneg_left hX_ge hx0.le
            calc c0 * (((2 * i.1 + 1 : ℕ) : ℝ) * ε) / (x0 * X (evenPosIdx i))
                ≤ c0 * ((m : ℝ) * ε) / (x0 ^ 2) :=
                  div_le_div₀ (mul_nonneg hc0_pos.le (mul_nonneg hm_pos.le hε.le))
                    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi_le hε.le) hc0_pos.le)
                    (sq_pos_of_pos hx0) hden
              _ = c0 * (m : ℝ) * ε / x0 ^ 2 := by ring
        _ = (c0 * (m : ℝ) * ε / x0 ^ 2) * S_bin := by rw [← Finset.mul_sum, even_odd_inv_factorial_sum_eq K]
        _ = sStar * (m : ℝ) * ε / x0 := by
            have hcs : c0 * S_bin = sStar * x0 := by dsimp only [c0]; exact div_mul_cancel₀ _ hSbin_pos.ne'
            calc (c0 * (m : ℝ) * ε / x0 ^ 2) * S_bin
                = ((c0 * S_bin) * (m : ℝ) * ε) / (x0 * x0) := by rw [sq]; ring
              _ = ((sStar * x0) * (m : ℝ) * ε) / (x0 * x0) := by rw [hcs]
              _ = sStar * (m : ℝ) * ε / x0 := by field_simp [hx0.ne']
        _ ≤ sStar * (m : ℝ) * (gap_s * x0 / (sStar * (m : ℝ))) / x0 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε_w (by positivity)) hx0.le
        _ = gap_s := by field_simp [hx0.ne', hsStar_pos.ne', hm_pos.ne']
    have hab := abs_le.mp hdiff
    dsimp only [sStar, gap_s] at hab; exact ⟨by linarith, by linarith⟩
  · have hterm : ∀ i : Fin K,
        h * |confluentWeight X (oddNegIdx i)| =
          c0 / (X (oddNegIdx i) * (Nat.factorial (2 * i.1) : ℝ) * (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ)) := by
      intro i
      have hne : oddNegIdx i ≠ 0 := fun heq => by have := congrArg Fin.val heq; simp [oddNegIdx] at this
      have hcw := equispaced_confluentWeight_abs (m := m) (by omega) hx0 hε (oddNegIdx i) hne
      change h * |confluentWeight (equispacedNodes m x0 ε) (oddNegIdx i)| = _
      rw [hcw]
      have hod1 : (oddNegIdx i).1 - 1 = 2 * i.1 := by simp [oddNegIdx]
      have hod2 : m - (oddNegIdx i).1 = 2 * K - (2 * i.1 + 1) := by simp [oddNegIdx, m]
      rw [hod1, hod2]
      have hXn : 0 < X (oddNegIdx i) := by
        have hne0 : (oddNegIdx i).1 ≠ 0 := by simp [oddNegIdx]
        simp only [X, equispacedNodes, ite_eq_right hne0]; positivity
      have hεp : ε ^ (m - 1) ≠ 0 := pow_ne_zero _ hε.ne'
      have hf1 : (Nat.factorial (2 * i.1) : ℝ) ≠ 0 := by positivity
      have hf2 : (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ) ≠ 0 := by positivity
      change (c0 * ε ^ (m - 1)) * (X (oddNegIdx i) * (Nat.factorial (2 * i.1) : ℝ) *
        (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ) * ε ^ (m - 1))⁻¹ = _
      field_simp [hεp, hXn.ne', hf1, hf2]
    change (∑ i : Fin K, h * |confluentWeight X (oddNegIdx i)|) ∈ Set.Icc sMin sMax
    simp_rw [hterm]
    have hsStar_eq : sStar = ∑ i : Fin K,
        c0 / (x0 * (Nat.factorial (2 * i.1) : ℝ) * (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ)) := by
      have hpull : (∑ i : Fin K, c0 / (x0 * (Nat.factorial (2 * i.1) : ℝ) *
            (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ))) = (c0 / x0) * S_bin := by
        dsimp only [S_bin]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull]; dsimp only [c0]; field_simp [hx0.ne', hSbin_pos.ne']
    have hdiff : |(∑ i : Fin K, c0 / (X (oddNegIdx i) * (Nat.factorial (2 * i.1) : ℝ) *
          (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ))) - sStar| ≤ gap_s := by
      conv_lhs => rw [hsStar_eq]
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin K, (c0 / (X (oddNegIdx i) * (Nat.factorial (2 * i.1) : ℝ) *
                (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ)) -
              c0 / (x0 * (Nat.factorial (2 * i.1) : ℝ) *
                (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ)))|
          ≤ ∑ i : Fin K, |c0 / (X (oddNegIdx i) * (Nat.factorial (2 * i.1) : ℝ) *
                (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ)) -
              c0 / (x0 * (Nat.factorial (2 * i.1) : ℝ) *
                (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin K, (c0 * (m : ℝ) * ε / x0 ^ 2) *
              ((Nat.factorial (2 * i.1) : ℝ) * (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ))⁻¹ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hX_val : X (oddNegIdx i) = x0 + ((2 * i.1 : ℕ) : ℝ) * ε := by
              have hne0 : (oddNegIdx i).1 ≠ 0 := by simp [oddNegIdx]
              have hsub : (oddNegIdx i).1 - 1 = 2 * i.1 := by simp [oddNegIdx]
              change (if (oddNegIdx i).1 = 0 then 0 else x0 + (((oddNegIdx i).1 - 1 : ℕ) : ℝ) * ε) = _
              rw [ite_eq_right hne0, hsub]
            have hX_ge : x0 ≤ X (oddNegIdx i) := by
              rw [hX_val]; linarith [show 0 ≤ ((2 * i.1 : ℕ) : ℝ) * ε by positivity]
            have hXn : 0 < X (oddNegIdx i) := lt_of_lt_of_le hx0 hX_ge
            have hf_pos : 0 < (Nat.factorial (2 * i.1) : ℝ) * (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ) := by positivity
            have hrew : c0 / (X (oddNegIdx i) * (Nat.factorial (2 * i.1) : ℝ) *
                  (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ)) -
                c0 / (x0 * (Nat.factorial (2 * i.1) : ℝ) *
                  (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ)) =
                -(c0 * (((2 * i.1 : ℕ) : ℝ) * ε) / (x0 * X (oddNegIdx i))) *
                  ((Nat.factorial (2 * i.1) : ℝ) * (Nat.factorial (2 * K - (2 * i.1 + 1)) : ℝ))⁻¹ := by
              rw [hX_val]
              have hXne : x0 + ((2 * i.1 : ℕ) : ℝ) * ε ≠ 0 := by rw [← hX_val]; exact hXn.ne'
              field_simp [hx0.ne', hXne, hf_pos.ne']; ring
            have hnn_num : 0 ≤ c0 * (((2 * i.1 : ℕ) : ℝ) * ε) / (x0 * X (oddNegIdx i)) :=
              div_nonneg (mul_nonneg hc0_pos.le (mul_nonneg (Nat.cast_nonneg _) hε.le)) (mul_pos hx0 hXn).le
            rw [hrew, abs_mul, abs_neg, abs_of_nonneg hnn_num, abs_of_pos (inv_pos.mpr hf_pos)]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hf_pos.le)
            have hi_le : ((2 * i.1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by dsimp only [m]; omega : 2 * i.1 ≤ m)
            have hden : x0 ^ 2 ≤ x0 * X (oddNegIdx i) := by rw [sq]; exact mul_le_mul_of_nonneg_left hX_ge hx0.le
            calc c0 * (((2 * i.1 : ℕ) : ℝ) * ε) / (x0 * X (oddNegIdx i))
                ≤ c0 * ((m : ℝ) * ε) / (x0 ^ 2) :=
                  div_le_div₀ (mul_nonneg hc0_pos.le (mul_nonneg hm_pos.le hε.le))
                    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi_le hε.le) hc0_pos.le)
                    (sq_pos_of_pos hx0) hden
              _ = c0 * (m : ℝ) * ε / x0 ^ 2 := by ring
        _ = (c0 * (m : ℝ) * ε / x0 ^ 2) * S_bin := by rw [← Finset.mul_sum]
        _ = sStar * (m : ℝ) * ε / x0 := by
            have hcs : c0 * S_bin = sStar * x0 := by dsimp only [c0]; exact div_mul_cancel₀ _ hSbin_pos.ne'
            calc (c0 * (m : ℝ) * ε / x0 ^ 2) * S_bin
                = ((c0 * S_bin) * (m : ℝ) * ε) / (x0 * x0) := by rw [sq]; ring
              _ = ((sStar * x0) * (m : ℝ) * ε) / (x0 * x0) := by rw [hcs]
              _ = sStar * (m : ℝ) * ε / x0 := by field_simp [hx0.ne']
        _ ≤ sStar * (m : ℝ) * (gap_s * x0 / (sStar * (m : ℝ))) / x0 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε_w (by positivity)) hx0.le
        _ = gap_s := by field_simp [hx0.ne', hsStar_pos.ne', hm_pos.ne']
    have hab := abs_le.mp hdiff
    dsimp only [sStar, gap_s] at hab; exact ⟨by linarith, by linarith⟩

/-- Second half of Theorem 7 lower bound: given the constructed Theorem 5 pair `(ρPos, BPos)`
and `(ρNeg, BNeg)` on equispaced nodes, apply `wasserstein1_ge_of_separated_supports` and
`poissonObsMeasure_leCam_of_sup_diff` to conclude the minimax lower bound. -/
private lemma thm7_lower_bound_lecam_step
    (S : MinimaxSetup) (K : ℕ) (hK : 1 ≤ K) (sMin sMax : ℝ) (hsMin : 0 < sMin)
    (n b : ℝ) (hn : 0 < n) (hb : 0 < b)
    (δ0 x0 c0 S2m C_D K_H c_star c_lo rate ε h : ℝ)
    (hδ0 : 0 < δ0) (hc0_pos : 0 < c0) (hCD_pos : 0 < C_D) (hKH_pos : 0 < K_H)
    (hcstar_pos : 0 < c_star) (hcstar_le1 : c_star ≤ 1) (hcstar_KH : c_star ≤ 1 / (K_H + 1))
    (hclo_pos : 0 < c_lo) (hclo_eq : c_lo = c_star * Real.exp (-1) / 4)
    (hrate_pos : 0 < rate)
    (hrate_le : rate ≤ (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)))
    (hε_pos : 0 < ε) (hε_eq : ε = c_star * rate)
    (hh_eq : h = c0 * ε ^ (2 * K - 1))
    (hCD_eq : C_D = 2 * c0 * (2 * S.a) ^ (2 * K) * (S2m + 1) / (Nat.factorial (2 * (2 * K) + 1) : ℝ))
    (hKH_eq : K_H = (S.U - S.T) * S.pMax * S.AMax * C_D ^ 2 / (4 * S.bg.Bbase))
    (η0 : ℝ → ℝ)
    (hS2m_le : sSup (Set.range fun s => |iteratedDeriv (2 * (2 * K)) (radialMarginal1D η0) s|) ≤ S2m + 1)
    (velPos velNeg : Fin K → Measure Vec3)
    (B0 B0' : ℝ → ℝ)
    (hB0'_eq_pos : ∀ E, 0 < E → B0' E = B0 E)
    (hB0'_eq_nonpos : ∀ E, ¬(0 < E) → B0' E = 0)
    (hB0'_meas : Measurable B0')
    (hB0'_bd : ∀ E, 0 ≤ B0' E ∧ B0' E ≤ S.bg.δbg)
    (hvelPos_fin : ∀ i : Fin K, IsFiniteMeasure (velPos i))
    (hvelNeg_fin : ∀ i : Fin K, IsFiniteMeasure (velNeg i))
    (hspecPos : IsFiniteMixtureSpec S.lamMin S.lamMax S.V
      (fun i : Fin K => equispacedNodes (2 * K) x0 ε (evenPosIdx i)) velPos)
    (hspecNeg : IsFiniteMixtureSpec S.lamMin S.lamMax S.V
      (fun i : Fin K => equispacedNodes (2 * K) x0 ε (oddNegIdx i)) velNeg)
    (hρPos_tot : (finiteMixture (fun i : Fin K => equispacedNodes (2 * K) x0 ε (evenPosIdx i)) velPos Set.univ).toReal ∈ Set.Icc sMin sMax)
    (hρNeg_tot : (finiteMixture (fun i : Fin K => equispacedNodes (2 * K) x0 ε (oddNegIdx i)) velNeg Set.univ).toReal ∈ Set.Icc sMin sMax)
    (hρPos_mrg : finiteMixture (fun i : Fin K => equispacedNodes (2 * K) x0 ε (evenPosIdx i)) velPos ∈ MergingClass S K sMin sMax b hb)
    (hρNeg_mrg : finiteMixture (fun i : Fin K => equispacedNodes (2 * K) x0 ε (oddNegIdx i)) velNeg ∈ MergingClass S K sMin sMax b hb)
    (hShellPos : ∀ᵐ p ∂(finiteMixture (fun i : Fin K => equispacedNodes (2 * K) x0 ε (evenPosIdx i)) velPos),
      ∀ α δ, Real.sqrt S.T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2))
    (hShellNeg : ∀ᵐ p ∂(finiteMixture (fun i : Fin K => equispacedNodes (2 * K) x0 ε (oddNegIdx i)) velNeg),
      ∀ α δ, Real.sqrt S.T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2))
    (hSpec_bd : ∀ α δ E, 0 < E →
      |recoilSpectrum B0 (finiteMixture (fun i : Fin K => equispacedNodes (2 * K) x0 ε (evenPosIdx i)) velPos) E (twoCycleVel (S.toTwoCycle b hb) α δ) -
       recoilSpectrum (fun _ => 0) (finiteMixture (fun i : Fin K => equispacedNodes (2 * K) x0 ε (oddNegIdx i)) velNeg) E (twoCycleVel (S.toTwoCycle b hb) α δ)| ≤
        2 * h * (2 * S.a * b) ^ (2 * K) *
          sSup (Set.range fun s => |iteratedDeriv (2 * (2 * K)) (radialMarginal1D η0) s|) /
            (Nat.factorial (2 * (2 * K) + 1) : ℝ))
    (MBarHat : PPPConfig → Measure ℝ)
    (hMBar_prob : ∀ ω, IsProbabilityMeasure (MBarHat ω) ∧ Integrable (fun x : ℝ => x) (MBarHat ω))
    (hMBar_meas : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x : ℝ => x) μ →
      Measurable (fun ω => wasserstein1 (MBarHat ω) μ)) :
    ∃ ρ ∈ MergingClass S K sMin sMax b hb, ∃ B ∈ S.bg.carrier,
      ENNReal.ofReal (c_lo * rate) ≤
        ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρ))
          ∂(poissonObsMeasure S b hb n ρ B) := by
  let m : ℕ := 2 * K
  let cfg := S.toTwoCycle b hb
  let lamPos : Fin K → ℝ := fun i => equispacedNodes m x0 ε (evenPosIdx i)
  let lamNeg : Fin K → ℝ := fun i => equispacedNodes m x0 ε (oddNegIdx i)
  let ρPos : Measure (ℝ × Vec3) := finiteMixture lamPos velPos
  let ρNeg : Measure (ℝ × Vec3) := finiteMixture lamNeg velNeg
  have hρPos_comp := mergingClass_isCompactJointMeasure S hρPos_mrg
  have hρNeg_comp := mergingClass_isCompactJointMeasure S hρNeg_mrg
  let BPos : ℝ → ℝ → ℝ → ℝ := fun E _ _ => S.bg.Bbase + B0' E
  let BNeg : ℝ → ℝ → ℝ → ℝ := fun _ _ _ => S.bg.Bbase + 0
  have hBPos_mem : BPos ∈ S.bg.carrier := S.bg.has_room B0' hB0'_meas hB0'_bd
  have hBNeg_mem : BNeg ∈ S.bg.carrier := S.bg.has_room (fun _ => 0) measurable_const (fun _ => ⟨le_rfl, S.bg.hδbg.le⟩)
  let c_hi : ℝ := S.bg.Bbase + S.bg.δbg + sMax * δ0⁻¹
  let δR : ℝ := C_D * ε ^ (m - 1) * b ^ m
  have hδR_nn : 0 ≤ δR := mul_nonneg (mul_nonneg hCD_pos.le (pow_nonneg hε_pos.le _)) (pow_nonneg hb.le _)
  have hsig_bd : ∀ (ρ : Measure (ℝ × Vec3)), IsFiniteMeasure ρ → (ρ Set.univ).toReal ≤ sMax →
      (∀ᵐ p ∂ρ, ∀ α δ, Real.sqrt S.T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2)) →
      ∀ x : ℝ × ℝ × ℝ,
        0 ≤ (∫ p : ℝ × Vec3, recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2) ∂ρ) ∧
        (∫ p : ℝ × Vec3, recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2) ∂ρ) ≤ sMax * δ0⁻¹ := by
    intro ρ _ hρ_le hshell x
    have hk_nn : ∀ p : ℝ × Vec3, 0 ≤ recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2) := fun p => by
      unfold recoilKernel; split_ifs
      · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
      · exact le_rfl
    refine ⟨integral_nonneg hk_nn, ?_⟩
    have hae_le : ∀ᵐ p ∂ρ, recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2) ≤ δ0⁻¹ := by
      filter_upwards [hshell] with p hp
      have hlo : δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2) := by
        linarith [hp x.2.1 x.2.2, Real.sqrt_nonneg S.T]
      unfold recoilKernel; split_ifs
      · exact inv_anti₀ hδ0 hlo
      · exact inv_nonneg.mpr hδ0.le
    have hk_int : Integrable (fun p : ℝ × Vec3 => recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2)) ρ := by
      have hk_m : Measurable (fun p : ℝ × Vec3 => recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2)) :=
        measurable_recoilKernel.comp (measurable_const.prodMk
          (measurable_fst.mul ((measurable_snd.sub measurable_const).norm.pow_const 2)))
      refine (integrable_const δ0⁻¹).mono' hk_m.aestronglyMeasurable ?_
      filter_upwards [hae_le] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (hk_nn p)]; exact hp
    calc ∫ p : ℝ × Vec3, recoilKernel x.1 (p.1 * ‖p.2 - twoCycleVel cfg x.2.1 x.2.2‖ ^ 2) ∂ρ
        ≤ ∫ _p : ℝ × Vec3, δ0⁻¹ ∂ρ := integral_mono_ae hk_int (integrable_const _) hae_le
      _ = (ρ Set.univ).toReal * δ0⁻¹ := by rw [integral_const, Measure.real, smul_eq_mul]
      _ ≤ sMax * δ0⁻¹ := mul_le_mul_of_nonneg_right hρ_le (inv_nonneg.mpr hδ0.le)
  have hRPos_bd : ∀ x : ℝ × ℝ × ℝ,
      S.bg.Bbase ≤ recoilSpectrumPhase BPos ρPos (twoCycleVel cfg) x.1 x.2.1 x.2.2 ∧
      recoilSpectrumPhase BPos ρPos (twoCycleVel cfg) x.1 x.2.1 x.2.2 ≤ c_hi := fun x => by
    have h1 := hsig_bd ρPos hρPos_comp.isFinite hρPos_tot.2 hShellPos x
    have h2 := hB0'_bd x.1
    dsimp only [recoilSpectrumPhase, BPos, c_hi]; exact ⟨by linarith, by linarith⟩
  have hRNeg_bd : ∀ x : ℝ × ℝ × ℝ,
      S.bg.Bbase ≤ recoilSpectrumPhase BNeg ρNeg (twoCycleVel cfg) x.1 x.2.1 x.2.2 ∧
      recoilSpectrumPhase BNeg ρNeg (twoCycleVel cfg) x.1 x.2.1 x.2.2 ≤ c_hi := fun x => by
    have h1 := hsig_bd ρNeg hρNeg_comp.isFinite hρNeg_tot.2 hShellNeg x
    dsimp only [recoilSpectrumPhase, BNeg, c_hi]; exact ⟨by linarith, by linarith [S.bg.hδbg]⟩
  have hR_diff : ∀ x : ℝ × ℝ × ℝ,
      |recoilSpectrumPhase BPos ρPos (twoCycleVel cfg) x.1 x.2.1 x.2.2 -
       recoilSpectrumPhase BNeg ρNeg (twoCycleVel cfg) x.1 x.2.1 x.2.2| ≤ δR := by
    intro ⟨E, α, δ⟩
    by_cases hE : 0 < E
    · have hEq : recoilSpectrumPhase BPos ρPos (twoCycleVel cfg) E α δ -
          recoilSpectrumPhase BNeg ρNeg (twoCycleVel cfg) E α δ =
          recoilSpectrum B0 ρPos E (twoCycleVel cfg α δ) -
          recoilSpectrum (fun _ => 0) ρNeg E (twoCycleVel cfg α δ) := by
        dsimp only [recoilSpectrumPhase, recoilSpectrum, BPos, BNeg]
        rw [hB0'_eq_pos E hE]; ring
      rw [hEq]
      refine le_trans (hSpec_bd α δ E hE) ?_
      have hfact : (0 : ℝ) < (Nat.factorial (2 * m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have h2ab : (2 * S.a * b) ^ m = (2 * S.a) ^ m * b ^ m := by rw [← mul_pow]
      rw [show 2 * K = m from rfl, hh_eq, h2ab]
      dsimp only [δR]; rw [hCD_eq]
      have hpref_nn : 0 ≤ 2 * (c0 * ε ^ (m - 1)) * ((2 * S.a) ^ m * b ^ m) :=
        mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hc0_pos.le (pow_nonneg hε_pos.le _)))
          (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two S.ha.le) m) (pow_nonneg hb.le m))
      calc 2 * (c0 * ε ^ (m - 1)) * ((2 * S.a) ^ m * b ^ m) *
              sSup (Set.range fun s => |iteratedDeriv (2 * m) (radialMarginal1D η0) s|) /
              (Nat.factorial (2 * m + 1) : ℝ)
          ≤ 2 * (c0 * ε ^ (m - 1)) * ((2 * S.a) ^ m * b ^ m) * (S2m + 1) /
              (Nat.factorial (2 * m + 1) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS2m_le hpref_nn) hfact.le
        _ = 2 * c0 * (2 * S.a) ^ m * (S2m + 1) / (Nat.factorial (2 * m + 1) : ℝ) * ε ^ (m - 1) * b ^ m := by ring
    · have hk0 : ∀ q, recoilKernel E q = 0 := fun q => by
        unfold recoilKernel; exact ite_eq_right (fun hcond => hE hcond.2.1)
      have hdiff0 : recoilSpectrumPhase BPos ρPos (twoCycleVel cfg) E α δ -
          recoilSpectrumPhase BNeg ρNeg (twoCycleVel cfg) E α δ = 0 := by
        dsimp only [recoilSpectrumPhase, BPos, BNeg]
        rw [hB0'_eq_nonpos E hE]; simp_rw [hk0, integral_zero]; ring
      rw [hdiff0, abs_zero]; exact hδR_nn
  have hρPos_ne0 : ρPos Set.univ ≠ 0 := fun h0 => by
    rw [h0, ENNReal.toReal_zero] at hρPos_tot; linarith [hρPos_tot.1, hsMin]
  have hρNeg_ne0 : ρNeg Set.univ ≠ 0 := fun h0 => by
    rw [h0, ENNReal.toReal_zero] at hρNeg_tot; linarith [hρNeg_tot.1, hsMin]
  have _ : IsFiniteMeasure ρPos := hρPos_comp.isFinite
  have _ : IsFiniteMeasure ρNeg := hρNeg_comp.isFinite
  have _ : IsProbabilityMeasure (normalizedMarginal ρPos) := ⟨by
    unfold normalizedMarginal
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ, ENNReal.inv_mul_cancel hρPos_ne0 (measure_ne_top _ _)]⟩
  have _ : IsProbabilityMeasure (normalizedMarginal ρNeg) := ⟨by
    unfold normalizedMarginal
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ, ENNReal.inv_mul_cancel hρNeg_ne0 (measure_ne_top _ _)]⟩
  have hsuppPos : normalizedMarginal ρPos (Set.range lamPos)ᶜ = 0 := by
    unfold normalizedMarginal
    rw [Measure.smul_apply, smul_eq_mul, finiteMixture_map_fst lamPos velPos hvelPos_fin,
      Measure.finsetSum_apply, Finset.sum_eq_zero_iff.mpr fun i _ => ?_, mul_zero]
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (Set.finite_range lamPos).measurableSet.compl]
    simp [Set.mem_range_self i]
  have hsuppNeg : normalizedMarginal ρNeg (Set.range lamNeg)ᶜ = 0 := by
    unfold normalizedMarginal
    rw [Measure.smul_apply, smul_eq_mul, finiteMixture_map_fst lamNeg velNeg hvelNeg_fin,
      Measure.finsetSum_apply, Finset.sum_eq_zero_iff.mpr fun i _ => ?_, mul_zero]
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (Set.finite_range lamNeg).measurableSet.compl]
    simp [Set.mem_range_self i]
  have hIccPos : normalizedMarginal ρPos (Set.Icc S.lamMin S.lamMax)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr fun x hx => by
      rcases hx with ⟨i, rfl⟩; exact hspecPos.mem_Icc i) hsuppPos
  have hIccNeg : normalizedMarginal ρNeg (Set.Icc S.lamMin S.lamMax)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr fun x hx => by
      rcases hx with ⟨i, rfl⟩; exact hspecNeg.mem_Icc i) hsuppNeg
  have hW1_sep : ε ≤ wasserstein1 (normalizedMarginal ρPos) (normalizedMarginal ρNeg) := by
    refine wasserstein1_ge_of_separated_supports hε_pos.le ⟨lamNeg ⟨0, by omega⟩, Set.mem_range_self _⟩
      (fun x hx y hy => ?_)
      (integrable_id_of_Icc_support S.hlam.le hIccPos)
      (integrable_id_of_Icc_support S.hlam.le hIccNeg)
      hsuppPos hsuppNeg
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    have hx_eq : lamPos i = x0 + ((2 * i.1 + 1 : ℕ) : ℝ) * ε := by
      have hne0 : (evenPosIdx i).1 ≠ 0 := by simp [evenPosIdx]
      have hsub : (evenPosIdx i).1 - 1 = 2 * i.1 + 1 := by simp [evenPosIdx]
      change (if (evenPosIdx i).1 = 0 then 0 else x0 + (((evenPosIdx i).1 - 1 : ℕ) : ℝ) * ε) = _
      rw [ite_eq_right hne0, hsub]
    have hy_eq : lamNeg j = x0 + ((2 * j.1 : ℕ) : ℝ) * ε := by
      have hne0 : (oddNegIdx j).1 ≠ 0 := by simp [oddNegIdx]
      have hsub : (oddNegIdx j).1 - 1 = 2 * j.1 := by simp [oddNegIdx]
      change (if (oddNegIdx j).1 = 0 then 0 else x0 + (((oddNegIdx j).1 - 1 : ℕ) : ℝ) * ε) = _
      rw [ite_eq_right hne0, hsub]
    rw [hx_eq, hy_eq]
    have hdiff_eq : (x0 + ((2 * i.1 + 1 : ℕ) : ℝ) * ε) - (x0 + ((2 * j.1 : ℕ) : ℝ) * ε) =
        ((((2 * i.1 + 1 : ℤ) - (2 * j.1 : ℤ)) : ℝ)) * ε := by push_cast; ring
    rw [hdiff_eq, abs_mul, abs_of_pos hε_pos]
    have hne0 : (2 * (i.1 : ℤ) + 1) - 2 * (j.1 : ℤ) ≠ 0 := by omega
    have hge1 : (1 : ℝ) ≤ |((2 * (i.1 : ℤ) + 1 - 2 * (j.1 : ℤ) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne0
    have : (1 : ℝ) * ε ≤ |(((2 * i.1 + 1 : ℤ) - (2 * j.1 : ℤ)) : ℝ)| * ε :=
      mul_le_mul_of_nonneg_right (by simpa using hge1) hε_pos.le
    linarith
  have htri : ∀ ω : PPPConfig,
      ε ≤ wasserstein1 (MBarHat ω) (normalizedMarginal ρPos) +
          wasserstein1 (MBarHat ω) (normalizedMarginal ρNeg) := fun ω => by
    have _ := (hMBar_prob ω).1
    have htr := wasserstein1_triangle
      (integrable_id_of_Icc_support S.hlam.le hIccPos) (hMBar_prob ω).2
      (integrable_id_of_Icc_support S.hlam.le hIccNeg)
    rw [wasserstein1_symm (normalizedMarginal ρPos) (MBarHat ω)] at htr
    linarith
  have hlecam := poissonObsMeasure_leCam_of_sup_diff S hb hn
    (measurable_const.add (hB0'_meas.comp measurable_fst))
    measurable_const hρPos_comp hρNeg_comp S.bg.hBbase hδR_nn hRPos_bd hRNeg_bd hR_diff
    (hMBar_meas _ inferInstance (integrable_id_of_Icc_support S.hlam.le hIccPos))
    (hMBar_meas _ inferInstance (integrable_id_of_Icc_support S.hlam.le hIccNeg))
    (fun ω => by have _ := (hMBar_prob ω).1; exact wasserstein1_nonneg (hMBar_prob ω).2 (integrable_id_of_Icc_support S.hlam.le hIccPos))
    (fun ω => by have _ := (hMBar_prob ω).1; exact wasserstein1_nonneg (hMBar_prob ω).2 (integrable_id_of_Icc_support S.hlam.le hIccNeg))
    hε_pos.le htri
  have hexp_ge : Real.exp (-1) ≤
      Real.exp (-(S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * S.bg.Bbase)) := by
    apply Real.exp_le_exp.mpr
    have hrate_pow : rate ^ (m - 1) ≤ n ^ (-(1 / 2 : ℝ)) * (b ^ m)⁻¹ := by
      have h2 := pow_le_pow_left₀ hrate_pos.le hrate_le (m - 1)
      have hpow_id : ((n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))) ^ (m - 1) =
          n ^ (-(1 / 2 : ℝ)) * (b ^ m)⁻¹ := by
        have hbase_nn : 0 ≤ n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹ :=
          mul_nonneg (Real.rpow_nonneg hn.le _) (inv_nonneg.mpr (pow_nonneg hb.le _))
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
        have hcast : ((m - 1 : ℕ) : ℝ) = 2 * (K : ℝ) - 1 := by
          have : 1 ≤ m := by dsimp only [m]; omega
          rw [Nat.cast_sub this]; dsimp only [m]; push_cast; ring
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        rw [hcast, one_div_mul_cancel (by linarith), Real.rpow_one]
      rwa [hpow_id] at h2
    have hc_pow : c_star ^ (2 * (m - 1)) ≤ 1 / (K_H + 1) := by
      calc c_star ^ (2 * (m - 1)) ≤ c_star ^ 1 := pow_le_pow_of_le_one hcstar_pos.le hcstar_le1 (by dsimp only [m]; omega)
        _ = c_star := pow_one c_star
        _ ≤ 1 / (K_H + 1) := hcstar_KH
    have hquad : n * (ε ^ (m - 1) * b ^ m) ^ 2 ≤ c_star ^ (2 * (m - 1)) := by
      have hε_pow : ε ^ (m - 1) * b ^ m ≤ c_star ^ (m - 1) * n ^ (-(1 / 2 : ℝ)) := by
        rw [hε_eq, mul_pow, mul_assoc]
        calc c_star ^ (m - 1) * (rate ^ (m - 1) * b ^ m)
            ≤ c_star ^ (m - 1) * ((n ^ (-(1 / 2 : ℝ)) * (b ^ m)⁻¹) * b ^ m) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hrate_pow (pow_nonneg hb.le m)) (pow_nonneg hcstar_pos.le _)
          _ = c_star ^ (m - 1) * n ^ (-(1 / 2 : ℝ)) := by
              rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hb.ne'), mul_one]
      have hsq := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hε_pos.le _) (pow_nonneg hb.le m)) hε_pow 2
      have hn_sq : n * (n ^ (-(1 / 2 : ℝ))) ^ 2 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
        norm_num
        rw [Real.rpow_neg_one, mul_inv_cancel₀ hn.ne']
      calc n * (ε ^ (m - 1) * b ^ m) ^ 2
          ≤ n * (c_star ^ (m - 1) * n ^ (-(1 / 2 : ℝ))) ^ 2 := mul_le_mul_of_nonneg_left hsq hn.le
        _ = (c_star ^ (m - 1)) ^ 2 * (n * (n ^ (-(1 / 2 : ℝ))) ^ 2) := by ring
        _ = c_star ^ (2 * (m - 1)) := by rw [hn_sq, mul_one, ← pow_mul, mul_comm]
    have hmain : (S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * S.bg.Bbase) ≤ 1 := by
      calc (S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * S.bg.Bbase)
          = K_H * (n * (ε ^ (m - 1) * b ^ m) ^ 2) := by rw [hKH_eq]; dsimp only [δR]; ring
        _ ≤ K_H * c_star ^ (2 * (m - 1)) := mul_le_mul_of_nonneg_left hquad hKH_pos.le
        _ ≤ K_H * (1 / (K_H + 1)) := mul_le_mul_of_nonneg_left hc_pow hKH_pos.le
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
    have hneg : -(S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * S.bg.Bbase) =
        -((S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * S.bg.Bbase)) := by ring
    linarith
  have hsum_ge : ENNReal.ofReal (2 * (c_lo * rate)) ≤
      (∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρPos))
        ∂(poissonObsMeasure S b hb n ρPos BPos)) +
      (∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρNeg))
        ∂(poissonObsMeasure S b hb n ρNeg BNeg)) := by
    refine le_trans ?_ hlecam
    apply ENNReal.ofReal_le_ofReal
    have h2clo : 2 * (c_lo * rate) = (ε / 2) * Real.exp (-1) := by rw [hclo_eq, hε_eq]; ring
    rw [h2clo]
    exact mul_le_mul_of_nonneg_left hexp_ge (div_nonneg hε_pos.le zero_le_two)
  set E1 := ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρPos))
    ∂(poissonObsMeasure S b hb n ρPos BPos)
  set E2 := ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρNeg))
    ∂(poissonObsMeasure S b hb n ρNeg BNeg)
  by_cases h1 : ENNReal.ofReal (c_lo * rate) ≤ E1
  · exact ⟨ρPos, hρPos_mrg, BPos, hBPos_mem, h1⟩
  · refine ⟨ρNeg, hρNeg_mrg, BNeg, hBNeg_mem, ?_⟩
    push Not at h1
    by_contra h2
    push Not at h2
    have hadd : E1 + E2 < ENNReal.ofReal (c_lo * rate) + ENNReal.ofReal (c_lo * rate) :=
      ENNReal.add_lt_add h1 h2
    have hclor_nn : 0 ≤ c_lo * rate := mul_nonneg hclo_pos.le hrate_pos.le
    have htwo : ENNReal.ofReal (c_lo * rate) + ENNReal.ofReal (c_lo * rate) =
        ENNReal.ofReal (2 * (c_lo * rate)) := by
      rw [← ENNReal.ofReal_add hclor_nn hclor_nn, two_mul]
    rw [htwo] at hadd
    exact not_le_of_gt hadd hsum_ge

/-- Theorem 7 lower bound via `2K` equispaced nodes in Theorem 5, alternating-support
`W₁ ≥ ε`, and the Poisson Hellinger Le Cam lower bound `poissonObsMeasure_leCam_of_sup_diff`. -/
private lemma thm7_lower_bound
    (S : MinimaxSetup) (K : ℕ) (sMin sMax : ℝ)
    (hK : 1 ≤ K) (hsMin : 0 < sMin) (hs : sMin < sMax)
    (hRoom : HasOuterShellRoom S K) :
    ∃ c_lo : ℝ, 0 < c_lo ∧
      ∀ (n b : ℝ) (_hn : 0 < n) (hb : 0 < b) (_hb_le : b ≤ S.b0),
        let rate := min 1 ((n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) ^
          ((1 : ℝ) / (2 * (K : ℝ) - 1)))
        ∀ MBarHat : PPPConfig → Measure ℝ,
          (∀ ω, IsProbabilityMeasure (MBarHat ω) ∧ Integrable (fun x : ℝ => x) (MBarHat ω)) →
          (∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x : ℝ => x) μ →
            Measurable (fun ω => wasserstein1 (MBarHat ω) μ)) →
          ∃ ρ ∈ MergingClass S K sMin sMax b hb, ∃ B ∈ S.bg.carrier,
            ENNReal.ofReal (c_lo * rate) ≤
              ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρ))
                ∂(poissonObsMeasure S b hb n ρ B) := by
  rcases hRoom with ⟨δ0, hδ0, hV_room, hU_room⟩
  let m : ℕ := 2 * K
  have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
  let H : ℝ := (m : ℝ) * Real.sqrt S.lamMax * Real.sqrt (S.a ^ 2 + S.b0 ^ 2)
  let J : ℝ := Real.sqrt S.lamMax * (S.a + S.b0)
  let L : ℝ := Real.sqrt S.T + H + J + δ0
  have hL_pos : 0 < L := by
    have : 0 ≤ Real.sqrt S.T := Real.sqrt_nonneg _
    have : 0 ≤ H := by dsimp only [H]; positivity
    have : 0 ≤ J := by dsimp only [J]; exact mul_nonneg (Real.sqrt_nonneg _) (by linarith [S.ha, S.hb0])
    dsimp only [L]; linarith
  rcases exists_radial_shell_bump hL_pos hδ0 m with ⟨η0, hη_smooth, hη_nn, hη_supp, hη_int⟩
  -- Constants independent of n, b, ε
  let x0 : ℝ := (S.lamMin + S.lamMax) / 2
  let sStar : ℝ := (sMin + sMax) / 2
  let gap_lam : ℝ := (S.lamMax - S.lamMin) / 2
  let gap_s : ℝ := (sMax - sMin) / 2
  have hx0_pos : 0 < x0 := by dsimp only [x0]; linarith [S.hlamMin, S.hlam]
  have hsStar_pos : 0 < sStar := by dsimp only [sStar]; linarith [hsMin, hs]
  have hgap_lam : 0 < gap_lam := by dsimp only [gap_lam]; linarith [S.hlam]
  have hgap_s : 0 < gap_s := by dsimp only [gap_s]; linarith [hs]
  let S_bin : ℝ := ∑ k : Fin K, ((Nat.factorial (2 * k.1) : ℝ) * (Nat.factorial (2 * K - (2 * k.1 + 1)) : ℝ))⁻¹
  have hSbin_pos : 0 < S_bin := by
    dsimp only [S_bin]
    refine Finset.sum_pos (fun k _ => by positivity) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let c0 : ℝ := sStar * x0 / S_bin
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  let S0 : ℝ := max 0 (sSup (Set.range (radialMarginal1D η0)))
  let S2m : ℝ := max 0 (sSup (Set.range fun s => |iteratedDeriv (2 * m) (radialMarginal1D η0) s|))
  have hS0_nn : 0 ≤ S0 := le_max_left _ _
  have hS2m_nn : 0 ≤ S2m := le_max_left _ _
  let C_D : ℝ := 2 * c0 * (2 * S.a) ^ m * (S2m + 1) / (Nat.factorial (2 * m + 1) : ℝ)
  have hCD_pos : 0 < C_D := by
    have h2a : 0 < 2 * S.a := by linarith [S.ha]
    dsimp only [C_D]; positivity
  have hpMax_pos : 0 < S.pMax := lt_of_lt_of_le S.hpMin (le_trans (S.hp_bounds 0 0).1 (S.hp_bounds 0 0).2)
  have hAMax_pos : 0 < S.AMax := lt_of_lt_of_le S.hAMin (le_trans (S.hA_bounds 0 0 0).1 (S.hA_bounds 0 0 0).2)
  let K_H : ℝ := (S.U - S.T) * S.pMax * S.AMax * C_D ^ 2 / (4 * S.bg.Bbase)
  have hKH_pos : 0 < K_H := by
    have hUT : 0 < S.U - S.T := sub_pos.mpr S.hTU
    have hBbase : 0 < S.bg.Bbase := S.bg.hBbase
    dsimp only [K_H]; positivity
  let ε_lam : ℝ := gap_lam / (m : ℝ)
  let ε_w : ℝ := gap_s * x0 / (sStar * (m : ℝ))
  let ε_bg : ℝ := S.bg.δbg / (c0 * S.lamMin⁻¹ ^ m * (2 * S0 + 1) + 1)
  have hε_lam : 0 < ε_lam := by dsimp only [ε_lam, m]; positivity
  have hε_w : 0 < ε_w := by dsimp only [ε_w, m]; positivity
  have hε_bg : 0 < ε_bg := by
    have h1 : 0 < S.bg.δbg := S.bg.hδbg
    have h2 : 0 < S.lamMin := S.hlamMin
    dsimp only [ε_bg]; positivity
  let c_star : ℝ := min (min 1 (1 / (K_H + 1))) (min ε_lam (min ε_w ε_bg))
  have hcstar_pos : 0 < c_star := by
    dsimp only [c_star]
    refine lt_min (lt_min zero_lt_one (by positivity)) (lt_min hε_lam (lt_min hε_w hε_bg))
  let c_lo : ℝ := c_star * Real.exp (-1) / 4
  have hclo_pos : 0 < c_lo := by dsimp only [c_lo]; positivity
  refine ⟨c_lo, hclo_pos, fun n b hn hb hb_le => ?_⟩
  intro rate MBarHat hMBar_prob hMBar_meas
  have hrate_pos : 0 < rate := by
    dsimp only [rate]
    refine lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hrate_le1 : rate ≤ 1 := min_le_left _ _
  let ε : ℝ := c_star * rate
  have hε_pos : 0 < ε := mul_pos hcstar_pos hrate_pos
  have hε_le_cstar : ε ≤ c_star := mul_le_of_le_one_right hcstar_pos.le hrate_le1
  have hε_le1 : ε ≤ 1 := le_trans hε_le_cstar (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_le_lam : ε ≤ ε_lam := le_trans hε_le_cstar (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le_w : ε ≤ ε_w := le_trans hε_le_cstar (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_le_bg : ε ≤ ε_bg := le_trans hε_le_cstar (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  let h : ℝ := c0 * ε ^ (m - 1)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  -- Equispaced nodes X : Fin (2*K+1) → ℝ
  let X : Fin (2 * K + 1) → ℝ := equispacedNodes m x0 ε
  have hX0 : X 0 = 0 := by simp [X, equispacedNodes]
  have hX_mono : StrictMono X := by
    intro a b hab
    have hlt : a.1 < b.1 := hab
    by_cases ha0 : a.1 = 0
    · have hb0 : b.1 ≠ 0 := by omega
      simp only [X, equispacedNodes, ite_eq_left ha0, ite_eq_right hb0]
      positivity
    · have hb0 : b.1 ≠ 0 := by omega
      simp only [X, equispacedNodes, ite_eq_right ha0, ite_eq_right hb0]
      have hsub : ((a.1 - 1 : ℕ) : ℝ) < ((b.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a.1 - 1 < b.1 - 1)
      nlinarith
  have hX_Icc : ∀ l : Fin (2 * K + 1), l ≠ 0 → X l ∈ Set.Icc S.lamMin S.lamMax := by
    intro l hl
    have hl0 : l.1 ≠ 0 := fun h0 => hl (Fin.ext h0)
    simp only [X, equispacedNodes, ite_eq_right hl0]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ((l.1 - 1 : ℕ) : ℝ) * ε := by positivity
      dsimp only [x0]; linarith [S.hlam]
    · have hl_le : ((l.1 - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by dsimp only [m]; omega : l.1 - 1 ≤ m)
      have hmul : ((l.1 - 1 : ℕ) : ℝ) * ε ≤ gap_lam := by
        calc ((l.1 - 1 : ℕ) : ℝ) * ε ≤ (m : ℝ) * ε_lam :=
              mul_le_mul hl_le hε_le_lam hε_pos.le (by positivity)
          _ = gap_lam := by dsimp only [ε_lam, m]; field_simp [(by positivity : (2 * K : ℝ) ≠ 0)]
      dsimp only [x0, gap_lam] at hmul ⊢; linarith
  -- Invoke Theorem 5!
  let cfg := S.toTwoCycle b hb
  have hthm5 := thm5_almost_coincident_halos.2 K cfg S.b0 S.lamMin S.lamMax h S.T δ0 S.U X η0
    hK hb_le S.hlamMin S.hlam hh_pos S.hT hδ0 hX_mono hX0 hX_Icc hU_room hη_smooth hη_nn hη_supp hη_int
  rcases hthm5 with ⟨velPos, velNeg, B0, μRhs, hMass, _, hBall, hShellPos, hShellNeg, hB0_bd, hμRhs, hSpec⟩
  let lamPos : Fin K → ℝ := fun i => X (evenPosIdx i)
  let lamNeg : Fin K → ℝ := fun i => X (oddNegIdx i)
  let ρPos : Measure (ℝ × Vec3) := finiteMixture lamPos velPos
  let ρNeg : Measure (ℝ × Vec3) := finiteMixture lamNeg velNeg
  -- Check finite-measure and total weights of velPos and velNeg
  have hcw_pos : ∀ j : Fin (2 * K + 1), j ≠ 0 → 0 < h * |confluentWeight X j| := fun j hj => by
    have hcw := equispaced_confluentWeight_abs (m := m) (by omega) hx0_pos hε_pos j hj
    have hXj : 0 < X j := lt_of_lt_of_le S.hlamMin (hX_Icc j hj).1
    change 0 < h * |confluentWeight (equispacedNodes m x0 ε) j|
    rw [hcw]; positivity
  have hvelPos_fin : ∀ i : Fin K, IsFiniteMeasure (velPos i) := fun i => by
    refine ⟨lt_of_le_of_lt le_rfl ?_⟩
    by_contra htop
    push Not at htop
    have hinf : velPos i Set.univ = ⊤ := eq_top_iff.mpr htop
    have h0 := (hMass i).1
    rw [hinf, ENNReal.toReal_top] at h0
    have hne : evenPosIdx i ≠ 0 := fun heq => by have := congrArg Fin.val heq; simp [evenPosIdx] at this
    linarith [hcw_pos (evenPosIdx i) hne]
  have hvelNeg_fin : ∀ i : Fin K, IsFiniteMeasure (velNeg i) := fun i => by
    refine ⟨lt_of_le_of_lt le_rfl ?_⟩
    by_contra htop
    push Not at htop
    have hinf : velNeg i Set.univ = ⊤ := eq_top_iff.mpr htop
    have h0 := (hMass i).2
    rw [hinf, ENNReal.toReal_top] at h0
    have hne : oddNegIdx i ≠ 0 := fun heq => by have := congrArg Fin.val heq; simp [oddNegIdx] at this
    linarith [hcw_pos (oddNegIdx i) hne]
  have hweights_Icc := equispaced_total_weights_mem_Icc K hK hx0_pos hsMin hs hε_pos hε_le_w
  have hρPos_tot : (ρPos Set.univ).toReal ∈ Set.Icc sMin sMax := by
    have htot : (ρPos Set.univ).toReal = ∑ i : Fin K, h * |confluentWeight X (evenPosIdx i)| := by
      dsimp only [ρPos]; unfold finiteMixture
      rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => by
        have _ := hvelPos_fin i; exact measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_univ _), one_mul, (hMass i).1]
    rw [htot]; exact hweights_Icc.1
  have hρNeg_tot : (ρNeg Set.univ).toReal ∈ Set.Icc sMin sMax := by
    have htot : (ρNeg Set.univ).toReal = ∑ i : Fin K, h * |confluentWeight X (oddNegIdx i)| := by
      dsimp only [ρNeg]; unfold finiteMixture
      rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => by
        have _ := hvelNeg_fin i; exact measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_univ _), one_mul, (hMass i).2]
    rw [htot]; exact hweights_Icc.2
  -- Both ρPos and ρNeg belong to MergingClass S K sMin sMax b hb
  have hspecPos : IsFiniteMixtureSpec S.lamMin S.lamMax S.V lamPos velPos := by
    refine ⟨fun a b hab => hX_mono (by change 2 * a.1 + 2 < 2 * b.1 + 2; omega),
      fun i => hX_Icc _ (fun heq => by have := congrArg Fin.val heq; simp [evenPosIdx] at this),
      hvelPos_fin, fun i h0 => ?_, fun i =>
        measure_mono_null (Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall hV_room)) (hBall i).1⟩
    have hm := (hMass i).1
    rw [h0, ENNReal.toReal_zero] at hm
    have hne : evenPosIdx i ≠ 0 := fun heq => by have := congrArg Fin.val heq; simp [evenPosIdx] at this
    linarith [hcw_pos (evenPosIdx i) hne]
  have hspecNeg : IsFiniteMixtureSpec S.lamMin S.lamMax S.V lamNeg velNeg := by
    refine ⟨fun a b hab => hX_mono (by change 2 * a.1 + 1 < 2 * b.1 + 1; omega),
      fun i => hX_Icc _ (fun heq => by have := congrArg Fin.val heq; simp [oddNegIdx] at this),
      hvelNeg_fin, fun i h0 => ?_, fun i =>
        measure_mono_null (Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall hV_room)) (hBall i).2⟩
    have hm := (hMass i).2
    rw [h0, ENNReal.toReal_zero] at hm
    have hne : oddNegIdx i ≠ 0 := fun heq => by have := congrArg Fin.val heq; simp [oddNegIdx] at this
    linarith [hcw_pos (oddNegIdx i) hne]
  have hvisPos : IsAlwaysVisible S b hb ρPos := Or.inr (by
    filter_upwards [hShellPos] with p hp α δ
    have h1 := (hp α δ).1
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg S.T, hδ0]) (by linarith [h1] : Real.sqrt S.T ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2))
    rw [Real.sq_sqrt S.hT] at hsq
    have hq_nn : 0 ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2 := by
      by_contra hlt; push Not at hlt
      rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at h1; linarith [Real.sqrt_nonneg S.T, hδ0]
    rwa [Real.sq_sqrt hq_nn] at hsq)
  have hvisNeg : IsAlwaysVisible S b hb ρNeg := Or.inr (by
    filter_upwards [hShellNeg] with p hp α δ
    have h1 := (hp α δ).1
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg S.T, hδ0]) (by linarith [h1] : Real.sqrt S.T ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2))
    rw [Real.sq_sqrt S.hT] at hsq
    have hq_nn : 0 ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2 := by
      by_contra hlt; push Not at hlt
      rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at h1; linarith [Real.sqrt_nonneg S.T, hδ0]
    rwa [Real.sq_sqrt hq_nn] at hsq)
  have hρPos_mrg : ρPos ∈ MergingClass S K sMin sMax b hb :=
    ⟨K, le_rfl, lamPos, velPos, rfl, hspecPos, hρPos_tot, hvisPos⟩
  have hρNeg_mrg : ρNeg ∈ MergingClass S K sMin sMax b hb :=
    ⟨K, le_rfl, lamNeg, velNeg, rfl, hspecNeg, hρNeg_tot, hvisNeg⟩
  have hρPos_comp := mergingClass_isCompactJointMeasure S hρPos_mrg
  have hρNeg_comp := mergingClass_isCompactJointMeasure S hρNeg_mrg
  -- Truncate B0 to E > 0 so it is manifestly measurable (from Eq. (14) at (0,0)) and vanishes at E ≤ 0
  let B0' : ℝ → ℝ := fun E => if 0 < E then B0 E else 0
  have hB0'_meas : Measurable B0' := by
    let c00 := twoCycleVel cfg 0 0
    let r00 := ‖c00‖
    have hSpec0 := (hSpec 0 0).1
    have hD_meas : Measurable (fun E : ℝ =>
        (2 * h * (r00 ^ 2 - (cfg.a ^ 2 + cfg.b ^ 2)) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
          ∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r00)) := by
      have _ : IsProbabilityMeasure (μRhs r00) := (hμRhs r00 (norm_nonneg _)).1
      have hm_iter : Measurable (iteratedDeriv (2 * m) (radialMarginal1D η0)) := by
        have hpos : 2 * m = (2 * m - 1) + 1 := by omega
        rw [hpos, iteratedDeriv_succ]
        exact measurable_deriv _
      have hjoint_m : Measurable (fun ez : ℝ × Vec3 =>
          iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt ez.1 - ez.2 0)) :=
        hm_iter.comp ((Real.continuous_sqrt.measurable.comp measurable_fst).sub
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.comp measurable_snd))
      exact measurable_const.mul hjoint_m.stronglyMeasurable.integral_prod_right.measurable
    have hmeas_sig : ∀ (ρ : Measure (ℝ × Vec3)), IsFiniteMeasure ρ →
        Measurable (fun E : ℝ => ∫ p : ℝ × Vec3, recoilKernel E (p.1 * ‖p.2 - c00‖ ^ 2) ∂ρ) := by
      intro ρ _
      have hk_m : Measurable (fun ep : ℝ × (ℝ × Vec3) =>
          recoilKernel ep.1 (ep.2.1 * ‖ep.2.2 - c00‖ ^ 2)) :=
        measurable_recoilKernel.comp (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).mul
            (((measurable_snd.comp measurable_snd).sub measurable_const).norm.pow_const 2)))
      exact hk_m.stronglyMeasurable.integral_prod_right.measurable
    have _ := hρPos_comp.isFinite
    have _ := hρNeg_comp.isFinite
    have hB0'_eq : B0' = fun E => if 0 < E then
        ((2 * h * (r00 ^ 2 - (cfg.a ^ 2 + cfg.b ^ 2)) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
          ∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r00)) -
        (∫ p : ℝ × Vec3, recoilKernel E (p.1 * ‖p.2 - c00‖ ^ 2) ∂ρPos) +
        (∫ p : ℝ × Vec3, recoilKernel E (p.1 * ‖p.2 - c00‖ ^ 2) ∂ρNeg) else 0 := by
      funext E
      dsimp only [B0']
      split_ifs with hE
      · have h1 := (hSpec0 E hE).1
        dsimp only [recoilSpectrum] at h1
        linarith
      · rfl
    rw [hB0'_eq]
    exact Measurable.ite measurableSet_Ioi
      ((hD_meas.sub (hmeas_sig ρPos hρPos_comp.isFinite)).add (hmeas_sig ρNeg hρNeg_comp.isFinite))
      measurable_const
  have hB0'_bd : ∀ E, 0 ≤ B0' E ∧ B0' E ≤ S.bg.δbg := by
    intro E
    dsimp only [B0']
    split_ifs with hE
    · refine ⟨(hB0_bd E).1, le_trans (hB0_bd E).2 ?_⟩
      have hε_pow : ε ^ (m - 1) ≤ ε := by
        have hm1 : 1 ≤ m - 1 := by omega
        calc ε ^ (m - 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le hε_le1 hm1
          _ = ε := pow_one ε
      have hS0_ge : sSup (Set.range (radialMarginal1D η0)) ≤ S0 := le_max_right _ _
      have h2S0_nn : 0 ≤ 2 * sSup (Set.range (radialMarginal1D η0)) := by
        have hprod := le_trans (hB0_bd E).1 (hB0_bd E).2
        exact nonneg_of_mul_nonneg_right hprod (mul_pos hh_pos (pow_pos (inv_pos.mpr S.hlamMin) m))
      have hlam_pow_nn : 0 ≤ S.lamMin⁻¹ ^ m := pow_nonneg (inv_nonneg.mpr S.hlamMin.le) m
      calc h * S.lamMin⁻¹ ^ m * (2 * sSup (Set.range (radialMarginal1D η0)))
          ≤ (c0 * ε) * S.lamMin⁻¹ ^ m * (2 * S0 + 1) := by
            have h1 : h ≤ c0 * ε := mul_le_mul_of_nonneg_left hε_pow hc0_pos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hlam_pow_nn) (by linarith)
              h2S0_nn (mul_nonneg (mul_nonneg hc0_pos.le hε_pos.le) hlam_pow_nn)
        _ = ε * (c0 * S.lamMin⁻¹ ^ m * (2 * S0 + 1)) := by ring
        _ ≤ ε_bg * (c0 * S.lamMin⁻¹ ^ m * (2 * S0 + 1) + 1) := by
            have h3 : 0 ≤ c0 * S.lamMin⁻¹ ^ m * (2 * S0 + 1) :=
              mul_nonneg (mul_nonneg hc0_pos.le hlam_pow_nn) (by linarith)
            exact mul_le_mul hε_le_bg (le_add_of_nonneg_right zero_le_one) h3 hε_bg.le
        _ = S.bg.δbg := by
            have h3 : 0 ≤ c0 * S.lamMin⁻¹ ^ m * (2 * S0 + 1) :=
              mul_nonneg (mul_nonneg hc0_pos.le hlam_pow_nn) (by linarith)
            have hden : c0 * S.lamMin⁻¹ ^ m * (2 * S0 + 1) + 1 ≠ 0 :=
              (add_pos_of_nonneg_of_pos h3 zero_lt_one).ne'
            dsimp only [ε_bg]
            exact div_mul_cancel₀ S.bg.δbg hden
    · exact ⟨le_rfl, S.bg.hδbg.le⟩
  exact thm7_lower_bound_lecam_step S K hK sMin sMax hsMin n b hn hb
    δ0 x0 c0 S2m C_D K_H c_star c_lo rate ε h
    hδ0 hc0_pos hCD_pos hKH_pos hcstar_pos
    (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (min_le_left _ _) (min_le_right _ _))
    hclo_pos rfl hrate_pos (min_le_right _ _) hε_pos rfl rfl rfl rfl
    η0 (le_trans (le_max_right _ _) (by linarith))
    velPos velNeg B0 B0'
    (fun E hE => by simp only [B0', ite_eq_left hE])
    (fun E hE => by simp only [B0', ite_eq_right hE])
    hB0'_meas hB0'_bd hvelPos_fin hvelNeg_fin hspecPos hspecNeg
    hρPos_tot hρNeg_tot hρPos_mrg hρNeg_mrg
    (by filter_upwards [hShellPos] with p hp α δ; exact (hp α δ).1)
    (by filter_upwards [hShellNeg] with p hp α δ; exact (hp α δ).1)
    (fun α δ E hE => ((hSpec α δ).1 E hE).2)
    MBarHat hMBar_prob hMBar_meas

end MergingLowerBound

/-! ## Public Theorem 7 (`thm7_minimax_merging_masses`) -/

/-- Theorem 7, minimax rate for at most `K` masses without a gap, total weight in `[s₋, s₊]`, in the
experiment of Theorem 6. The error is the Wasserstein-1 distance to the normalized `λ`-marginal. An
estimator is measurable if its distance to every fixed probability measure with finite first moment
is a measurable function of the events.
(1) There is such an estimator, a probability measure on `[λ₋, λ₊]`, with expected error at most
`C_up min(1, (n^(-1/2) b^(-2K))^(1/(2K-1)))`, for all halos and backgrounds of the class.
(2) Under the envelope condition Eq. (15) every measurable estimator with finite first moment has
expected error at least `c_lo` times this rate for some halo and background of the class. -/
theorem thm7_minimax_merging_masses
    (S : MinimaxSetup) (K : ℕ) (sMin sMax : ℝ)
    (hK : 1 ≤ K) (hsMin : 0 < sMin) (hs : sMin < sMax) :
    (∃ C_up : ℝ, 0 < C_up ∧
      ∀ (n b : ℝ) (_hn : 0 < n) (hb : 0 < b) (_hb_le : b ≤ S.b0),
        ∃ MBarHat : PPPConfig → Measure ℝ,
          (∀ ω, IsProbabilityMeasure (MBarHat ω) ∧
            MBarHat ω (Set.Icc S.lamMin S.lamMax)ᶜ = 0) ∧
          (∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x : ℝ => x) μ →
            Measurable (fun ω => wasserstein1 (MBarHat ω) μ)) ∧
          ∀ ρ ∈ MergingClass S K sMin sMax b hb, ∀ B ∈ S.bg.carrier,
            let rate := min 1 ((n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) ^
              ((1 : ℝ) / (2 * (K : ℝ) - 1)))
            ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρ))
              ∂(poissonObsMeasure S b hb n ρ B) ≤ ENNReal.ofReal (C_up * rate)) ∧
    (HasOuterShellRoom S K →
      ∃ c_lo : ℝ, 0 < c_lo ∧
        ∀ (n b : ℝ) (_hn : 0 < n) (hb : 0 < b) (_hb_le : b ≤ S.b0),
          let rate := min 1 ((n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) ^
            ((1 : ℝ) / (2 * (K : ℝ) - 1)))
          ∀ MBarHat : PPPConfig → Measure ℝ,
            (∀ ω, IsProbabilityMeasure (MBarHat ω) ∧ Integrable (fun x : ℝ => x) (MBarHat ω)) →
            (∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x : ℝ => x) μ →
              Measurable (fun ω => wasserstein1 (MBarHat ω) μ)) →
            ∃ ρ ∈ MergingClass S K sMin sMax b hb, ∃ B ∈ S.bg.carrier,
              ENNReal.ofReal (c_lo * rate) ≤
                ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρ))
                  ∂(poissonObsMeasure S b hb n ρ B)) :=
  ⟨(thm7_upper_bound S K sMin sMax hK hsMin hs).imp fun _ hC => ⟨hC.1, fun n b hn hb hb_le =>
      (hC.2 n b hn hb hb_le).imp fun _ hM => ⟨hM.1, fun μ _ _ => hM.2.1 μ, hM.2.2⟩⟩,
    thm7_lower_bound S K sMin sMax hK hsMin hs⟩

end DarkMatterRotation
