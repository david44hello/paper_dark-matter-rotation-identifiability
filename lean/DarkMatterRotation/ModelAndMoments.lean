/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DarkMatterRotation.Core

/-!
# Section 2: the map from mass to `λ` and the moment identity

Proves `sec2_model_and_moment_representation`, Eq. (1).
-/

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators
open MeasureTheory

/-! ## 1. Mass–Scale Bijection and Compact Bi-Lipschitz Bounds -/

lemma lambdaOfMass_eq (mN m : ℝ) (hmN : 0 < mN) :
    lambdaOfMass mN m = 2 * mN * (m / (m + mN)) ^ 2 := by
  unfold lambdaOfMass
  have hne : mN ≠ 0 := ne_of_gt hmN
  field_simp [hne]

lemma lambdaOfMass_pos (mN m : ℝ) (hmN : 0 < mN) (hm : 0 < m) :
    0 < lambdaOfMass mN m := by
  rw [lambdaOfMass_eq mN m hmN]
  have hden : 0 < m + mN := by linarith
  positivity

lemma lambdaOfMass_lt (mN m : ℝ) (hmN : 0 < mN) (hm : 0 < m) :
    lambdaOfMass mN m < 2 * mN := by
  rw [lambdaOfMass_eq mN m hmN]
  have hden : 0 < m + mN := by linarith
  have hfrac : m / (m + mN) < 1 := (div_lt_one hden).mpr (by linarith)
  have hfrac_pos : 0 < m / (m + mN) := div_pos hm hden
  have hsq : (m / (m + mN)) ^ 2 < 1 := by nlinarith
  nlinarith

lemma lambdaOfMass_strictMonoOn (mN : ℝ) (hmN : 0 < mN) :
    StrictMonoOn (lambdaOfMass mN) (Set.Ioi 0) := by
  intro m₁ hm₁ m₂ hm₂ hlt
  rw [Set.mem_Ioi] at hm₁ hm₂
  rw [lambdaOfMass_eq mN m₁ hmN, lambdaOfMass_eq mN m₂ hmN]
  have hd1 : 0 < m₁ + mN := by linarith
  have hd2 : 0 < m₂ + mN := by linarith
  have hf1 : 0 < m₁ / (m₁ + mN) := div_pos hm₁ hd1
  have hf : m₁ / (m₁ + mN) < m₂ / (m₂ + mN) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  have hsq : (m₁ / (m₁ + mN)) ^ 2 < (m₂ / (m₂ + mN)) ^ 2 := by nlinarith
  nlinarith

lemma massOfLambda_lambdaOfMass (mN m : ℝ) (hmN : 0 < mN) (hm : 0 < m) :
    massOfLambda mN (lambdaOfMass mN m) = m := by
  unfold massOfLambda
  rw [lambdaOfMass_eq mN m hmN]
  have h2mN : (2 * mN : ℝ) ≠ 0 := by positivity
  have hden : 0 < m + mN := by linarith
  have hfrac_nonneg : 0 ≤ m / (m + mN) := div_nonneg (le_of_lt hm) (le_of_lt hden)
  have hdiv : 2 * mN * (m / (m + mN)) ^ 2 / (2 * mN) = (m / (m + mN)) ^ 2 := by
    field_simp [h2mN]
  rw [hdiv, Real.sqrt_sq hfrac_nonneg]
  dsimp only
  have h1sub : 1 - m / (m + mN) = mN / (m + mN) := by
    have hden' : m + mN ≠ 0 := ne_of_gt hden
    field_simp [hden']
    ring
  rw [h1sub]
  have hmN' : mN ≠ 0 := ne_of_gt hmN
  have hden' : m + mN ≠ 0 := ne_of_gt hden
  field_simp [hmN', hden']

lemma massOfLambda_pos (mN lam : ℝ) (hmN : 0 < mN) (hlam : 0 < lam) (hlt : lam < 2 * mN) :
    0 < massOfLambda mN lam := by
  unfold massOfLambda
  have hs_pos : 0 < Real.sqrt (lam / (2 * mN)) :=
    Real.sqrt_pos.mpr (div_pos hlam (by positivity))
  have hs_lt : Real.sqrt (lam / (2 * mN)) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    rw [one_pow, div_lt_one (by positivity)]
    exact hlt
  exact div_pos (mul_pos hmN hs_pos) (by linarith)

lemma lambdaOfMass_massOfLambda (mN lam : ℝ) (hmN : 0 < mN) (hlam : 0 < lam) (hlt : lam < 2 * mN) :
    lambdaOfMass mN (massOfLambda mN lam) = lam := by
  rw [lambdaOfMass_eq mN _ hmN]
  unfold massOfLambda
  set s := Real.sqrt (lam / (2 * mN)) with hs_def
  have hs_lt : s < 1 := by
    rw [hs_def, Real.sqrt_lt' (by norm_num), one_pow, div_lt_one (by positivity)]
    exact hlt
  have h1s : 1 - s ≠ 0 := by linarith
  have hmN' : mN ≠ 0 := ne_of_gt hmN
  have hratio : mN * s / (1 - s) / (mN * s / (1 - s) + mN) = s := by
    have hsum : mN * s / (1 - s) + mN = mN / (1 - s) := by
      field_simp [h1s]
      ring
    rw [hsum]
    field_simp [h1s, hmN']
  rw [hratio, hs_def, Real.sq_sqrt (le_of_lt (div_pos hlam (by positivity)))]
  have h2mN : (2 * mN : ℝ) ≠ 0 := by positivity
  field_simp [h2mN]

lemma massOfLambda_biLipschitz (mN lamMin lamMax : ℝ)
    (hmN : 0 < mN) (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hlamMax : lamMax < 2 * mN) :
    ∃ (c1 c2 : ℝ), 0 < c1 ∧ 0 < c2 ∧
      ∀ x ∈ Set.Icc lamMin lamMax, ∀ y ∈ Set.Icc lamMin lamMax,
        c1 * |x - y| ≤ |massOfLambda mN x - massOfLambda mN y| ∧
        |massOfLambda mN x - massOfLambda mN y| ≤ c2 * |x - y| := by
  set sMin := Real.sqrt (lamMin / (2 * mN))
  set sMax := Real.sqrt (lamMax / (2 * mN))
  have hsMin_pos : 0 < sMin := Real.sqrt_pos.mpr (div_pos hlamMin (by positivity))
  have hsMax_lt : sMax < 1 := by
    rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one (by positivity)]
    exact hlamMax
  have hsMin_le : sMin ≤ sMax :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_of_lt hlam) (by positivity))
  have hsMax_pos : 0 < sMax := lt_of_lt_of_le hsMin_pos hsMin_le
  have h1sMax_pos : 0 < 1 - sMax := by linarith
  have h1sMin_pos : 0 < 1 - sMin := by linarith
  refine ⟨(4 * sMax * (1 - sMin) ^ 2)⁻¹, (4 * sMin * (1 - sMax) ^ 2)⁻¹,
    by positivity, by positivity, ?_⟩
  intro x hx y hy
  set sx := Real.sqrt (x / (2 * mN))
  set sy := Real.sqrt (y / (2 * mN))
  have hsx_ge : sMin ≤ sx :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hx.1 (by positivity))
  have hsx_le : sx ≤ sMax :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hx.2 (by positivity))
  have hsy_ge : sMin ≤ sy :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hy.1 (by positivity))
  have hsy_le : sy ≤ sMax :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hy.2 (by positivity))
  have hsx_pos : 0 < sx := lt_of_lt_of_le hsMin_pos hsx_ge
  have hsy_pos : 0 < sy := lt_of_lt_of_le hsMin_pos hsy_ge
  have h1sx_pos : 0 < 1 - sx := by linarith
  have h1sy_pos : 0 < 1 - sy := by linarith
  have hdiff : massOfLambda mN x - massOfLambda mN y =
      (x - y) / (2 * (sx + sy) * (1 - sx) * (1 - sy)) := by
    unfold massOfLambda
    change mN * sx / (1 - sx) - mN * sy / (1 - sy) =
      (x - y) / (2 * (sx + sy) * (1 - sx) * (1 - sy))
    have hsqx : sx ^ 2 = x / (2 * mN) := Real.sq_sqrt (div_nonneg (by linarith [hx.1]) (by positivity))
    have hsqy : sy ^ 2 = y / (2 * mN) := Real.sq_sqrt (div_nonneg (by linarith [hy.1]) (by positivity))
    have hxy : x - y = 2 * mN * ((sx - sy) * (sx + sy)) := by
      have hsub : sx ^ 2 - sy ^ 2 = (x - y) / (2 * mN) := by rw [hsqx, hsqy]; ring
      have h2mN : (2 * mN : ℝ) ≠ 0 := by positivity
      field_simp [h2mN] at hsub ⊢
      linarith [hsub]
    rw [hxy]
    have h1 : 1 - sx ≠ 0 := ne_of_gt h1sx_pos
    have h2 : 1 - sy ≠ 0 := ne_of_gt h1sy_pos
    have h3 : sx + sy ≠ 0 := by linarith
    field_simp [h1, h2, h3]
    ring
  set denom := 2 * (sx + sy) * (1 - sx) * (1 - sy)
  have hdenom_pos : 0 < denom := by positivity
  have hdenom_lo : 4 * sMin * (1 - sMax) ^ 2 ≤ denom := by
    have hsum : 2 * sMin ≤ sx + sy := by linarith
    have hp1 : 1 - sMax ≤ 1 - sx := by linarith
    have hp2 : 1 - sMax ≤ 1 - sy := by linarith
    have hprod : (1 - sMax) ^ 2 ≤ (1 - sx) * (1 - sy) := by
      rw [sq]
      exact mul_le_mul hp1 hp2 (le_of_lt h1sMax_pos) (le_of_lt h1sx_pos)
    have hstep := mul_le_mul hsum hprod (sq_nonneg (1 - sMax)) (by linarith)
    nlinarith [hstep]
  have hdenom_hi : denom ≤ 4 * sMax * (1 - sMin) ^ 2 := by
    have hsum : sx + sy ≤ 2 * sMax := by linarith
    have hp1 : 1 - sx ≤ 1 - sMin := by linarith
    have hp2 : 1 - sy ≤ 1 - sMin := by linarith
    have hprod : (1 - sx) * (1 - sy) ≤ (1 - sMin) ^ 2 := by
      rw [sq]
      exact mul_le_mul hp1 hp2 (le_of_lt h1sy_pos) (le_of_lt h1sMin_pos)
    have hstep := mul_le_mul hsum hprod (mul_nonneg (le_of_lt h1sx_pos) (le_of_lt h1sy_pos))
      (by positivity)
    nlinarith [hstep]
  rw [hdiff, abs_div, abs_of_pos hdenom_pos]
  constructor
  · rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (by positivity) hdenom_pos).mpr hdenom_hi) (abs_nonneg _)
  · rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ hdenom_pos (by positivity)).mpr hdenom_lo) (abs_nonneg _)

/-! ## 2. Zero-Threshold Weighted Recoil-Moment Identity (Eq. (1)) -/

lemma recoilKernel_nonneg (E q : ℝ) : 0 ≤ recoilKernel E q := by
  unfold recoilKernel
  split_ifs
  · positivity
  · exact le_rfl

lemma recoilKernel_le_inv_sqrt (E q : ℝ) (hE : 0 < E) :
    recoilKernel E q ≤ (Real.sqrt E)⁻¹ := by
  unfold recoilKernel
  split_ifs with h
  · exact (inv_le_inv₀ (Real.sqrt_pos.mpr h.1) (Real.sqrt_pos.mpr hE)).mpr
      (Real.sqrt_le_sqrt h.2.2)
  · positivity

lemma measurable_recoilKernel : Measurable (Function.uncurry recoilKernel) := by
  unfold Function.uncurry recoilKernel
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd))
  · exact (Real.continuous_sqrt.measurable.comp measurable_snd).inv

/-- Exact 1D weighted kernel moment `(k + 1/2) ∫_0^U E^{k - 1/2} K(E, q) dE = q^k` for `k ≥ 1`
and `0 ≤ q ≤ U`. -/
lemma recoilKernel_moment (U q : ℝ) (k : ℕ) (hk : 1 ≤ k) (hq0 : 0 ≤ q) (hqU : q ≤ U) :
    ((k : ℝ) + 1 / 2) * ∫ E in (0 : ℝ)..U, E ^ ((k : ℝ) - 1 / 2) * recoilKernel E q = q ^ k := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · simp [recoilKernel, zero_pow (by omega : k ≠ 0)]
  · have hU0 : 0 ≤ U := le_trans hq0 hqU
    rw [intervalIntegral.integral_of_le hU0]
    have hsplit : Set.Ioc 0 U = Set.Ioc 0 q ∪ Set.Ioc q U :=
      (Set.Ioc_union_Ioc_eq_Ioc hq0 hqU).symm
    have hdisj : Disjoint (Set.Ioc 0 q) (Set.Ioc q U) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hint1 : IntegrableOn (fun E : ℝ => E ^ ((k : ℝ) - 1 / 2) * recoilKernel E q)
        (Set.Ioc 0 q) volume := by
      have hEq : Set.EqOn (fun E : ℝ => E ^ ((k : ℝ) - 1 / 2) * recoilKernel E q)
          (fun E : ℝ => E ^ ((k : ℝ) - 1 / 2) * (Real.sqrt q)⁻¹) (Set.Ioc 0 q) := by
        intro E hE
        simp only [recoilKernel, hq_pos, hE.1, hE.2, and_self, ↓reduceIte]
      refine (IntegrableOn.congr_fun ?_ hEq.symm measurableSet_Ioc)
      have hcont : ContinuousOn (fun E : ℝ => E ^ ((k : ℝ) - 1 / 2) * (Real.sqrt q)⁻¹)
          (Set.Icc 0 q) := by
        refine (ContinuousOn.rpow_const continuousOn_id fun E _ => Or.inr ?_).mul continuousOn_const
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun E : ℝ => E ^ ((k : ℝ) - 1 / 2) * recoilKernel E q)
        (Set.Ioc q U) volume := by
      have hEq : Set.EqOn (fun E : ℝ => E ^ ((k : ℝ) - 1 / 2) * recoilKernel E q)
          (fun _ => (0 : ℝ)) (Set.Ioc q U) := by
        intro E hE
        have hnot : ¬ (E ≤ q) := not_le.mpr hE.1
        simp [recoilKernel, hnot]
      exact (integrableOn_zero).congr_fun hEq.symm measurableSet_Ioc
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
    have hzero : ∫ E in Set.Ioc q U, E ^ ((k : ℝ) - 1 / 2) * recoilKernel E q = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun E hE => ?_
      have hnot : ¬ (E ≤ q) := not_le.mpr hE.1
      simp [recoilKernel, hnot]
    rw [hzero, add_zero]
    have hEq1 : Set.EqOn (fun E : ℝ => E ^ ((k : ℝ) - 1 / 2) * recoilKernel E q)
        (fun E : ℝ => E ^ ((k : ℝ) - 1 / 2) * (Real.sqrt q)⁻¹) (Set.Ioc 0 q) := by
      intro E hE
      simp only [recoilKernel, hq_pos, hE.1, hE.2, and_self, ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioc hEq1, integral_mul_const,
      ← intervalIntegral.integral_of_le (le_of_lt hq_pos)]
    have hexp : (-1 : ℝ) < (k : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [integral_rpow (Or.inl hexp)]
    have hzero_pow : (0 : ℝ) ^ ((k : ℝ) - 1 / 2 + 1) = 0 := by
      apply Real.zero_rpow
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [hzero_pow, sub_zero]
    have hdenom : (k : ℝ) - 1 / 2 + 1 = (k : ℝ) + 1 / 2 := by ring
    rw [hdenom]
    have hne : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [show ((k : ℝ) + 1 / 2) * (q ^ ((k : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2) * (Real.sqrt q)⁻¹) =
        q ^ ((k : ℝ) + 1 / 2) * (Real.sqrt q)⁻¹ by field_simp [hne]]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hq_pos),
      ← Real.rpow_add hq_pos]
    have hadd : (k : ℝ) + 1 / 2 + -(1 / 2 : ℝ) = (k : ℝ) := by ring
    rw [hadd, Real.rpow_natCast]

lemma endpoint_le_cover {lamMin lamMax V U : ℝ} {c : Vec3} {p : ℝ × Vec3}
    (hlamMin : 0 < lamMin) (hU : lamMax * (V + ‖c‖) ^ 2 ≤ U)
    (hp : p ∈ Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V) :
    0 ≤ p.1 * ‖p.2 - c‖ ^ 2 ∧ p.1 * ‖p.2 - c‖ ^ 2 ≤ U := by
  have hlam_pos : 0 < p.1 := lt_of_lt_of_le hlamMin hp.1.1
  have hv : ‖p.2‖ ≤ V := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
  have hnorm : ‖p.2 - c‖ ≤ V + ‖c‖ := by
    calc ‖p.2 - c‖ ≤ ‖p.2‖ + ‖c‖ := norm_sub_le p.2 c
      _ ≤ V + ‖c‖ := by linarith
  have hsq : ‖p.2 - c‖ ^ 2 ≤ (V + ‖c‖) ^ 2 := by
    nlinarith [norm_nonneg (p.2 - c)]
  refine ⟨by positivity, ?_⟩
  calc p.1 * ‖p.2 - c‖ ^ 2 ≤ lamMax * (V + ‖c‖) ^ 2 :=
        mul_le_mul hp.1.2 hsq (sq_nonneg _) (by linarith [hp.1.2, hlam_pos])
    _ ≤ U := hU

/-- Zero-threshold weighted recoil-moment identity (Eq. (1)). -/
lemma recoilMoment_eq (lamMin lamMax V U : ℝ) (ρ : Measure (ℝ × Vec3)) (B : ℝ → ℝ) (c : Vec3)
    (k : ℕ) (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V) (hk : 1 ≤ k)
    (hU : lamMax * (V + ‖c‖) ^ 2 ≤ U)
    (hρ : IsCompactJointMeasure lamMin lamMax V ρ)
    (hB : IntegrableOn B (Set.Icc 0 U) volume) :
    recoilMoment U k (fun E => recoilSpectrum B ρ E c) =
      recoilMoment U k B + ∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ := by
  have : IsFiniteMeasure ρ := hρ.isFinite
  have hlamMax_pos : 0 < lamMax := lt_trans hlamMin hlam
  have hU0 : 0 ≤ U := by
    have : 0 ≤ lamMax * (V + ‖c‖) ^ 2 := by positivity
    linarith
  set μE : Measure ℝ := volume.restrict (Set.Ioc 0 U)
  have : IsFiniteMeasure μE := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let g : ℝ × (ℝ × Vec3) → ℝ :=
    fun x => x.1 ^ ((k : ℝ) - 1 / 2) * recoilKernel x.1 (x.2.1 * ‖x.2.2 - c‖ ^ 2)
  have hg_meas : Measurable g := by
    refine (measurable_fst.pow_const _).mul ?_
    refine measurable_recoilKernel.comp (measurable_fst.prodMk ?_)
    exact (measurable_fst.comp measurable_snd).mul
      (((continuous_id.sub continuous_const).norm.pow 2).measurable.comp
        (measurable_snd.comp measurable_snd))
  have hg_int : Integrable g (μE.prod ρ) := by
    refine Integrable.mono' (integrable_const ((max 1 U) ^ k)) hg_meas.aestronglyMeasurable ?_
    have hfst : ∀ᵐ x ∂(μE.prod ρ), x.1 ∈ Set.Ioc 0 U :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hfst] with x hx
    have hE0 : 0 < x.1 := hx.1
    have hEU : x.1 ≤ U := hx.2
    have hnonneg : 0 ≤ g x := mul_nonneg (Real.rpow_nonneg (le_of_lt hE0) _) (recoilKernel_nonneg _ _)
    rw [Real.norm_of_nonneg hnonneg]
    calc x.1 ^ ((k : ℝ) - 1 / 2) * recoilKernel x.1 (x.2.1 * ‖x.2.2 - c‖ ^ 2)
        ≤ x.1 ^ ((k : ℝ) - 1 / 2) * (Real.sqrt x.1)⁻¹ :=
          mul_le_mul_of_nonneg_left (recoilKernel_le_inv_sqrt _ _ hE0)
            (Real.rpow_nonneg (le_of_lt hE0) _)
      _ = x.1 ^ ((k : ℝ) - 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hE0), ← Real.rpow_add hE0]
          ring_nf
      _ ≤ (max 1 U) ^ ((k : ℝ) - 1) := by
          refine Real.rpow_le_rpow (le_of_lt hE0) (le_trans hEU (le_max_right 1 U)) ?_
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
      _ ≤ (max 1 U) ^ (k : ℝ) := by
          exact Real.rpow_le_rpow_of_exponent_le (le_max_left 1 U) (by linarith)
      _ = (max 1 U) ^ k := Real.rpow_natCast _ _
  have hB_int : Integrable (fun E => E ^ ((k : ℝ) - 1 / 2) * B E) μE := by
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hcont : ContinuousOn (fun E : ℝ => E ^ ((k : ℝ) - 1 / 2)) (Set.Icc 0 U) :=
      ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)
    have hbdd : ∃ M, ∀ E ∈ Set.Icc 0 U, ‖E ^ ((k : ℝ) - 1 / 2)‖ ≤ M := by
      refine ⟨(max 1 U) ^ k, fun E hE => ?_⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hE.1 _)]
      calc E ^ ((k : ℝ) - 1 / 2)
          ≤ (max 1 U) ^ ((k : ℝ) - 1 / 2) :=
            Real.rpow_le_rpow hE.1 (le_trans hE.2 (le_max_right 1 U)) (by linarith)
        _ ≤ (max 1 U) ^ (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_max_left 1 U) (by linarith)
        _ = (max 1 U) ^ k := Real.rpow_natCast _ _
    rcases hbdd with ⟨M, hM⟩
    refine (hB.mono_set Set.Ioc_subset_Icc_self).bdd_mul (c := M) ?_ ?_
    · exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
      exact hM E (Set.Ioc_subset_Icc_self hE)
  have hS_int : Integrable (fun E => ∫ p, g (E, p) ∂ρ) μE := hg_int.integral_prod_left
  unfold recoilMoment recoilSpectrum
  rw [intervalIntegral.integral_of_le hU0, intervalIntegral.integral_of_le hU0]
  have hsplit_fn : (fun E => E ^ ((k : ℝ) - 1 / 2) *
      (B E + ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ)) =
      (fun E => E ^ ((k : ℝ) - 1 / 2) * B E + ∫ p, g (E, p) ∂ρ) := by
    funext E
    rw [mul_add, ← integral_const_mul]
  rw [hsplit_fn, integral_add hB_int hS_int, mul_add]
  congr 1
  rw [integral_integral_swap hg_int, ← integral_const_mul]
  have hae : ∀ᵐ p ∂ρ, p ∈ Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V :=
    ae_iff.mpr hρ.support_subset
  refine integral_congr_ae ?_
  filter_upwards [hae] with p hp
  have hcov := endpoint_le_cover hlamMin hU hp
  rw [← intervalIntegral.integral_of_le hU0]
  exact recoilKernel_moment U (p.1 * ‖p.2 - c‖ ^ 2) k hk hcov.1 hcov.2

/-- Section 2, model and moment identity, Eq. (1).
(1) For `m_N > 0` the map `m ↦ λ(m)` is strictly increasing on `(0, ∞)` with values in
`(0, 2 m_N)`, `massOfLambda` is its inverse on `(0, 2 m_N)`, and this inverse is bi-Lipschitz on
every compact interval in `(0, 2 m_N)`.
(2) For a finite joint measure `ρ` on `[λ₋, λ₊] × {‖v‖ ≤ V}`, a background `B` that is integrable
on `[0, U]`, an energy limit `U ≥ λ₊ (V + ‖c‖)²` and `k ≥ 1`, the weighted moment of the spectrum
at `c` is the one of `B` plus `∫ (λ ‖v - c‖²)^k dρ`. -/
theorem sec2_model_and_moment_representation :
    (∀ (mN : ℝ), 0 < mN →
      StrictMonoOn (lambdaOfMass mN) (Set.Ioi 0) ∧
      (∀ m, 0 < m → 0 < lambdaOfMass mN m ∧ lambdaOfMass mN m < 2 * mN ∧
        massOfLambda mN (lambdaOfMass mN m) = m) ∧
      (∀ lam, 0 < lam → lam < 2 * mN →
        0 < massOfLambda mN lam ∧ lambdaOfMass mN (massOfLambda mN lam) = lam) ∧
      (∀ lamMin lamMax, 0 < lamMin → lamMin < lamMax → lamMax < 2 * mN →
        ∃ (c1 c2 : ℝ), 0 < c1 ∧ 0 < c2 ∧
          ∀ x ∈ Set.Icc lamMin lamMax, ∀ y ∈ Set.Icc lamMin lamMax,
            c1 * |x - y| ≤ |massOfLambda mN x - massOfLambda mN y| ∧
            |massOfLambda mN x - massOfLambda mN y| ≤ c2 * |x - y|)) ∧
    (∀ (lamMin lamMax V U : ℝ) (ρ : Measure (ℝ × Vec3)) (B : ℝ → ℝ) (c : Vec3) (k : ℕ),
      0 < lamMin → lamMin < lamMax → 0 < V → 1 ≤ k →
      lamMax * (V + ‖c‖) ^ 2 ≤ U →
      IsCompactJointMeasure lamMin lamMax V ρ →
      IntegrableOn B (Set.Icc 0 U) volume →
      recoilMoment U k (fun E => recoilSpectrum B ρ E c) =
        recoilMoment U k B + ∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ) := by
  refine ⟨fun mN hmN => ?_, fun lamMin lamMax V U ρ B c k hlamMin hlam hV hk hU hρ hB =>
    recoilMoment_eq lamMin lamMax V U ρ B c k hlamMin hlam hV hk hU hρ hB⟩
  exact ⟨lambdaOfMass_strictMonoOn mN hmN,
    fun m hm => ⟨lambdaOfMass_pos mN m hmN hm, lambdaOfMass_lt mN m hmN hm,
      massOfLambda_lambdaOfMass mN m hmN hm⟩,
    fun lam hlam hlt => ⟨massOfLambda_pos mN lam hmN hlam hlt,
      lambdaOfMass_massOfLambda mN lam hmN hlam hlt⟩,
    fun lamMin lamMax hlamMin hlam hlamMax =>
      massOfLambda_biLipschitz mN lamMin lamMax hmN hlamMin hlam hlamMax⟩

end DarkMatterRotation
