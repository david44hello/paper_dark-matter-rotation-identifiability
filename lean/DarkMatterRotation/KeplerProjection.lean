/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DarkMatterRotation.TwoCycleIdentifiability

/-!
# Section 3.2: Additive Periodic Backgrounds and Nonuniform Orbital Clocks (Theorem 2)

Proves `thm2_kepler_periodic_identifiability` (Theorem 2 and Eq. (4)):
1. Parseval bridge `hasSum_sq_fourierCoeff2Pi` for continuous `2π`-periodic functions on `ℝ`,
   plus Fourier integration by parts on `[0, 2π]`.
2. For any smooth non-affine degree-one orbital clock `M`, proves `A(M) > 1`, `D_M > 0`,
   strict positivity of the orthogonal residual `r_{k,κ} = (I - Π_k) g_κ`, exact harmonic recovery
   under `keplerProj M k κ l`, Parseval tail lower bound
   `‖r_{k,κ}‖₂ ≥ max(0, A(M) - (k/κ)²) / √D_M`, and uniform `O_M(1)` fixed-deficit operator-norm
   bound along `κ = k - q'`.
3. Full mass-marginal, finite-mixture, and total-background identification under arbitrary additive
   annual, sidereal, and mean-solar periodic backgrounds for both affine (`C_-`) and non-affine
   (`C_±`) smooth degree-one clocks.
-/

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators Classical
open MeasureTheory

/-! ## 1. `2π`-Periodic Fourier Analysis & Parseval Bridge -/

lemma two_pi_pos_fact : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

lemma fourier_apply_twoPi (n : ℤ) (x : ℝ) :
    (fourier (T := 2 * Real.pi) n (x : AddCircle (2 * Real.pi)) : ℂ) =
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  have : Fact (0 < (2 * Real.pi : ℝ)) := two_pi_pos_fact
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  push_cast
  field_simp [hpi]

/-- Parseval identity for continuous `2π`-periodic functions `f : ℝ → ℂ`. -/
lemma hasSum_sq_fourierCoeff2Pi {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    HasSum (fun j : ℤ => ‖fourierCoeff2Pi f j‖ ^ 2) (l2NormSq2Pi f) := by
  have : Fact (0 < (2 * Real.pi : ℝ)) := two_pi_pos_fact
  let flift : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hf_per.lift, continuous_coinduced_dom.mpr hf_cont⟩
  let fLp := ContinuousMap.toLp (2 : ENNReal) AddCircle.haarAddCircle ℂ flift
  have hparseval := hasSum_sq_fourierCoeff (T := 2 * Real.pi) fLp
  have hcoeff : ∀ j : ℤ, fourierCoeff (↑fLp) j = fourierCoeff2Pi f j := by
    intro j
    rw [fourierCoeff_toLp, fourierCoeff_eq_intervalIntegral (a := 0)]
    simp only [zero_add, one_div, smul_eq_mul, fourier_apply_twoPi, Int.cast_neg]
    unfold fourierCoeff2Pi
    have hinv : (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; rfl
    rw [Complex.real_smul, hinv]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hval : flift (x : AddCircle (2 * Real.pi)) = f x := rfl
    rw [hval]
    have hexp : Complex.exp (Complex.I * -(j : ℂ) * (x : ℂ)) =
        Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ)) := by congr 1; ring
    rw [hexp, mul_comm]
  have hnorm : ∫ t : AddCircle (2 * Real.pi), ‖(↑fLp : AddCircle (2 * Real.pi) → ℂ) t‖ ^ 2
      ∂AddCircle.haarAddCircle = l2NormSq2Pi f := by
    have hae : (fun t : AddCircle (2 * Real.pi) => ‖(↑fLp : AddCircle (2 * Real.pi) → ℂ) t‖ ^ 2) =ᵐ[AddCircle.haarAddCircle]
        (fun t => ‖flift t‖ ^ 2) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ENNReal))
        (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) flift] with t ht
      rw [ht]
    rw [integral_congr_ae hae, AddCircle.integral_haarAddCircle (f := fun t => ‖flift t‖ ^ 2),
      smul_eq_mul, ← AddCircle.integral_preimage (2 * Real.pi) 0 (fun t => ‖flift t‖ ^ 2),
      zero_add, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rfl
  simpa only [hcoeff, hnorm] using hparseval

/-- Basic orthogonality of `e^{i n α}` on `[0, 2π]`. -/
lemma integral_exp_int_twoPi (n : ℤ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (α : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hne : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hprim : ∀ θ : ℝ, HasDerivAt (fun x : ℝ =>
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) / (Complex.I * (n : ℂ)))
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) θ := by
      intro θ
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (n : ℂ) * (x : ℂ)) (Complex.I * (n : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (n : ℂ))
      convert (h1.cexp).div_const (Complex.I * (n : ℂ)) using 1
      field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hprim θ)
      (Continuous.intervalIntegrable
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) _ _)]
    have hper : Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I)
        by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

lemma fourierCoeff2Pi_exp (m l : ℤ) :
    fourierCoeff2Pi (fun α : ℝ => Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) l =
      if m = l then 1 else 0 := by
  unfold fourierCoeff2Pi
  have hcomb : ∀ α : ℝ, Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
      Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
      Complex.exp (Complex.I * ((m - l : ℤ) : ℂ) * (α : ℂ)) := by
    intro α; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hcomb, integral_exp_int_twoPi (m - l)]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  by_cases hml : m = l
  · subst hml; simp only [sub_self, ↓reduceIte]; exact inv_mul_cancel₀ hpi
  · have hne : m - l ≠ 0 := sub_ne_zero.mpr hml
    simp [hml, hne]

lemma fourierCoeff2Pi_const (c : ℂ) (l : ℤ) :
    fourierCoeff2Pi (fun _ => c) l = if l = 0 then c else 0 := by
  unfold fourierCoeff2Pi
  rw [intervalIntegral.integral_const_mul, mul_left_comm]
  have h1 : (2 * Real.pi : ℂ)⁻¹ *
      ∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
      if l = 0 then 1 else 0 := by
    have he := fourierCoeff2Pi_exp 0 l
    unfold fourierCoeff2Pi at he
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at he
    rw [he]
    by_cases hl : l = 0
    · subst hl; simp
    · simp [hl, Ne.symm hl]
  rw [h1]
  split_ifs <;> simp

/-- Integration by parts for Fourier coefficients of `C¹` `2π`-periodic functions `f : ℝ → ℂ`. -/
lemma fourierCoeff2Pi_deriv {f : ℝ → ℂ} (hf_c1 : ContDiff ℝ 1 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (j : ℤ) :
    fourierCoeff2Pi (deriv f) j = Complex.I * (j : ℂ) * fourierCoeff2Pi f j := by
  unfold fourierCoeff2Pi
  have hprod : ∀ x : ℝ, HasDerivAt
      (fun t => f t * Complex.exp (-Complex.I * (j : ℂ) * (t : ℂ)))
      (deriv f x * Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ)) +
        f x * ((-Complex.I * (j : ℂ)) * Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ)))) x := by
    intro x
    have hf' : HasDerivAt f (deriv f x) x := (hf_c1.differentiable (by norm_num) x).hasDerivAt
    have he' : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (j : ℂ) * (t : ℂ)))
        ((-Complex.I * (j : ℂ)) * Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ))) x := by
      have hlin : HasDerivAt (fun t : ℝ => -Complex.I * (j : ℂ) * (t : ℂ)) (-Complex.I * (j : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (j : ℂ))
      simpa [mul_comm] using hlin.cexp
    exact hf'.mul he'
  have hint1 : IntervalIntegrable (fun x : ℝ => deriv f x * Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ)))
      volume 0 (2 * Real.pi) :=
    ((hf_c1.continuous_deriv (by norm_num)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ =>
      f x * ((-Complex.I * (j : ℂ)) * Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ))))
      volume 0 (2 * Real.pi) :=
    (hf_c1.continuous.mul (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprod x) (hint1.add hint2)
  have hper_e : Complex.exp (-Complex.I * (j : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show -Complex.I * (j : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have hper_f : f (2 * Real.pi) = f 0 := by simpa using hf_per 0
  rw [hper_f, hper_e, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self] at hftc
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hpull : ∫ x in (0 : ℝ)..(2 * Real.pi),
      f x * ((-Complex.I * (j : ℂ)) * Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ))) =
      (-Complex.I * (j : ℂ)) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        f x * Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => by ring
  rw [hpull] at hftc
  have hsolve : ∫ x in (0 : ℝ)..(2 * Real.pi),
      deriv f x * Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ)) =
      Complex.I * (j : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        f x * Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ)) := by
    linear_combination hftc
  rw [hsolve]
  ring

/-! ## 2. Non-Affine Clock Properties, Residual Positivity, and Parseval Tail Bound -/

lemma smoothDegreeOneLift_deriv_periodic {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M) :
    Function.Periodic (deriv M) (2 * Real.pi) := by
  intro α
  have hshift : (fun t => M (t + 2 * Real.pi)) = fun t => M t + 2 * Real.pi :=
    funext hM.degOne
  have h1 : deriv (fun t => M (t + 2 * Real.pi)) α = deriv M (α + 2 * Real.pi) := by
    have hd : HasDerivAt M (deriv M (α + 2 * Real.pi)) (α + 2 * Real.pi) :=
      (hM.smooth.differentiable (by simp) _).hasDerivAt
    have ht : HasDerivAt (fun t : ℝ => t + 2 * Real.pi) 1 α := by
      simpa using (hasDerivAt_id α).add_const (2 * Real.pi)
    have hcomp : HasDerivAt (fun t : ℝ => M (t + 2 * Real.pi)) (deriv M (α + 2 * Real.pi) * 1) α :=
      hd.comp α ht
    simpa using hcomp.deriv
  have h2 : deriv (fun t => M t + 2 * Real.pi) α = deriv M α := by
    have hd : HasDerivAt M (deriv M α) α := (hM.smooth.differentiable (by simp) α).hasDerivAt
    exact (hd.add_const (2 * Real.pi)).deriv
  rw [← h1, hshift, h2]

lemma smoothDegreeOneLift_avg_deriv {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M) :
    (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), deriv M α = 1 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hM.smooth.differentiable (by simp) x).hasDerivAt)
    ((hM.smooth.continuous_deriv (by simp)).intervalIntegrable 0 (2 * Real.pi))
  rw [hftc, show M (2 * Real.pi) = M 0 + 2 * Real.pi by simpa using hM.degOne 0, add_sub_cancel_left]
  field_simp [ne_of_gt Real.pi_pos]

lemma clockA_gt_one {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M)
    (hnonaff : ∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂) :
    1 < clockA M := by
  have hper := smoothDegreeOneLift_deriv_periodic hM
  have hcont : Continuous (deriv M) := hM.smooth.continuous_deriv (by simp)
  have hex : ∃ α₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), deriv M α₀ ≠ 1 := by
    obtain ⟨α₁, α₂, hne⟩ := hnonaff
    have hnot1 : deriv M α₁ ≠ 1 ∨ deriv M α₂ ≠ 1 := by
      by_contra h; push Not at h; exact hne (h.1.trans h.2.symm)
    have hshift_in : ∀ α : ℝ, ∃ β ∈ Set.Icc (0 : ℝ) (2 * Real.pi), deriv M β = deriv M α := by
      intro α
      set k : ℤ := ⌊α / (2 * Real.pi)⌋
      refine ⟨α - (k : ℝ) * (2 * Real.pi), ?_, ?_⟩
      · have hpi : 0 < 2 * Real.pi := by positivity
        have hlo : (k : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le _
        have hhi : α / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        rw [le_div_iff₀ hpi] at hlo
        rw [div_lt_iff₀ hpi] at hhi
        constructor <;> linarith
      · have hperZ := hper.int_mul (-k) α
        simpa [sub_eq_add_neg, neg_mul] using hperZ
    rcases hnot1 with h1 | h2
    · obtain ⟨β, hβ, hβeq⟩ := hshift_in α₁; exact ⟨β, hβ, hβeq ▸ h1⟩
    · obtain ⟨β, hβ, hβeq⟩ := hshift_in α₂; exact ⟨β, hβ, hβeq ▸ h2⟩
  obtain ⟨α₀, hα₀_mem, hα₀_ne⟩ := hex
  have hsq_pos : 0 < (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), (deriv M α - 1) ^ 2 := by
    refine mul_pos (by positivity) ?_
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hcont_sq : Continuous (fun α => (deriv M α - 1) ^ 2) := (hcont.sub continuous_const).pow 2
    have hval_pos : 0 < (deriv M α₀ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hα₀_ne)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_sq.continuousAt (x := α₀))
      ((deriv M α₀ - 1) ^ 2 / 2) (half_pos hval_pos)
    -- Pick a subinterval [a, b] ⊆ [0, 2π] around α₀ of positive length where (M' - 1)² ≥ val/2
    set a := max 0 (α₀ - δ / 2)
    set b := min (2 * Real.pi) (α₀ + δ / 2)
    have hab : a < b := by
      dsimp only [a, b]
      have hpi : 0 < 2 * Real.pi := by positivity
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨hpi, by linarith [hα₀_mem.2]⟩, ⟨by linarith [hα₀_mem.1], by linarith⟩⟩
    have hsub : Set.Ioc a b ⊆ Set.Ioc 0 (2 * Real.pi) := fun x hx =>
      ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩
    have hlower : ∀ x ∈ Set.Ioc a b, (deriv M α₀ - 1) ^ 2 / 2 ≤ (deriv M x - 1) ^ 2 := by
      intro x hx
      have hdist : dist x α₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hx1 : α₀ - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
        have hx2 : x ≤ α₀ + δ / 2 := le_trans hx.2 (min_le_right _ _)
        constructor <;> linarith
      have hclose := hδ hdist
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    have hint_all : IntegrableOn (fun α => (deriv M α - 1) ^ 2) (Set.Ioc 0 (2 * Real.pi)) volume :=
      (hcont_sq.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc 0 < (b - a) * ((deriv M α₀ - 1) ^ 2 / 2) := mul_pos (sub_pos.mpr hab) (half_pos hval_pos)
      _ = ∫ _ in Set.Ioc a b, ((deriv M α₀ - 1) ^ 2 / 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (le_of_lt (sub_pos.mpr hab))]
      _ ≤ ∫ α in Set.Ioc a b, (deriv M α - 1) ^ 2 :=
          setIntegral_mono_on (integrableOn_const (by simp)) (hint_all.mono_set hsub)
            measurableSet_Ioc hlower
      _ ≤ ∫ α in Set.Ioc 0 (2 * Real.pi), (deriv M α - 1) ^ 2 :=
          setIntegral_mono_set hint_all (Filter.Eventually.of_forall fun α => sq_nonneg _)
            (Filter.Eventually.of_forall hsub)
  have havg := smoothDegreeOneLift_avg_deriv hM
  have hexpand : ∫ α in (0 : ℝ)..(2 * Real.pi), (deriv M α - 1) ^ 2 =
      (∫ α in (0 : ℝ)..(2 * Real.pi), (deriv M α) ^ 2) -
      2 * (∫ α in (0 : ℝ)..(2 * Real.pi), deriv M α) +
      ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
    have h1 : IntervalIntegrable (fun α => (deriv M α) ^ 2) volume 0 (2 * Real.pi) :=
      (hcont.pow 2).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun α => 2 * deriv M α) volume 0 (2 * Real.pi) :=
      (continuous_const.mul hcont).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hfn : (fun α => (deriv M α - 1) ^ 2) = fun α => ((deriv M α) ^ 2 - 2 * deriv M α) + 1 := by
      funext α; ring
    rw [hfn, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hval : (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), (deriv M α - 1) ^ 2 = clockA M - 1 := by
    rw [hexpand]
    unfold clockA
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    have hI : ∫ α in (0 : ℝ)..(2 * Real.pi), deriv M α = 2 * Real.pi := by
      have := congr_arg ((2 * Real.pi) * ·) havg
      field_simp [hpi] at this
      linarith
    rw [hI]
    field_simp [hpi]
    ring
  linarith

lemma clockDM_pos {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M) :
    0 < clockDM M := by
  unfold clockDM
  refine mul_pos (by positivity) ?_
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hcont : Continuous (fun α => (deriv M α) ^ 4 + (deriv (deriv M) α) ^ 2) :=
    ((hM.smooth.continuous_deriv (by simp)).pow 4).add
      ((hM.smooth.continuous_iteratedDeriv 2 (by simp) |>.congr fun x => by
        rw [iteratedDeriv_succ, iteratedDeriv_one]).pow 2)
  have hpos0 : 0 < (deriv M 0) ^ 4 + (deriv (deriv M) 0) ^ 2 := by
    have := hM.derivPos 0; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0))
    (((deriv M 0) ^ 4 + (deriv (deriv M) 0) ^ 2) / 2) (half_pos hpos0)
  set b := min (2 * Real.pi) (δ / 2)
  have hb : 0 < b := lt_min (by positivity) (half_pos hδ_pos)
  have hsub : Set.Ioc 0 b ⊆ Set.Ioc 0 (2 * Real.pi) := fun x hx => ⟨hx.1, le_trans hx.2 (min_le_left _ _)⟩
  have hint_all : IntegrableOn (fun α => (deriv M α) ^ 4 + (deriv (deriv M) α) ^ 2)
      (Set.Ioc 0 (2 * Real.pi)) volume :=
    (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  calc 0 < b * (((deriv M 0) ^ 4 + (deriv (deriv M) 0) ^ 2) / 2) := mul_pos hb (half_pos hpos0)
    _ = ∫ _ in Set.Ioc 0 b, (((deriv M 0) ^ 4 + (deriv (deriv M) 0) ^ 2) / 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (le_of_lt hb)]
    _ ≤ ∫ α in Set.Ioc 0 b, ((deriv M α) ^ 4 + (deriv (deriv M) α) ^ 2) :=
        setIntegral_mono_on (integrableOn_const (by simp)) (hint_all.mono_set hsub)
          measurableSet_Ioc fun x hx => by
            have hdist : dist x 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
              exact lt_of_le_of_lt (le_trans hx.2 (min_le_right _ _)) (by linarith)
            have hclose := hδ hdist
            rw [Real.dist_eq, abs_lt] at hclose
            linarith
    _ ≤ ∫ α in Set.Ioc 0 (2 * Real.pi), ((deriv M α) ^ 4 + (deriv (deriv M) α) ^ 2) :=
        setIntegral_mono_set hint_all
          (Filter.Eventually.of_forall fun α => by positivity)
          (Filter.Eventually.of_forall hsub)

lemma clockHarmonic_periodic {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M) (κ : ℕ) :
    Function.Periodic (clockHarmonic M κ) (2 * Real.pi) := by
  intro α
  unfold clockHarmonic
  rw [hM.degOne α]
  have h1 : -Complex.I * (κ : ℂ) * ((M α + 2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (κ : ℂ) * (M α : ℂ) + ((-(κ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma clockHarmonic_smooth {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M) (κ : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (clockHarmonic M κ) := by
  unfold clockHarmonic
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hM.smooth))

lemma clockHarmonic_norm_sq (M : ℝ → ℝ) (κ : ℕ) (α : ℝ) :
    ‖clockHarmonic M κ α‖ ^ 2 = 1 := by
  unfold clockHarmonic
  have harg : -Complex.I * (κ : ℂ) * (M α : ℂ) = (((-(κ : ℝ) * M α : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, one_pow]

lemma l2NormSq2Pi_clockHarmonic (M : ℝ → ℝ) (κ : ℕ) :
    l2NormSq2Pi (clockHarmonic M κ) = 1 := by
  unfold l2NormSq2Pi
  simp_rw [clockHarmonic_norm_sq]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  field_simp [ne_of_gt Real.pi_pos]

/-- Orthogonality of the residual `r_{k,κ}` to all low harmonics `e^{i j α}` (`|j| ≤ k`). -/
lemma l2Inner2Pi_clockResidual_exp' {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M) (k κ : ℕ)
    {j : ℤ} (hj : |j| ≤ k) :
    l2Inner2Pi (clockResidual M k κ) (fun α => Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))) = 0 := by
  have hj_mem : j ∈ Finset.Icc (-(k : ℤ)) k := by
    rw [Finset.mem_Icc]; exact abs_le.mp hj
  have hg_cont : Continuous (clockHarmonic M κ) := (clockHarmonic_smooth hM κ).continuous
  unfold l2Inner2Pi clockResidual
  have hsub : ∀ α : ℝ,
      starRingEnd ℂ (clockHarmonic M κ α - ∑ l ∈ Finset.Icc (-(k : ℤ)) k,
        fourierCoeff2Pi (clockHarmonic M κ) l * Complex.exp (Complex.I * (l : ℂ) * (α : ℂ))) *
        Complex.exp (Complex.I * (j : ℂ) * (α : ℂ)) =
      starRingEnd ℂ (clockHarmonic M κ α * Complex.exp (-Complex.I * (j : ℂ) * (α : ℂ))) -
      ∑ l ∈ Finset.Icc (-(k : ℤ)) k,
        starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) l) *
          Complex.exp (Complex.I * ((j - l : ℤ) : ℂ) * (α : ℂ)) := by
    intro α
    rw [map_sub, sub_mul, map_sum, Finset.sum_mul, map_mul]
    congr 1
    · congr 1
      rw [← Complex.exp_conj]
      congr 1; simp [mul_assoc]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
      congr 2; simp [mul_assoc]; ring
  simp_rw [hsub]
  have hint1 : IntervalIntegrable (fun α : ℝ =>
      starRingEnd ℂ (clockHarmonic M κ α * Complex.exp (-Complex.I * (j : ℂ) * (α : ℂ))))
      volume 0 (2 * Real.pi) :=
    (Complex.continuous_conj.comp (hg_cont.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun α : ℝ =>
      ∑ l ∈ Finset.Icc (-(k : ℤ)) k, starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) l) *
        Complex.exp (Complex.I * ((j - l : ℤ) : ℂ) * (α : ℂ))) volume 0 (2 * Real.pi) :=
    (continuous_finsetSum _ fun l _ => continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hint_l : ∀ l ∈ Finset.Icc (-(k : ℤ)) k, IntervalIntegrable (fun α : ℝ =>
      starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) l) *
        Complex.exp (Complex.I * ((j - l : ℤ) : ℂ) * (α : ℂ))) volume 0 (2 * Real.pi) :=
    fun l _ => (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_finsetSum hint_l]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_twoPi]
  have hsum : ∑ l ∈ Finset.Icc (-(k : ℤ)) k,
      starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) l) *
        (if j - l = 0 then (2 * Real.pi : ℂ) else 0) =
      starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) j) * (2 * Real.pi : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      have : j - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlj)
      simp [this]
    · intro h; exact absurd hj_mem h
  rw [hsum]
  have hconj_int : ∫ α in (0 : ℝ)..(2 * Real.pi),
      starRingEnd ℂ (clockHarmonic M κ α * Complex.exp (-Complex.I * (j : ℂ) * (α : ℂ))) =
      starRingEnd ℂ (∫ α in (0 : ℝ)..(2 * Real.pi),
        clockHarmonic M κ α * Complex.exp (-Complex.I * (j : ℂ) * (α : ℂ))) := by
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
    exact integral_conj
  rw [hconj_int]
  unfold fourierCoeff2Pi
  have h2pi_conj : starRingEnd ℂ (2 * Real.pi : ℂ) = (2 * Real.pi : ℂ) := by
    rw [map_mul, map_ofNat, Complex.conj_ofReal]
  rw [map_mul, map_inv₀, h2pi_conj]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  field_simp [hpi]
  ring

lemma l2NormSq2Pi_clockResidual_eq {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M) (k κ : ℕ) :
    l2NormSq2Pi (clockResidual M k κ) =
      1 - ∑ l ∈ Finset.Icc (-(k : ℤ)) k, ‖fourierCoeff2Pi (clockHarmonic M κ) l‖ ^ 2 := by
  have hg_cont : Continuous (clockHarmonic M κ) := (clockHarmonic_smooth hM κ).continuous
  have hr_cont : Continuous (clockResidual M k κ) := by
    unfold clockResidual
    exact hg_cont.sub (continuous_finsetSum _ fun l _ => continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hinner_self : l2Inner2Pi (clockResidual M k κ) (clockResidual M k κ) =
      (l2NormSq2Pi (clockResidual M k κ) : ℂ) := by
    unfold l2Inner2Pi l2NormSq2Pi
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ofReal_integral]
    refine setIntegral_congr_fun measurableSet_Ioc fun α _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  -- Also l2Inner2Pi r r = l2Inner2Pi r g_κ (since r ⊥ Π_k g_κ)
  have hinner_g : l2Inner2Pi (clockResidual M k κ) (clockResidual M k κ) =
      l2Inner2Pi (clockResidual M k κ) (clockHarmonic M κ) := by
    unfold l2Inner2Pi
    congr 1
    have hsplit : ∀ α : ℝ,
        starRingEnd ℂ (clockResidual M k κ α) * clockResidual M k κ α =
        starRingEnd ℂ (clockResidual M k κ α) * clockHarmonic M κ α -
        ∑ l ∈ Finset.Icc (-(k : ℤ)) k, fourierCoeff2Pi (clockHarmonic M κ) l *
          (starRingEnd ℂ (clockResidual M k κ α) * Complex.exp (Complex.I * (l : ℂ) * (α : ℂ))) := by
      intro α; unfold clockResidual; rw [mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hsplit]
    have h1 : IntervalIntegrable (fun α => starRingEnd ℂ (clockResidual M k κ α) * clockHarmonic M κ α)
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_conj.comp hr_cont).mul hg_cont).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun α => ∑ l ∈ Finset.Icc (-(k : ℤ)) k,
        fourierCoeff2Pi (clockHarmonic M κ) l *
          (starRingEnd ℂ (clockResidual M k κ α) * Complex.exp (Complex.I * (l : ℂ) * (α : ℂ))))
        volume 0 (2 * Real.pi) :=
      (continuous_finsetSum _ fun l _ => continuous_const.mul
        ((Complex.continuous_conj.comp hr_cont).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    have h2_l : ∀ l ∈ Finset.Icc (-(k : ℤ)) k, IntervalIntegrable (fun α : ℝ =>
        fourierCoeff2Pi (clockHarmonic M κ) l *
          (starRingEnd ℂ (clockResidual M k κ α) * Complex.exp (Complex.I * (l : ℂ) * (α : ℂ))))
        volume 0 (2 * Real.pi) :=
      fun l _ => (continuous_const.mul ((Complex.continuous_conj.comp hr_cont).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_finsetSum h2_l]
    have hzero : ∑ l ∈ Finset.Icc (-(k : ℤ)) k, ∫ α in (0 : ℝ)..(2 * Real.pi),
        fourierCoeff2Pi (clockHarmonic M κ) l *
          (starRingEnd ℂ (clockResidual M k κ α) * Complex.exp (Complex.I * (l : ℂ) * (α : ℂ))) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [intervalIntegral.integral_const_mul]
      have hperp := l2Inner2Pi_clockResidual_exp' hM k κ (abs_le.mpr (Finset.mem_Icc.mp hl))
      unfold l2Inner2Pi at hperp
      have hpi : (2 * Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity))
      rw [(mul_eq_zero.mp hperp).resolve_left hpi, mul_zero]
    rw [hzero, sub_zero]
  -- Now expand l2Inner2Pi r g_κ = 1 - ∑_{|l| ≤ k} |ĝ_κ(l)|²
  have hexpand : l2Inner2Pi (clockResidual M k κ) (clockHarmonic M κ) =
      ((1 - ∑ l ∈ Finset.Icc (-(k : ℤ)) k, ‖fourierCoeff2Pi (clockHarmonic M κ) l‖ ^ 2 : ℝ) : ℂ) := by
    unfold l2Inner2Pi
    have hsplit : ∀ α : ℝ,
        starRingEnd ℂ (clockResidual M k κ α) * clockHarmonic M κ α =
        1 - ∑ l ∈ Finset.Icc (-(k : ℤ)) k,
          starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) l) *
            (clockHarmonic M κ α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) := by
      intro α
      unfold clockResidual
      rw [map_sub, sub_mul, map_sum, Finset.sum_mul]
      congr 1
      · rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, clockHarmonic_norm_sq,
          Complex.ofReal_one]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, ← Complex.exp_conj]
        have he : Complex.exp (starRingEnd ℂ (Complex.I * (l : ℂ) * (α : ℂ))) =
            Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) := by congr 1; simp [mul_assoc]
        rw [he]; ring
    simp_rw [hsplit]
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun α : ℝ => ∑ l ∈ Finset.Icc (-(k : ℤ)) k,
        starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) l) *
          (clockHarmonic M κ α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))))
        volume 0 (2 * Real.pi) :=
      (continuous_finsetSum _ fun l _ => continuous_const.mul
        (hg_cont.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    have h2_l : ∀ l ∈ Finset.Icc (-(k : ℤ)) k, IntervalIntegrable (fun α : ℝ =>
        starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) l) *
          (clockHarmonic M κ α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))))
        volume 0 (2 * Real.pi) :=
      fun l _ => (continuous_const.mul (hg_cont.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_finsetSum h2_l]
    simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, Complex.real_smul,
      sub_zero, mul_one, mul_sub, Finset.mul_sum]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    have hpi_cast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
    rw [hpi_cast, inv_mul_cancel₀ hpi]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold fourierCoeff2Pi
    have hrew : (2 * Real.pi : ℂ)⁻¹ *
        (starRingEnd ℂ ((2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          clockHarmonic M κ α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) *
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          clockHarmonic M κ α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) =
        ((2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          clockHarmonic M κ α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) *
        starRingEnd ℂ ((2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          clockHarmonic M κ α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) := by ring
    rw [hrew, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact Complex.ofReal_injective (by rw [← hinner_self, hinner_g, hexpand])

lemma l2NormSq2Pi_clockResidual_pos {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M)
    (hnonaff : ∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂) (k κ : ℕ) (hκ : 1 ≤ κ) :
    0 < l2NormSq2Pi (clockResidual M k κ) := by
  have hr_cont : Continuous (clockResidual M k κ) := by
    unfold clockResidual
    exact (clockHarmonic_smooth hM κ).continuous.sub
      (continuous_finsetSum _ fun l _ => continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hnonneg : 0 ≤ l2NormSq2Pi (clockResidual M k κ) := by
    unfold l2NormSq2Pi
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · exfalso
    -- If ‖r‖₂² = 0, continuous 2π-periodic r vanishes on [0, 2π], hence everywhere on ℝ!
    have hr0_on : ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), clockResidual M k κ α = 0 := by
      have hint0 : ∫ α in (0 : ℝ)..(2 * Real.pi), ‖clockResidual M k κ α‖ ^ 2 = 0 := by
        unfold l2NormSq2Pi at h0
        have hpi : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := by positivity
        exact (mul_eq_zero.mp h0.symm).resolve_left hpi
      intro α hα
      by_contra hne
      have hval_pos : 0 < ‖clockResidual M k κ α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hcont_sq : Continuous (fun x => ‖clockResidual M k κ x‖ ^ 2) := (hr_cont.norm).pow 2
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_sq.continuousAt (x := α))
        (‖clockResidual M k κ α‖ ^ 2 / 2) (half_pos hval_pos)
      set a := max 0 (α - δ / 2)
      set b := min (2 * Real.pi) (α + δ / 2)
      have hab : a < b := by
        dsimp only [a, b]
        have hpi : 0 < 2 * Real.pi := by positivity
        simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨hpi, by linarith [hα.2]⟩, ⟨by linarith [hα.1], by linarith⟩⟩
      have hsub : Set.Ioc a b ⊆ Set.Ioc 0 (2 * Real.pi) := fun x hx =>
        ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩
      have hint_all : IntegrableOn (fun x => ‖clockResidual M k κ x‖ ^ 2)
          (Set.Ioc 0 (2 * Real.pi)) volume :=
        (hcont_sq.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hint0
      have hpos_int : 0 < ∫ x in Set.Ioc 0 (2 * Real.pi), ‖clockResidual M k κ x‖ ^ 2 := by
        calc 0 < (b - a) * (‖clockResidual M k κ α‖ ^ 2 / 2) :=
              mul_pos (sub_pos.mpr hab) (half_pos hval_pos)
          _ = ∫ _ in Set.Ioc a b, (‖clockResidual M k κ α‖ ^ 2 / 2) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                ENNReal.toReal_ofReal (le_of_lt (sub_pos.mpr hab))]
          _ ≤ ∫ x in Set.Ioc a b, ‖clockResidual M k κ x‖ ^ 2 :=
              setIntegral_mono_on (integrableOn_const (by simp)) (hint_all.mono_set hsub)
                measurableSet_Ioc fun x hx => by
                  have hdist : dist x α < δ := by
                    rw [Real.dist_eq, abs_lt]
                    constructor <;> linarith [le_max_right (0 : ℝ) (α - δ / 2), min_le_right (2 * Real.pi) (α + δ / 2), hx.1, hx.2]
                  have hclose := hδ hdist
                  rw [Real.dist_eq, abs_lt] at hclose
                  linarith
          _ ≤ ∫ x in Set.Ioc 0 (2 * Real.pi), ‖clockResidual M k κ x‖ ^ 2 :=
              setIntegral_mono_set hint_all (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                (Filter.Eventually.of_forall hsub)
      linarith
    have hr_per : Function.Periodic (clockResidual M k κ) (2 * Real.pi) := by
      intro α; unfold clockResidual
      rw [clockHarmonic_periodic hM κ α]
      congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      have h1 : Complex.I * (l : ℂ) * ((α + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (l : ℂ) * (α : ℂ) + (l : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hg_trig : ∀ α : ℝ, clockHarmonic M κ α =
        ∑ l ∈ Finset.Icc (-(k : ℤ)) k,
          fourierCoeff2Pi (clockHarmonic M κ) l * Complex.exp (Complex.I * (l : ℂ) * (α : ℂ)) := by
      intro α
      set m : ℤ := ⌊α / (2 * Real.pi)⌋
      set β : ℝ := α - (m : ℝ) * (2 * Real.pi)
      have hβ : β ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have hpi : 0 < 2 * Real.pi := by positivity
        have hlo : (m : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le _
        have hhi : α / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        rw [le_div_iff₀ hpi] at hlo; rw [div_lt_iff₀ hpi] at hhi
        constructor <;> linarith
      have hr0 : clockResidual M k κ α = 0 := by
        have hperZ := hr_per.int_mul (-m) α
        have : α + ((-m : ℤ) : ℝ) * (2 * Real.pi) = β := by
          dsimp only [β]; push_cast; ring
        rw [this] at hperZ
        rw [← hperZ]
        exact hr0_on β hβ
      exact sub_eq_zero.mp hr0
    -- Support of nonzero Fourier coefficients in [-k, k]
    let supp := (Finset.Icc (-(k : ℤ)) k).filter fun l => fourierCoeff2Pi (clockHarmonic M κ) l ≠ 0
    have hsupp_ne : supp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0' := hg_trig 0
      have hsum0 : ∑ l ∈ Finset.Icc (-(k : ℤ)) k,
          fourierCoeff2Pi (clockHarmonic M κ) l * Complex.exp (Complex.I * (l : ℂ) * ((0 : ℝ) : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hnot : l ∉ supp := by rw [hempty]; simp
        simp only [supp, Finset.mem_filter, hl, true_and, not_not] at hnot
        simp [hnot]
      rw [hsum0] at h0'
      have h1 := clockHarmonic_norm_sq M κ 0
      rw [h0', norm_zero, zero_pow (by norm_num)] at h1
      norm_num at h1
    set jmax := supp.max' hsupp_ne
    set jmin := supp.min' hsupp_ne
    have hjmax_mem : jmax ∈ supp := Finset.max'_mem supp hsupp_ne
    have hjmin_mem : jmin ∈ supp := Finset.min'_mem supp hsupp_ne
    have hcard1 : jmax = jmin := by
      by_contra hne
      have hgt : jmin < jmax := lt_of_le_of_ne (Finset.min'_le supp jmax hjmax_mem) (Ne.symm hne)
      -- Extreme Fourier mode (jmax - jmin) > 0 of |g_κ(α)|² ≡ 1 is c_{jmax} * conj(c_{jmin}) ≠ 0!
      have hmode0 : fourierCoeff2Pi (fun _ : ℝ => (1 : ℂ)) (jmax - jmin) = 0 := by
        rw [fourierCoeff2Pi_const]
        simp [sub_ne_zero.mpr hne]
      have h1_eq : (fun _ : ℝ => (1 : ℂ)) = fun (α : ℝ) =>
          ∑ a ∈ supp, ∑ b ∈ supp,
            (fourierCoeff2Pi (clockHarmonic M κ) a * starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) b)) *
              Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (α : ℂ)) := by
        funext α
        have hnorm1 : (1 : ℂ) = clockHarmonic M κ α * starRingEnd ℂ (clockHarmonic M κ α) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, clockHarmonic_norm_sq]; simp
        have hg_supp : clockHarmonic M κ α = ∑ a ∈ supp,
            fourierCoeff2Pi (clockHarmonic M κ) a * Complex.exp (Complex.I * (a : ℂ) * (α : ℂ)) := by
          rw [hg_trig α]
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot => ?_
          simp only [supp, Finset.mem_filter, hl, true_and, not_not] at hnot
          simp [hnot]
        rw [hnorm1, hg_supp, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul, ← Complex.exp_conj]
        have he : Complex.exp (Complex.I * (a : ℂ) * (α : ℂ)) *
            Complex.exp (starRingEnd ℂ (Complex.I * (b : ℂ) * (α : ℂ))) =
            Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (α : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; simp [mul_assoc]; ring
        calc fourierCoeff2Pi (clockHarmonic M κ) a * Complex.exp (Complex.I * (a : ℂ) * (α : ℂ)) *
              (starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) b) *
                Complex.exp (starRingEnd ℂ (Complex.I * (b : ℂ) * (α : ℂ))))
            = (fourierCoeff2Pi (clockHarmonic M κ) a * starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) b)) *
              (Complex.exp (Complex.I * (a : ℂ) * (α : ℂ)) *
                Complex.exp (starRingEnd ℂ (Complex.I * (b : ℂ) * (α : ℂ)))) := by ring
          _ = _ := by rw [he]
      rw [h1_eq] at hmode0
      change (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          (∑ a ∈ supp, ∑ b ∈ supp,
            (fourierCoeff2Pi (clockHarmonic M κ) a * starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) b)) *
              Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (α : ℂ))) *
          Complex.exp (-Complex.I * ((jmax - jmin : ℤ) : ℂ) * (α : ℂ)) = 0 at hmode0
      have hint_term : ∀ a ∈ supp, ∀ b ∈ supp, IntervalIntegrable (fun α : ℝ =>
          (fourierCoeff2Pi (clockHarmonic M κ) a * starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) b)) *
            (Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (α : ℂ)) *
              Complex.exp (-Complex.I * ((jmax - jmin : ℤ) : ℂ) * (α : ℂ)))) volume 0 (2 * Real.pi) :=
        fun a _ b _ => (continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
      have hprod_expand : ∀ α : ℝ,
          (∑ a ∈ supp, ∑ b ∈ supp,
            (fourierCoeff2Pi (clockHarmonic M κ) a * starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) b)) *
              Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (α : ℂ))) *
          Complex.exp (-Complex.I * ((jmax - jmin : ℤ) : ℂ) * (α : ℂ)) =
          ∑ a ∈ supp, ∑ b ∈ supp,
            (fourierCoeff2Pi (clockHarmonic M κ) a * starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) b)) *
              (Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (α : ℂ)) *
                Complex.exp (-Complex.I * ((jmax - jmin : ℤ) : ℂ) * (α : ℂ))) := by
        intro α; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [intervalIntegral.integral_congr fun α _ => hprod_expand α] at hmode0
      have hint_a : ∀ a ∈ supp, IntervalIntegrable (fun α : ℝ =>
          ∑ b ∈ supp, (fourierCoeff2Pi (clockHarmonic M κ) a * starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) b)) *
            (Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (α : ℂ)) *
              Complex.exp (-Complex.I * ((jmax - jmin : ℤ) : ℂ) * (α : ℂ)))) volume 0 (2 * Real.pi) :=
        fun a _ => (continuous_finsetSum supp fun b _ => continuous_const.mul
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint_a] at hmode0
      have hinner_eq : ∀ a ∈ supp, ∫ α in (0 : ℝ)..(2 * Real.pi),
          ∑ b ∈ supp, (fourierCoeff2Pi (clockHarmonic M κ) a * starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) b)) *
            (Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (α : ℂ)) *
              Complex.exp (-Complex.I * ((jmax - jmin : ℤ) : ℂ) * (α : ℂ))) =
          ∑ b ∈ supp, if a = jmax ∧ b = jmin then
            fourierCoeff2Pi (clockHarmonic M κ) jmax *
              starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) jmin) * (2 * Real.pi : ℂ)
          else 0 := by
        intro a ha
        rw [intervalIntegral.integral_finsetSum fun b hb => hint_term a ha b hb]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hcomb : ∀ α : ℝ, Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (α : ℂ)) *
            Complex.exp (-Complex.I * ((jmax - jmin : ℤ) : ℂ) * (α : ℂ)) =
            Complex.exp (Complex.I * (((a - b) - (jmax - jmin) : ℤ) : ℂ) * (α : ℂ)) := by
          intro α; rw [← Complex.exp_add]; congr 1; push_cast; ring
        simp_rw [hcomb, intervalIntegral.integral_const_mul, integral_exp_int_twoPi]
        have ha_le : a ≤ jmax := Finset.le_max' supp a ha
        have hb_ge : jmin ≤ b := Finset.min'_le supp b hb
        by_cases hcond : a = jmax ∧ b = jmin
        · rcases hcond with ⟨rfl, rfl⟩; simp
        · have hne0 : (a - b) - (jmax - jmin) ≠ 0 := by omega
          simp [hcond, hne0]
      rw [Finset.sum_congr rfl hinner_eq] at hmode0
      have htot : ∑ a ∈ supp, ∑ b ∈ supp, (if a = jmax ∧ b = jmin then
          fourierCoeff2Pi (clockHarmonic M κ) jmax *
            starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) jmin) * (2 * Real.pi : ℂ)
          else 0) =
          fourierCoeff2Pi (clockHarmonic M κ) jmax *
            starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) jmin) * (2 * Real.pi : ℂ) := by
        rw [Finset.sum_eq_single jmax]
        · rw [Finset.sum_eq_single jmin]
          · simp
          · intro b _ hbj; simp [hbj]
          · intro h; exact absurd hjmin_mem h
        · intro a _ haj; refine Finset.sum_eq_zero fun b _ => by simp [haj]
        · intro h; exact absurd hjmax_mem h
      rw [htot] at hmode0
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
      have hc1 : fourierCoeff2Pi (clockHarmonic M κ) jmax ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
      have hc2 : starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) jmin) ≠ 0 :=
        map_ne_zero _ |>.mpr (Finset.mem_filter.mp hjmin_mem).2
      have hprod_ne : (2 * Real.pi : ℂ)⁻¹ *
          (fourierCoeff2Pi (clockHarmonic M κ) jmax *
            starRingEnd ℂ (fourierCoeff2Pi (clockHarmonic M κ) jmin) * (2 * Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hpi) (mul_ne_zero (mul_ne_zero hc1 hc2) hpi)
      exact hprod_ne hmode0
    -- Single monomial g_κ(α) = c * e^{i jmax α} => deriv M α is constant, contradiction!
    have hmon : ∀ α : ℝ, clockHarmonic M κ α =
        fourierCoeff2Pi (clockHarmonic M κ) jmax * Complex.exp (Complex.I * (jmax : ℂ) * (α : ℂ)) := by
      intro α
      rw [hg_trig α, Finset.sum_eq_single jmax]
      · intro l hl hlj
        by_contra hne0
        have hl_supp : l ∈ supp := Finset.mem_filter.mpr ⟨hl, left_ne_zero_of_mul hne0⟩
        have h1 : jmin ≤ l := Finset.min'_le supp l hl_supp
        have h2 : l ≤ jmax := Finset.le_max' supp l hl_supp
        omega
      · intro h; exact absurd (Finset.mem_filter.mp hjmax_mem).1 h
    have hderiv_const : ∀ α : ℝ, deriv M α = -(jmax : ℝ) / (κ : ℝ) := by
      intro α
      have hdL : HasDerivAt (clockHarmonic M κ)
          ((-Complex.I * (κ : ℂ) * ((deriv M α : ℝ) : ℂ)) * clockHarmonic M κ α) α := by
        unfold clockHarmonic
        have h1 : HasDerivAt (fun t : ℝ => -Complex.I * (κ : ℂ) * (M t : ℂ))
            (-Complex.I * (κ : ℂ) * ((deriv M α : ℝ) : ℂ)) α := by
          have hm : HasDerivAt (fun t : ℝ => (M t : ℂ)) ((deriv M α : ℝ) : ℂ) α :=
            ((hM.smooth.differentiable (by simp) α).hasDerivAt).ofReal_comp
          exact hm.const_mul (-Complex.I * (κ : ℂ))
        simpa [mul_comm] using h1.cexp
      have hdR : HasDerivAt (fun t : ℝ =>
          fourierCoeff2Pi (clockHarmonic M κ) jmax * Complex.exp (Complex.I * (jmax : ℂ) * (t : ℂ)))
          ((Complex.I * (jmax : ℂ)) * clockHarmonic M κ α) α := by
        have h1 : HasDerivAt (fun t : ℝ => Complex.I * (jmax : ℂ) * (t : ℂ)) (Complex.I * (jmax : ℂ)) α := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul (Complex.I * (jmax : ℂ))
        have h2 := (h1.cexp).const_mul (fourierCoeff2Pi (clockHarmonic M κ) jmax)
        have heq_d : fourierCoeff2Pi (clockHarmonic M κ) jmax *
            (Complex.exp (Complex.I * (jmax : ℂ) * (α : ℂ)) * (Complex.I * (jmax : ℂ))) =
            Complex.I * (jmax : ℂ) * clockHarmonic M κ α := by
          rw [hmon α]; ring
        rw [heq_d] at h2
        exact h2
      have heq_fn : clockHarmonic M κ = fun (t : ℝ) =>
          fourierCoeff2Pi (clockHarmonic M κ) jmax * Complex.exp (Complex.I * (jmax : ℂ) * (t : ℂ)) :=
        funext hmon
      rw [← heq_fn] at hdR
      have hdeq := hdL.unique hdR
      have hgne : clockHarmonic M κ α ≠ 0 := Complex.exp_ne_zero _
      have h1 := mul_right_cancel₀ hgne hdeq
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have h2 : -((κ : ℂ) * ((deriv M α : ℝ) : ℂ)) = (jmax : ℂ) := by
        have : Complex.I * (-((κ : ℂ) * ((deriv M α : ℝ) : ℂ))) = Complex.I * (jmax : ℂ) := by
          linear_combination h1
        exact mul_left_cancel₀ hI this
      have h3 : -((κ : ℝ) * deriv M α) = (jmax : ℝ) := by
        apply Complex.ofReal_injective
        push_cast; exact h2
      have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hκ0]
      linarith
    obtain ⟨α₁, α₂, hne⟩ := hnonaff
    exact hne ((hderiv_const α₁).trans (hderiv_const α₂).symm)
  · exact hpos

/-- Parseval tail lower bound `max(0, A(M) - (k/κ)²) / √D_M ≤ ‖r_{k,κ}‖₂` (Theorem 2). -/
lemma clockResidual_parseval_lower_bound {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M)
    (k κ : ℕ) (hκ : 1 ≤ κ) :
    max 0 (clockA M - ((k : ℝ) / (κ : ℝ)) ^ 2) / Real.sqrt (clockDM M) ≤
      Real.sqrt (l2NormSq2Pi (clockResidual M k κ)) := by
  have hg_smooth := clockHarmonic_smooth hM κ
  have hg_per := clockHarmonic_periodic hM κ
  have hM'_per := smoothDegreeOneLift_deriv_periodic hM
  -- Compute deriv (clockHarmonic M κ) and deriv² (clockHarmonic M κ)
  have hd1_eq : deriv (clockHarmonic M κ) =
      fun α => (-Complex.I * (κ : ℂ) * ((deriv M α : ℝ) : ℂ)) * clockHarmonic M κ α := by
    funext α
    unfold clockHarmonic
    have hm : HasDerivAt (fun t : ℝ => (M t : ℂ)) ((deriv M α : ℝ) : ℂ) α :=
      ((hM.smooth.differentiable (by simp) α).hasDerivAt).ofReal_comp
    simpa [mul_comm] using (hm.const_mul (-Complex.I * (κ : ℂ))).cexp.deriv
  have hd2_eq : deriv (deriv (clockHarmonic M κ)) =
      fun α => ((-(κ : ℂ) ^ 2 * (((deriv M α : ℝ) : ℂ) ^ 2) - Complex.I * (κ : ℂ) * ((deriv (deriv M) α : ℝ) : ℂ))) *
        clockHarmonic M κ α := by
    funext α
    rw [hd1_eq]
    have hM' : HasDerivAt (fun t : ℝ => ((deriv M t : ℝ) : ℂ)) ((deriv (deriv M) α : ℝ) : ℂ) α := by
      have hdiff : DifferentiableAt ℝ (deriv M) α := by
        have h := hM.smooth.differentiable_iteratedDeriv 1 (by simp)
        rw [iteratedDeriv_one] at h; exact h α
      exact hdiff.hasDerivAt.ofReal_comp
    have hg' : HasDerivAt (clockHarmonic M κ)
        ((-Complex.I * (κ : ℂ) * ((deriv M α : ℝ) : ℂ)) * clockHarmonic M κ α) α := by
      rw [← congr_fun hd1_eq α]; exact (hg_smooth.differentiable (by simp) α).hasDerivAt
    have hprod := (hM'.const_mul (-Complex.I * (κ : ℂ))).fun_mul hg'
    rw [hprod.deriv]
    linear_combination ((κ : ℂ) ^ 2 * ((deriv M α : ℝ) : ℂ) ^ 2 * clockHarmonic M κ α) * Complex.I_sq
  have hd1_per : Function.Periodic (deriv (clockHarmonic M κ)) (2 * Real.pi) := by
    intro α; rw [hd1_eq]; dsimp only; rw [hM'_per α, hg_per α]
  have hM''_per : Function.Periodic (deriv (deriv M)) (2 * Real.pi) := by
    intro α
    have hshift : (fun t => deriv M (t + 2 * Real.pi)) = deriv M := funext hM'_per
    have hdiff : Differentiable ℝ (deriv M) := by
      have h := hM.smooth.differentiable_iteratedDeriv 1 (by simp)
      rw [iteratedDeriv_one] at h; exact h
    have h1 : deriv (fun t => deriv M (t + 2 * Real.pi)) α = deriv (deriv M) (α + 2 * Real.pi) :=
      deriv_comp_add_const (deriv M) (2 * Real.pi) α
    rw [← h1, hshift]
  have hd2_per : Function.Periodic (deriv (deriv (clockHarmonic M κ))) (2 * Real.pi) := by
    intro α; rw [hd2_eq]; dsimp only; rw [hM'_per α, hM''_per α, hg_per α]
  -- L² norms of g', g''
  have hnorm1 : l2NormSq2Pi (deriv (clockHarmonic M κ)) = (κ : ℝ) ^ 2 * clockA M := by
    unfold l2NormSq2Pi clockA
    rw [hd1_eq]
    have hpt : ∀ α : ℝ, ‖(-Complex.I * (κ : ℂ) * ((deriv M α : ℝ) : ℂ)) * clockHarmonic M κ α‖ ^ 2 =
        (κ : ℝ) ^ 2 * (deriv M α) ^ 2 := by
      intro α
      rw [norm_mul, mul_pow, clockHarmonic_norm_sq, mul_one, norm_mul, norm_mul, norm_neg,
        Complex.norm_I, one_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    ring
  have hnorm2 : l2NormSq2Pi (deriv (deriv (clockHarmonic M κ))) ≤ (κ : ℝ) ^ 4 * clockDM M := by
    unfold l2NormSq2Pi clockDM
    rw [hd2_eq]
    have hpt : ∀ α : ℝ, ‖(-(κ : ℂ) ^ 2 * ((deriv M α : ℝ) : ℂ) ^ 2 -
        Complex.I * (κ : ℂ) * ((deriv (deriv M) α : ℝ) : ℂ)) * clockHarmonic M κ α‖ ^ 2 =
        (κ : ℝ) ^ 4 * (deriv M α) ^ 4 + (κ : ℝ) ^ 2 * (deriv (deriv M) α) ^ 2 := by
      intro α
      rw [norm_mul, mul_pow, clockHarmonic_norm_sq, mul_one, ← Complex.normSq_eq_norm_sq]
      have hre : (-(κ : ℂ) ^ 2 * ((deriv M α : ℝ) : ℂ) ^ 2 -
          Complex.I * (κ : ℂ) * ((deriv (deriv M) α : ℝ) : ℂ)).re = -(κ : ℝ) ^ 2 * (deriv M α) ^ 2 := by
        simp [sq]
      have him : (-(κ : ℂ) ^ 2 * ((deriv M α : ℝ) : ℂ) ^ 2 -
          Complex.I * (κ : ℂ) * ((deriv (deriv M) α : ℝ) : ℂ)).im = -(κ : ℝ) * deriv (deriv M) α := by
        simp [sq]
      rw [Complex.normSq_apply, hre, him]; ring
    simp_rw [hpt]
    have hκ1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    have hκ24 : (κ : ℝ) ^ 2 ≤ (κ : ℝ) ^ 4 := by
      have h12 : (1 : ℝ) ≤ (κ : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hle : ∀ α : ℝ, (κ : ℝ) ^ 4 * (deriv M α) ^ 4 + (κ : ℝ) ^ 2 * (deriv (deriv M) α) ^ 2 ≤
        (κ : ℝ) ^ 4 * ((deriv M α) ^ 4 + (deriv (deriv M) α) ^ 2) := fun α => by
      nlinarith [sq_nonneg (deriv (deriv M) α)]
    have hcont1 : Continuous (fun α => (κ : ℝ) ^ 4 * (deriv M α) ^ 4 + (κ : ℝ) ^ 2 * (deriv (deriv M) α) ^ 2) :=
      (continuous_const.mul ((hM.smooth.continuous_deriv (by simp)).pow 4)).add
        (continuous_const.mul ((hM.smooth.continuous_iteratedDeriv 2 (by simp) |>.congr fun x => by
          rw [iteratedDeriv_succ, iteratedDeriv_one]).pow 2))
    have hcont2 : Continuous (fun α => (κ : ℝ) ^ 4 * ((deriv M α) ^ 4 + (deriv (deriv M) α) ^ 2)) :=
      continuous_const.mul (((hM.smooth.continuous_deriv (by simp)).pow 4).add
        ((hM.smooth.continuous_iteratedDeriv 2 (by simp) |>.congr fun x => by
          rw [iteratedDeriv_succ, iteratedDeriv_one]).pow 2))
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) (fun α _ => hle α)
    rw [intervalIntegral.integral_const_mul] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
    linarith
  -- Parseval series for g, g', g''
  have hP0 : HasSum (fun j : ℤ => ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2) 1 := by
    simpa [l2NormSq2Pi_clockHarmonic] using hasSum_sq_fourierCoeff2Pi hg_smooth.continuous hg_per
  have hP1 : HasSum (fun j : ℤ => (j : ℝ) ^ 2 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2)
      ((κ : ℝ) ^ 2 * clockA M) := by
    have h := hasSum_sq_fourierCoeff2Pi (hg_smooth.continuous_deriv (by simp)) hd1_per
    rw [hnorm1] at h
    refine h.congr_fun fun j => ?_
    rw [fourierCoeff2Pi_deriv (hg_smooth.of_le (by simp)) hg_per j, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
  have hP2 : HasSum (fun j : ℤ => (j : ℝ) ^ 4 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2)
      (l2NormSq2Pi (deriv (deriv (clockHarmonic M κ)))) := by
    have hd1_c1 : ContDiff ℝ 1 (deriv (clockHarmonic M κ)) := by
      have h2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) (clockHarmonic M κ) := hg_smooth.of_le (by simp)
      exact (contDiff_succ_iff_deriv.mp h2).2.2
    have h := hasSum_sq_fourierCoeff2Pi (hd1_c1.continuous_deriv (by simp)) hd2_per
    refine h.congr_fun fun j => ?_
    rw [fourierCoeff2Pi_deriv hd1_c1 hd1_per j,
      fourierCoeff2Pi_deriv (hg_smooth.of_le (by simp)) hg_per j,
      norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, mul_pow, mul_pow]
    have hsq : |(j : ℝ)| ^ 2 = (j : ℝ) ^ 2 := sq_abs (j : ℝ)
    rw [hsq]; ring
  -- Now bound max(0, A - (k/κ)²) / √D_M ≤ √(‖r‖₂²)
  rcases le_or_gt (clockA M - ((k : ℝ) / (κ : ℝ)) ^ 2) 0 with hneg | hpos
  · rw [max_eq_left hneg, zero_div]
    exact Real.sqrt_nonneg _
  · rw [max_eq_right (le_of_lt hpos)]
    have hDM_pos : 0 < clockDM M := clockDM_pos hM
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hDM_pos), ← Real.sqrt_mul (by
      unfold l2NormSq2Pi; exact mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _))]
    refine Real.le_sqrt_of_sq_le ?_
    -- Show (κ^2 * A - k^2)^2 ≤ κ^4 * ‖r‖₂² * D_M using finite sums + limit of HasSum!
    set I_k := Finset.Icc (-(k : ℤ)) k
    have htail_bound : ∀ F : Finset ℤ, Disjoint F I_k →
        (∑ j ∈ F, (j : ℝ) ^ 2 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2) ^ 2 ≤
        l2NormSq2Pi (clockResidual M k κ) * ((κ : ℝ) ^ 4 * clockDM M) := by
      intro F hdisj
      have hcs : (∑ j ∈ F, (j : ℝ) ^ 2 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2) ^ 2 ≤
          (∑ j ∈ F, ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2) *
          (∑ j ∈ F, (j : ℝ) ^ 4 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq F
          (fun j : ℤ => ‖fourierCoeff2Pi (clockHarmonic M κ) j‖)
          (fun j : ℤ => (j : ℝ) ^ 2 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖)
        convert h using 2
        · refine Finset.sum_congr rfl fun j _ => by ring
        · refine Finset.sum_congr rfl fun j _ => by ring
      have hF0 : ∑ j ∈ F, ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2 ≤ l2NormSq2Pi (clockResidual M k κ) := by
        rw [l2NormSq2Pi_clockResidual_eq hM k κ]
        have htot := sum_le_hasSum (F ∪ I_k) (fun _ _ => sq_nonneg _) hP0
        rw [Finset.sum_union hdisj] at htot
        linarith
      have hF2 : ∑ j ∈ F, (j : ℝ) ^ 4 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2 ≤
          (κ : ℝ) ^ 4 * clockDM M :=
        le_trans (sum_le_hasSum F (fun _ _ => by positivity) hP2) hnorm2
      have hsum_nn : 0 ≤ ∑ j ∈ F, (j : ℝ) ^ 4 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hr_nn : 0 ≤ l2NormSq2Pi (clockResidual M k κ) := by
        unfold l2NormSq2Pi
        exact mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _)
      exact le_trans hcs (mul_le_mul hF0 hF2 hsum_nn hr_nn)
    -- Lower bound the tail sum ∑_{j ∉ I_k} j² p_j ≥ κ² A - k²
    have hhead : ∑ j ∈ I_k, (j : ℝ) ^ 2 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2 ≤ (k : ℝ) ^ 2 := by
      calc ∑ j ∈ I_k, (j : ℝ) ^ 2 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2
          ≤ ∑ j ∈ I_k, (k : ℝ) ^ 2 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have habs : |(j : ℝ)| ≤ (k : ℝ) := by
              have h1 := Finset.mem_Icc.mp hj
              rw [abs_le]
              constructor
              · exact_mod_cast h1.1
              · exact_mod_cast h1.2
            have hsq : (j : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by rw [← sq_abs (j : ℝ)]; nlinarith [abs_nonneg (j : ℝ)]
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = (k : ℝ) ^ 2 * ∑ j ∈ I_k, ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (k : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left (sum_le_hasSum I_k (fun _ _ => sq_nonneg _) hP0) (sq_nonneg _)
        _ = (k : ℝ) ^ 2 := mul_one _
    -- By HasSum, for every ε > 0 there is F disjoint from I_k with ∑_{j ∈ F} j² p_j ≥ κ² A - k² - ε
    have hdiff_sq : ((κ : ℝ) ^ 2 * clockA M - (k : ℝ) ^ 2) ^ 2 ≤
        l2NormSq2Pi (clockResidual M k κ) * ((κ : ℝ) ^ 4 * clockDM M) := by
      have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
      have hdiff_pos : 0 < (κ : ℝ) ^ 2 * clockA M - (k : ℝ) ^ 2 := by
        rw [div_pow] at hpos
        have := mul_pos (sq_pos_of_pos hκ_pos) hpos
        field_simp [ne_of_gt hκ_pos] at this
        linarith
      have hle_eps : ∀ ε > 0, ((κ : ℝ) ^ 2 * clockA M - (k : ℝ) ^ 2 - ε) ≤
          Real.sqrt (l2NormSq2Pi (clockResidual M k κ) * ((κ : ℝ) ^ 4 * clockDM M)) := by
        intro ε hε
        obtain ⟨G, hG⟩ := Filter.eventually_atTop.mp
          (hP1.eventually ((isOpen_Ioo (a := (κ : ℝ) ^ 2 * clockA M - ε)
            (b := (κ : ℝ) ^ 2 * clockA M + ε)).mem_nhds ⟨by linarith, by linarith⟩))
        let H := G ∪ I_k
        have hH := (hG H Finset.subset_union_left).1
        let F := H \ I_k
        have hdisj : Disjoint F I_k := Finset.sdiff_disjoint
        have hH_eq : H = F ∪ I_k := (Finset.sdiff_union_of_subset Finset.subset_union_right).symm
        have hF_sum : (κ : ℝ) ^ 2 * clockA M - (k : ℝ) ^ 2 - ε ≤
            ∑ j ∈ F, (j : ℝ) ^ 2 * ‖fourierCoeff2Pi (clockHarmonic M κ) j‖ ^ 2 := by
          rw [hH_eq, Finset.sum_union hdisj] at hH
          linarith
        exact le_trans hF_sum (Real.le_sqrt_of_sq_le (htail_bound F hdisj))
      have hle0 : (κ : ℝ) ^ 2 * clockA M - (k : ℝ) ^ 2 ≤
          Real.sqrt (l2NormSq2Pi (clockResidual M k κ) * ((κ : ℝ) ^ 4 * clockDM M)) := by
        by_contra hlt; push Not at hlt
        set δ := ((κ : ℝ) ^ 2 * clockA M - (k : ℝ) ^ 2) -
          Real.sqrt (l2NormSq2Pi (clockResidual M k κ) * ((κ : ℝ) ^ 4 * clockDM M))
        linarith [hle_eps (δ / 2) (by linarith)]
      have hsq := pow_le_pow_left₀ (le_of_lt hdiff_pos) hle0 2
      rwa [Real.sq_sqrt (by
        refine mul_nonneg ?_ (by positivity)
        unfold l2NormSq2Pi; exact mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _))] at hsq
    have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv_eq : (clockA M - ((k : ℝ) / (κ : ℝ)) ^ 2) ^ 2 =
        ((κ : ℝ) ^ 2 * clockA M - (k : ℝ) ^ 2) ^ 2 / (κ : ℝ) ^ 4 := by
      field_simp [hκ0]
    rw [hdiv_eq, div_le_iff₀ (pow_pos (by exact_mod_cast hκ : (0 : ℝ) < κ) 4)]
    linarith

lemma keplerProj_exact_recovery {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M)
    (hnonaff : ∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂) (k κ : ℕ) (hκ : 1 ≤ κ)
    {l : ℤ} (hl0 : l ≠ 0) (hlk : |l| ≤ k) (pCoeff : ℤ → ℂ) (c d : ℂ) :
    let P : ℝ → ℂ := fun α =>
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k, pCoeff j * Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))
    keplerProj M k κ l (fun α => P α + c + d * clockHarmonic M κ α) = pCoeff l := by
  intro P
  have hg_cont : Continuous (clockHarmonic M κ) := (clockHarmonic_smooth hM κ).continuous
  have hr_cont : Continuous (clockResidual M k κ) := by
    unfold clockResidual
    exact hg_cont.sub (continuous_finsetSum _ fun j _ => continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hP_cont : Continuous P :=
    continuous_finsetSum _ fun j _ => continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hr_pos : 0 < l2NormSq2Pi (clockResidual M k κ) :=
    l2NormSq2Pi_clockResidual_pos hM hnonaff k κ hκ
  have hr_ne : (l2NormSq2Pi (clockResidual M k κ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  -- Step 1: fourierCoeff2Pi (P + c + d g_κ) l = pCoeff l + d * ĝ_κ(l)
  have hhat : fourierCoeff2Pi (fun α => P α + c + d * clockHarmonic M κ α) l =
      pCoeff l + d * fourierCoeff2Pi (clockHarmonic M κ) l := by
    unfold fourierCoeff2Pi
    have h1 : IntervalIntegrable (fun α => P α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)))
        volume 0 (2 * Real.pi) :=
      (hP_cont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun α => c * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun α => (d * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)))
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul hg_cont).mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    have hfn : (fun α => (P α + c + d * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) =
        fun α => (P α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) +
          c * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) +
          (d * clockHarmonic M κ α) * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) := by
      funext α; ring
    rw [hfn, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      mul_add, mul_add]
    have hPc : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        P α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = pCoeff l := by
      dsimp only [P]
      have hP_exp : ∀ α : ℝ,
          (∑ j ∈ Finset.Icc (-(k : ℤ)) k, pCoeff j * Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))) *
            Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
          ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
            pCoeff j * (Complex.exp (Complex.I * (j : ℂ) * (α : ℂ)) *
              Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) := by
        intro α; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hP_exp]
      have hP_l : ∀ j ∈ Finset.Icc (-(k : ℤ)) k, IntervalIntegrable (fun α : ℝ =>
          pCoeff j * (Complex.exp (Complex.I * (j : ℂ) * (α : ℂ)) *
            Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)))) volume 0 (2 * Real.pi) :=
        fun j _ => (continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hP_l, Finset.mul_sum]
      rw [Finset.sum_eq_single l]
      · rw [intervalIntegral.integral_const_mul, mul_left_comm]
        have he := fourierCoeff2Pi_exp l l
        unfold fourierCoeff2Pi at he
        simp only [↓reduceIte] at he
        rw [he, mul_one]
      · intro j _ hjl
        rw [intervalIntegral.integral_const_mul, mul_left_comm]
        have he := fourierCoeff2Pi_exp j l
        unfold fourierCoeff2Pi at he
        simp only [hjl, ↓reduceIte] at he
        rw [he, mul_zero]
      · intro h; exact absurd (Finset.mem_Icc.mpr (abs_le.mp hlk)) h
    have hc0 : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        c * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = 0 := by
      have h := fourierCoeff2Pi_const c l
      unfold fourierCoeff2Pi at h
      rw [h]; simp [hl0]
    have hdg : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        d * clockHarmonic M κ α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
        d * ((2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          clockHarmonic M κ α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring
    rw [hPc, hc0, add_zero, hdg]
  -- Step 2: l2Inner2Pi r (P + c + d g_κ) = d * ‖r‖₂²
  have hinner : l2Inner2Pi (clockResidual M k κ) (fun α => P α + c + d * clockHarmonic M κ α) =
      d * (l2NormSq2Pi (clockResidual M k κ) : ℂ) := by
    unfold l2Inner2Pi
    have h1 : IntervalIntegrable (fun α => starRingEnd ℂ (clockResidual M k κ α) * P α)
        volume 0 (2 * Real.pi) := ((Complex.continuous_conj.comp hr_cont).mul hP_cont).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun α => starRingEnd ℂ (clockResidual M k κ α) * c)
        volume 0 (2 * Real.pi) := ((Complex.continuous_conj.comp hr_cont).mul continuous_const).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun α => starRingEnd ℂ (clockResidual M k κ α) * (d * clockHarmonic M κ α))
        volume 0 (2 * Real.pi) := ((Complex.continuous_conj.comp hr_cont).mul (continuous_const.mul hg_cont)).intervalIntegrable _ _
    have hfn : (fun α => starRingEnd ℂ (clockResidual M k κ α) * (P α + c + d * clockHarmonic M κ α)) =
        fun α => (starRingEnd ℂ (clockResidual M k κ α) * P α +
          starRingEnd ℂ (clockResidual M k κ α) * c) +
          starRingEnd ℂ (clockResidual M k κ α) * (d * clockHarmonic M κ α) := by
      funext α; ring
    rw [hfn, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      mul_add, mul_add]
    have hP0 : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (clockResidual M k κ α) * P α = 0 := by
      dsimp only [P]
      simp_rw [Finset.mul_sum]
      have hP_l2 : ∀ j ∈ Finset.Icc (-(k : ℤ)) k, IntervalIntegrable (fun α : ℝ =>
          starRingEnd ℂ (clockResidual M k κ α) *
            (pCoeff j * Complex.exp (Complex.I * (j : ℂ) * (α : ℂ)))) volume 0 (2 * Real.pi) :=
        fun j _ => ((Complex.continuous_conj.comp hr_cont).mul (continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hP_l2, Finset.mul_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hrew : (fun α => starRingEnd ℂ (clockResidual M k κ α) *
          (pCoeff j * Complex.exp (Complex.I * (j : ℂ) * (α : ℂ)))) =
          fun α => pCoeff j * (starRingEnd ℂ (clockResidual M k κ α) *
            Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))) := by funext α; ring
      rw [hrew, intervalIntegral.integral_const_mul, mul_left_comm]
      have hperp := l2Inner2Pi_clockResidual_exp' hM k κ (abs_le.mpr (Finset.mem_Icc.mp hj))
      unfold l2Inner2Pi at hperp
      rw [hperp, mul_zero]
    have hc0 : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (clockResidual M k κ α) * c = 0 := by
      have hrew : (fun α => starRingEnd ℂ (clockResidual M k κ α) * c) =
          fun α => c * (starRingEnd ℂ (clockResidual M k κ α) *
            Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (α : ℂ))) := by funext α; simp [mul_comm]
      rw [hrew, intervalIntegral.integral_const_mul, mul_left_comm]
      have hperp := l2Inner2Pi_clockResidual_exp' hM k κ (j := 0) (by simp)
      unfold l2Inner2Pi at hperp
      rw [hperp, mul_zero]
    have hdg : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (clockResidual M k κ α) * (d * clockHarmonic M κ α) =
        d * (l2NormSq2Pi (clockResidual M k κ) : ℂ) := by
      have hrew : (fun α => starRingEnd ℂ (clockResidual M k κ α) * (d * clockHarmonic M κ α)) =
          fun α => d * (starRingEnd ℂ (clockResidual M k κ α) * clockHarmonic M κ α) := by funext α; ring
      rw [hrew, intervalIntegral.integral_const_mul, mul_left_comm]
      congr 1
      -- l2Inner2Pi r g_κ = l2NormSq2Pi r (already proved in l2NormSq2Pi_clockResidual_eq!)
      have hself : l2Inner2Pi (clockResidual M k κ) (clockHarmonic M κ) =
          (l2NormSq2Pi (clockResidual M k κ) : ℂ) := by
        -- Use orthogonality directly: g_κ = r + ∑_{|j| ≤ k} ĝ_κ(j) e^{i j α}
        have hdecomp : ∀ α : ℝ, starRingEnd ℂ (clockResidual M k κ α) * clockHarmonic M κ α =
            starRingEnd ℂ (clockResidual M k κ α) * clockResidual M k κ α +
            ∑ j ∈ Finset.Icc (-(k : ℤ)) k, fourierCoeff2Pi (clockHarmonic M κ) j *
              (starRingEnd ℂ (clockResidual M k κ α) * Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))) := by
          intro α
          have hadd : clockHarmonic M κ α = clockResidual M k κ α +
              ∑ j ∈ Finset.Icc (-(k : ℤ)) k, fourierCoeff2Pi (clockHarmonic M κ) j *
                Complex.exp (Complex.I * (j : ℂ) * (α : ℂ)) := by unfold clockResidual; ring
          conv_lhs => rw [hadd, mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        unfold l2Inner2Pi
        simp_rw [hdecomp]
        have ha : IntervalIntegrable (fun α => starRingEnd ℂ (clockResidual M k κ α) * clockResidual M k κ α)
            volume 0 (2 * Real.pi) :=
          ((Complex.continuous_conj.comp hr_cont).mul hr_cont).intervalIntegrable _ _
        have hb : IntervalIntegrable (fun α => ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
            fourierCoeff2Pi (clockHarmonic M κ) j *
              (starRingEnd ℂ (clockResidual M k κ α) * Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))))
            volume 0 (2 * Real.pi) :=
          (continuous_finsetSum _ fun j _ => continuous_const.mul
            ((Complex.continuous_conj.comp hr_cont).mul
              (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
        have hb_j : ∀ j ∈ Finset.Icc (-(k : ℤ)) k, IntervalIntegrable (fun α : ℝ =>
            fourierCoeff2Pi (clockHarmonic M κ) j *
              (starRingEnd ℂ (clockResidual M k κ α) * Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))))
            volume 0 (2 * Real.pi) :=
          fun j _ => (continuous_const.mul ((Complex.continuous_conj.comp hr_cont).mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add ha hb, intervalIntegral.integral_finsetSum hb_j]
        have hz : ∑ j ∈ Finset.Icc (-(k : ℤ)) k, ∫ α in (0 : ℝ)..(2 * Real.pi),
            fourierCoeff2Pi (clockHarmonic M κ) j *
              (starRingEnd ℂ (clockResidual M k κ α) * Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [intervalIntegral.integral_const_mul]
          have hperp := l2Inner2Pi_clockResidual_exp' hM k κ (abs_le.mpr (Finset.mem_Icc.mp hj))
          unfold l2Inner2Pi at hperp
          have hpi : (2 * Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity))
          rw [(mul_eq_zero.mp hperp).resolve_left hpi, mul_zero]
        rw [hz, add_zero]
        unfold l2NormSq2Pi
        rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
        congr 1
        rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ofReal_integral]
        refine setIntegral_congr_fun measurableSet_Ioc fun α _ => ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      exact hself
    rw [hP0, hc0, add_zero, zero_add, hdg]
  unfold keplerProj
  rw [hhat, hinner, mul_div_cancel_right₀ d hr_ne]
  ring

/-- Cauchy-Schwarz inequality for `l2Inner2Pi` on continuous functions. -/
lemma norm_l2Inner2Pi_le {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v) :
    ‖l2Inner2Pi u v‖ ≤ Real.sqrt (l2NormSq2Pi u) * Real.sqrt (l2NormSq2Pi v) := by
  have hU_nonneg : 0 ≤ l2NormSq2Pi u := by
    unfold l2NormSq2Pi; exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _)
  have hV_nonneg : 0 ≤ l2NormSq2Pi v := by
    unfold l2NormSq2Pi; exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _)
  have hstep : ‖l2Inner2Pi u v‖ ≤ (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖u α‖ * ‖v α‖ := by
    unfold l2Inner2Pi
    rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun α => starRingEnd ℂ (u α) * v α) (by positivity)
    simpa [norm_mul, Complex.norm_conj] using h1
  -- Standard 2 t √A √B ≤ t A + t⁻¹ B quadratic Cauchy-Schwarz!
  have hcs_sq : ((2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖u α‖ * ‖v α‖) ^ 2 ≤
      l2NormSq2Pi u * l2NormSq2Pi v := by
    set A := l2NormSq2Pi u
    set B := l2NormSq2Pi v
    set C := (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖u α‖ * ‖v α‖
    have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * C * t + B := by
      intro t
      have hnonneg : 0 ≤ (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), (t * ‖u α‖ - ‖v α‖) ^ 2 :=
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _)
      have hexp : (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), (t * ‖u α‖ - ‖v α‖) ^ 2 =
          A * t ^ 2 - 2 * C * t + B := by
        have h1 : IntervalIntegrable (fun α => t ^ 2 * ‖u α‖ ^ 2) volume 0 (2 * Real.pi) :=
          (continuous_const.mul (hu.norm.pow 2)).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun α => (2 * t) * (‖u α‖ * ‖v α‖)) volume 0 (2 * Real.pi) :=
          (continuous_const.mul (hu.norm.mul hv.norm)).intervalIntegrable _ _
        have h3 : IntervalIntegrable (fun α => ‖v α‖ ^ 2) volume 0 (2 * Real.pi) :=
          (hv.norm.pow 2).intervalIntegrable _ _
        have hfn : (fun α => (t * ‖u α‖ - ‖v α‖) ^ 2) =
            fun α => (t ^ 2 * ‖u α‖ ^ 2 - (2 * t) * (‖u α‖ * ‖v α‖)) + ‖v α‖ ^ 2 := by
          funext α; ring
        rw [hfn, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        dsimp only [A, B, C, l2NormSq2Pi]; ring
      linarith
    rcases eq_or_lt_of_le hU_nonneg with hA0 | hApos
    · by_contra hgt; push Not at hgt
      rw [← hA0, zero_mul] at hgt
      have hCne : C ≠ 0 := by intro h; rw [h] at hgt; norm_num at hgt
      have hq := hquad ((B + 1) / (2 * C))
      rw [← hA0, zero_mul, zero_sub] at hq
      have hrew : 2 * C * ((B + 1) / (2 * C)) = B + 1 := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hCne)
      linarith
    · have hq := hquad (C / A)
      have hA_ne : A ≠ 0 := ne_of_gt hApos
      have hrew : A * (C / A) ^ 2 - 2 * C * (C / A) + B = (A * B - C ^ 2) / A := by
        field_simp [hA_ne]; ring
      rw [hrew, div_nonneg_iff] at hq
      rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  calc ‖l2Inner2Pi u v‖ ≤ (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖u α‖ * ‖v α‖ := hstep
    _ ≤ Real.sqrt (l2NormSq2Pi u * l2NormSq2Pi v) := Real.le_sqrt_of_sq_le hcs_sq
    _ = Real.sqrt (l2NormSq2Pi u) * Real.sqrt (l2NormSq2Pi v) := Real.sqrt_mul hU_nonneg _

/-- Uniform `O_M(1)` fixed-deficit operator-norm bound for `keplerProj` (Theorem 2(2)). -/
lemma keplerProj_uniform_bound {M : ℝ → ℝ} (hM : SmoothDegreeOneLift M)
    (hnonaff : ∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂) :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ q' : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → q' < k →
      ∀ l : ℤ, l ≠ 0 → |l| ≤ k →
        ∀ Y : ℝ → ℂ, Continuous Y → (∀ α, Y (α + 2 * Real.pi) = Y α) →
          ‖keplerProj M k (k - q') l Y‖ ≤ C_M * Real.sqrt (l2NormSq2Pi Y) := by
  have hA : 1 < clockA M := clockA_gt_one hM hnonaff
  have hDM : 0 < clockDM M := clockDM_pos hM
  refine ⟨1 + 2 * Real.sqrt (clockDM M) / (clockA M - 1), by positivity, fun q' => ?_⟩
  -- Pick k₀ so that for k ≥ k₀, (k / (k - q'))² ≤ 1 + (A - 1) / 2
  set ε := (clockA M - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  -- Choose k₀ > q' large enough that (k / (k - q'))² ≤ 1 + ε
  have htend : Filter.Tendsto (fun k : ℕ => ((k : ℝ) / ((k - q' : ℕ) : ℝ)) ^ 2)
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) / ((k - q' : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
      have hev : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) / ((k - q' : ℕ) : ℝ) =
          (1 - (q' : ℝ) * ((k : ℝ)⁻¹))⁻¹ := by
        filter_upwards [Filter.eventually_ge_atTop (q' + 1)] with k hk
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub : ((k - q' : ℕ) : ℝ) = (k : ℝ) - (q' : ℝ) := Nat.cast_sub (by omega)
        rw [hsub]
        field_simp [hk0]
      refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      have h0 : Filter.Tendsto (fun k : ℕ => 1 - (q' : ℝ) * ((k : ℝ)⁻¹)) Filter.atTop (nhds (1 - (q' : ℝ) * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      simpa using h0.inv₀ (by norm_num)
    simpa using h1.pow 2
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)))
  refine ⟨max k₀ (q' + 1), fun k hk hkq l _ _ Y hY_cont _ => ?_⟩
  have hκ_pos : 1 ≤ k - q' := by omega
  have hr_cont : Continuous (clockResidual M k (k - q')) := by
    unfold clockResidual
    exact (clockHarmonic_smooth hM (k - q')).continuous.sub
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hr_pos : 0 < l2NormSq2Pi (clockResidual M k (k - q')) :=
    l2NormSq2Pi_clockResidual_pos hM hnonaff k (k - q') hκ_pos
  have hr_lb : (clockA M - 1) / (2 * Real.sqrt (clockDM M)) ≤
      Real.sqrt (l2NormSq2Pi (clockResidual M k (k - q'))) := by
    have hlt : ((k : ℝ) / ((k - q' : ℕ) : ℝ)) ^ 2 < 1 + ε := hk₀ k (le_trans (le_max_left _ _) hk)
    have hpb := clockResidual_parseval_lower_bound hM k (k - q') hκ_pos
    have hge : ε ≤ clockA M - ((k : ℝ) / ((k - q' : ℕ) : ℝ)) ^ 2 := by
      dsimp only [ε] at hlt ⊢; linarith
    calc (clockA M - 1) / (2 * Real.sqrt (clockDM M))
        = ε / Real.sqrt (clockDM M) := by dsimp only [ε]; ring
      _ ≤ max 0 (clockA M - ((k : ℝ) / ((k - q' : ℕ) : ℝ)) ^ 2) / Real.sqrt (clockDM M) :=
          div_le_div_of_nonneg_right (le_trans hge (le_max_right _ _)) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (l2NormSq2Pi (clockResidual M k (k - q'))) := hpb
  -- Bound ‖fourierCoeff2Pi Y l‖ ≤ ‖Y‖₂ and ‖fourierCoeff2Pi g_κ l‖ ≤ 1
  have hYl : ‖fourierCoeff2Pi Y l‖ ≤ Real.sqrt (l2NormSq2Pi Y) := by
    have heq : fourierCoeff2Pi Y l = l2Inner2Pi (fun α => Complex.exp (Complex.I * (l : ℂ) * (α : ℂ))) Y := by
      unfold fourierCoeff2Pi l2Inner2Pi
      congr 1; refine intervalIntegral.integral_congr fun α _ => ?_
      rw [← Complex.exp_conj, mul_comm]
      congr 2; simp [mul_assoc]
    rw [heq]
    have h1 := norm_l2Inner2Pi_le (u := fun α : ℝ => Complex.exp (Complex.I * (l : ℂ) * (α : ℂ)))
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) hY_cont
    have hn1 : l2NormSq2Pi (fun α => Complex.exp (Complex.I * (l : ℂ) * (α : ℂ))) = 1 := by
      unfold l2NormSq2Pi
      have hpt : ∀ α : ℝ, ‖Complex.exp (Complex.I * (l : ℂ) * (α : ℂ))‖ ^ 2 = 1 := fun α => by
        rw [show Complex.I * (l : ℂ) * (α : ℂ) = (((l : ℝ) * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_pow]
      simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
      field_simp [ne_of_gt Real.pi_pos]
    simpa [hn1] using h1
  have hgl : ‖fourierCoeff2Pi (clockHarmonic M (k - q')) l‖ ≤ 1 := by
    have hP := hasSum_sq_fourierCoeff2Pi (clockHarmonic_smooth hM (k - q')).continuous
      (clockHarmonic_periodic hM (k - q'))
    rw [l2NormSq2Pi_clockHarmonic] at hP
    have h1 : ‖fourierCoeff2Pi (clockHarmonic M (k - q')) l‖ ^ 2 ≤ 1 := by
      simpa using sum_le_hasSum ({l} : Finset ℤ) (fun _ _ => sq_nonneg _) hP
    nlinarith [norm_nonneg (fourierCoeff2Pi (clockHarmonic M (k - q')) l)]
  have hinner_bd : ‖l2Inner2Pi (clockResidual M k (k - q')) Y‖ ≤
      Real.sqrt (l2NormSq2Pi (clockResidual M k (k - q'))) * Real.sqrt (l2NormSq2Pi Y) :=
    norm_l2Inner2Pi_le hr_cont hY_cont
  unfold keplerProj
  calc ‖fourierCoeff2Pi Y l - fourierCoeff2Pi (clockHarmonic M (k - q')) l *
          (l2Inner2Pi (clockResidual M k (k - q')) Y / (l2NormSq2Pi (clockResidual M k (k - q')) : ℂ))‖
      ≤ ‖fourierCoeff2Pi Y l‖ + ‖fourierCoeff2Pi (clockHarmonic M (k - q')) l‖ *
          (‖l2Inner2Pi (clockResidual M k (k - q')) Y‖ / l2NormSq2Pi (clockResidual M k (k - q'))) := by
        have htri := norm_sub_le (fourierCoeff2Pi Y l)
          (fourierCoeff2Pi (clockHarmonic M (k - q')) l *
            (l2Inner2Pi (clockResidual M k (k - q')) Y / (l2NormSq2Pi (clockResidual M k (k - q')) : ℂ)))
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)] at htri
        exact htri
    _ ≤ Real.sqrt (l2NormSq2Pi Y) + 1 *
          ((Real.sqrt (l2NormSq2Pi (clockResidual M k (k - q'))) * Real.sqrt (l2NormSq2Pi Y)) /
            l2NormSq2Pi (clockResidual M k (k - q'))) := by
        refine add_le_add hYl (mul_le_mul hgl (div_le_div_of_nonneg_right hinner_bd (le_of_lt hr_pos))
          (div_nonneg (norm_nonneg _) (le_of_lt hr_pos)) zero_le_one)
    _ = (1 + (Real.sqrt (l2NormSq2Pi (clockResidual M k (k - q'))))⁻¹) * Real.sqrt (l2NormSq2Pi Y) := by
        have hsq : l2NormSq2Pi (clockResidual M k (k - q')) =
            Real.sqrt (l2NormSq2Pi (clockResidual M k (k - q'))) *
              Real.sqrt (l2NormSq2Pi (clockResidual M k (k - q'))) :=
          (Real.mul_self_sqrt (le_of_lt hr_pos)).symm
        have hsr : Real.sqrt (l2NormSq2Pi (clockResidual M k (k - q'))) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr hr_pos)
        conv_lhs => rw [hsq]
        field_simp [hsr]
        rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
        ring
    _ ≤ (1 + 2 * Real.sqrt (clockDM M) / (clockA M - 1)) * Real.sqrt (l2NormSq2Pi Y) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hinv : (Real.sqrt (l2NormSq2Pi (clockResidual M k (k - q'))))⁻¹ ≤
            ((clockA M - 1) / (2 * Real.sqrt (clockDM M)))⁻¹ :=
          (inv_le_inv₀ (Real.sqrt_pos.mpr hr_pos) (by positivity)).mpr hr_lb
        rw [inv_div] at hinv
        linarith

/-! ## 3. Mode Extraction under Additive Periodic Backgrounds & Theorem 2 -/

/-- Helper: a continuous function vanishing a.e. on `[0, 2π]` vanishes everywhere on `[0, 2π]`. -/
lemma continuous_eq_zero_of_ae_Icc {f : ℝ → ℂ} (hf : Continuous f)
    (hae : ∀ᵐ α ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))), f α = 0) :
    ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f α = 0 := by
  intro α hα
  by_contra hne
  have hpos : 0 < ‖f α‖ := norm_pos_iff.mpr hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf.norm.continuousAt (x := α))
    (‖f α‖ / 2) (half_pos hpos)
  set a := max 0 (α - δ / 2)
  set b := min (2 * Real.pi) (α + δ / 2)
  have hab : a < b := by
    dsimp only [a, b]
    have hpi : 0 < 2 * Real.pi := by positivity
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨hpi, by linarith [hα.2]⟩, ⟨by linarith [hα.1], by linarith⟩⟩
  have hsub : Set.Ioo a b ⊆ Set.Icc 0 (2 * Real.pi) := fun x hx =>
    ⟨le_trans (le_max_left _ _) (le_of_lt hx.1), le_trans (le_of_lt hx.2) (min_le_left _ _)⟩
  have hpos_meas : (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) (Set.Ioo a b) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
  have hnull : (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) {x | f x ≠ 0} = 0 := ae_iff.mp hae
  have hsub_ne : Set.Ioo a b ⊆ {x | f x ≠ 0} := by
    intro x hx hfx
    have hdist : dist x α < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (0 : ℝ) (α - δ / 2), min_le_right (2 * Real.pi) (α + δ / 2), hx.1, hx.2]
    have hclose := hδ hdist
    rw [Real.dist_eq, hfx, norm_zero, abs_lt] at hclose
    linarith
  exact hpos_meas (measure_mono_null hsub_ne hnull)

/-- Helper: translating a `2π`-periodic `L¹([T, U] × [0, 2π])` function by any real shift `c`
preserves integrability on `[T, U] × [0, 2π]`. -/
lemma integrableOn_periodic_shift {T U : ℝ} {Bm : ℝ → ℝ → ℝ}
    (hBmp : ∀ E φ, Bm E (φ + 2 * Real.pi) = Bm E φ)
    (hBmi : IntegrableOn (fun x : ℝ × ℝ => Bm x.1 x.2)
      (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume) (c : ℝ) :
    IntegrableOn (fun x : ℝ × ℝ => Bm x.1 (x.2 - c))
      (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume := by
  have hper_z : ∀ (E : ℝ) (m : ℤ) (φ : ℝ), Bm E (φ + (m : ℝ) * (2 * Real.pi)) = Bm E φ := by
    intro E m φ
    have hper : Function.Periodic (Bm E) (2 * Real.pi) := hBmp E
    have h := hper.int_mul m φ
    simpa [zsmul_eq_mul] using h
  have htile : ∀ m : ℤ, IntegrableOn (fun x : ℝ × ℝ => Bm x.1 x.2)
      (Set.Icc T U ×ˢ Set.Icc ((m : ℝ) * (2 * Real.pi)) (((m : ℝ) + 1) * (2 * Real.pi))) volume := by
    intro m
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subRight ((m : ℝ) * (2 * Real.pi)))
    have hmp : MeasurePreserving e volume volume :=
      (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume _)
    have hint_pre : IntegrableOn ((fun x : ℝ × ℝ => Bm x.1 x.2) ∘ e)
        (e ⁻¹' (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi))) volume :=
      (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hBmi
    have hmaps : Set.Icc T U ×ˢ Set.Icc ((m : ℝ) * (2 * Real.pi)) (((m : ℝ) + 1) * (2 * Real.pi)) ⊆
        e ⁻¹' (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      intro x hx
      change (x.1, x.2 - (m : ℝ) * (2 * Real.pi)) ∈ Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)
      exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have heq : Set.EqOn (fun x : ℝ × ℝ => Bm x.1 x.2)
        ((fun x : ℝ × ℝ => Bm x.1 x.2) ∘ e)
        (Set.Icc T U ×ˢ Set.Icc ((m : ℝ) * (2 * Real.pi)) (((m : ℝ) + 1) * (2 * Real.pi))) := by
      intro x _
      change Bm x.1 x.2 = Bm x.1 (x.2 - (m : ℝ) * (2 * Real.pi))
      have h := hper_z x.1 (-m) x.2
      have hrew : x.2 + ((-m : ℤ) : ℝ) * (2 * Real.pi) = x.2 - (m : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [hrew] at h
      exact h.symm
    exact (hint_pre.mono_set hmaps).congr_fun heq.symm (measurableSet_Icc.prod measurableSet_Icc)
  set m : ℤ := ⌊(-c) / (2 * Real.pi)⌋
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlo : (m : ℝ) * (2 * Real.pi) ≤ -c := by
    have := Int.floor_le ((-c) / (2 * Real.pi)); rwa [le_div_iff₀ hpi] at this
  have hhi : -c < ((m : ℝ) + 1) * (2 * Real.pi) := by
    have := Int.lt_floor_add_one ((-c) / (2 * Real.pi)); rwa [div_lt_iff₀ hpi] at this
  have hunion : IntegrableOn (fun x : ℝ × ℝ => Bm x.1 x.2)
      ((Set.Icc T U ×ˢ Set.Icc ((m : ℝ) * (2 * Real.pi)) (((m : ℝ) + 1) * (2 * Real.pi))) ∪
       (Set.Icc T U ×ˢ Set.Icc (((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) ((((m + 1 : ℤ) : ℝ) + 1) * (2 * Real.pi))))
      volume :=
    (htile m).union (htile (m + 1))
  let ec : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subRight c)
  have hmp_c : MeasurePreserving ec volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume c)
  have hmaps_c : Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi) ⊆
      ec ⁻¹' ((Set.Icc T U ×ˢ Set.Icc ((m : ℝ) * (2 * Real.pi)) (((m : ℝ) + 1) * (2 * Real.pi))) ∪
        (Set.Icc T U ×ˢ Set.Icc (((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) ((((m + 1 : ℤ) : ℝ) + 1) * (2 * Real.pi)))) := by
    intro x hx
    have hec : ec x = (x.1, x.2 - c) := rfl
    rw [Set.mem_preimage, hec]
    cases le_or_gt (x.2 - c) (((m : ℝ) + 1) * (2 * Real.pi)) with
    | inl hle => exact Or.inl ⟨hx.1, by linarith [hx.2.1], hle⟩
    | inr hgt =>
      refine Or.inr ⟨hx.1, ?_, ?_⟩
      · push_cast; linarith
      · push_cast; linarith [hx.2.2]
  exact ((hmp_c.integrableOn_comp_preimage ec.measurableEmbedding).mpr hunion).mono_set hmaps_c

/-- Helper: extracting the `(l, s * κ)` Fourier mode of `∫ (λ P)^k dρ` under arbitrary additive
periodic backgrounds (works uniformly for `s = 1` with any clock, and `s = -1` with non-affine clock). -/
lemma periodic_bg_mode_eq {cfg : TwoCycleConfig} {M : ℝ → ℝ} {lamMin lamMax V U : ℝ}
    {ρ₁ ρ₂ : Measure (ℝ × Vec3)} {B₁ B₂ : ℝ → ℝ → ℝ → ℝ}
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hM : SmoothDegreeOneLift M)
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hB₁ : AdditivePeriodicBg M 0 U B₁)
    (hB₂ : AdditivePeriodicBg M 0 U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure 0 U),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2)
    (s : ℤ) (hs : s = 1 ∨ (s = -1 ∧ ∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂))
    (k p q' : ℕ) (hp : p < k) (hq' : q' < k) :
    ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg s k x.2 (p, q') ∂ρ₁ =
    ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg s k x.2 (p, q') ∂ρ₂ := by
  have hk : 1 ≤ k := by omega
  have hs_pm : s = -1 ∨ s = 1 := by rcases hs with rfl | ⟨rfl, _⟩; exact Or.inr rfl; exact Or.inl rfl
  have hU0 : 0 ≤ U := by
    have : 0 < lamMax := lt_trans hlamMin hlam
    have : 0 < cfg.a := cfg.ha; have : 0 < cfg.b := cfg.hb
    have : 0 ≤ lamMax * (V + cfg.a + cfg.b) ^ 2 := by positivity
    linarith
  obtain ⟨B0₁, Ba₁, Bs₁, Bm₁, hdec₁, hBa₁p, hBs₁p, hBm₁p, hB0₁i, hBa₁i, hBs₁i, hBm₁i⟩ := hB₁.decomp
  obtain ⟨B0₂, Ba₂, Bs₂, Bm₂, hdec₂, hBa₂p, hBs₂p, hBm₂p, hB0₂i, hBa₂i, hBs₂i, hBm₂i⟩ := hB₂.decomp
  -- Set up the two-phase product measure on [0, 2π]² (equivalent to volume.restrict [0, 2π] × volume.restrict [0, 2π])
  set μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
  have hpi_ne : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hspec_vol : ∀ᵐ x ∂((volume.restrict (Set.Icc (0 : ℝ) U)).prod (μI.prod μI)),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) x.1 x.2.1 x.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) x.1 x.2.1 x.2.2 := by
    have hbase : baseObsMeasure 0 U =
        (ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi)⁻¹) •
          ((volume.restrict (Set.Icc (0 : ℝ) U)).prod (μI.prod μI)) := by
      unfold baseObsMeasure
      rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_smul_right,
        Measure.prod_smul_right, smul_smul]
    rw [hbase, ae_iff, Measure.smul_apply, smul_eq_mul] at hspec
    rw [ae_iff]
    exact (mul_eq_zero.mp hspec).resolve_left (mul_ne_zero hpi_ne hpi_ne)
  -- Extract a.e. α ∈ [0, 2π], a.e. δ ∈ [0, 2π]: Q_k(α, δ) equality AND integrability of Ba, Bs, Bm
  have hQ_ae : ∀ᵐ α ∂μI, ∀ᵐ δ ∂μI,
      recoilMoment U k (fun E => recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) E α δ) =
      recoilMoment U k (fun E => recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) E α δ) := by
    have hswapped : ∀ᵐ y ∂((μI.prod μI).prod (volume.restrict (Set.Icc (0 : ℝ) U))),
        recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) y.2 y.1.1 y.1.2 =
        recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) y.2 y.1.1 y.1.2 :=
      (Measure.measurePreserving_swap (μ := μI.prod μI) (ν := volume.restrict (Set.Icc (0 : ℝ) U))).quasiMeasurePreserving.ae hspec_vol
    have h1 := Measure.ae_ae_of_ae_prod hswapped
    have h2 := Measure.ae_ae_of_ae_prod h1
    filter_upwards [h2] with α hα
    filter_upwards [hα] with δ hδ
    unfold recoilMoment
    rw [intervalIntegral.integral_of_le hU0, intervalIntegral.integral_of_le hU0]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hδ] with E hE
    rw [hE]
  -- Helper: IntegrableOn F ([0, U] × [0, 2π]) gives a.e. slice integrability AND IntegrableOn of weighted recoilMoment!
  have hslice_int : ∀ (F : ℝ → ℝ → ℝ),
      IntegrableOn (fun x : ℝ × ℝ => F x.1 x.2) (Set.Icc 0 U ×ˢ Set.Icc 0 (2 * Real.pi)) volume →
      (∀ᵐ θ ∂μI, IntegrableOn (fun E => F E θ) (Set.Icc 0 U) volume) ∧
      IntegrableOn (fun θ => recoilMoment U k (fun E => F E θ)) (Set.Icc 0 (2 * Real.pi)) volume := by
    intro F hFi
    have hprod : Integrable (fun x : ℝ × ℝ => F x.1 x.2) ((volume.restrict (Set.Icc 0 U)).prod μI) := by
      unfold IntegrableOn at hFi
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hFi
    have hae_sl : ∀ᵐ θ ∂μI, IntegrableOn (fun E => F E θ) (Set.Icc 0 U) volume :=
      hprod.prod_left_ae
    -- Multiply by bounded continuous weight E^{k - 1/2} on [0, U]
    have hwt : Integrable (fun x : ℝ × ℝ => x.1 ^ ((k : ℝ) - 1 / 2) * F x.1 x.2)
        ((volume.restrict (Set.Ioc 0 U)).prod μI) := by
      have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hcont : ContinuousOn (fun E : ℝ => E ^ ((k : ℝ) - 1 / 2)) (Set.Icc 0 U) :=
        ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)
      have hprod_ioc : Integrable (fun x : ℝ × ℝ => F x.1 x.2) ((volume.restrict (Set.Ioc 0 U)).prod μI) :=
        hprod.mono_measure (Measure.prod_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) le_rfl)
      refine hprod_ioc.bdd_mul (c := (max 1 U) ^ k) ?_ ?_
      · exact ((hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with x hx
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hx.1) _)]
        calc x.1 ^ ((k : ℝ) - 1 / 2)
            ≤ (max 1 U) ^ ((k : ℝ) - 1 / 2) :=
              Real.rpow_le_rpow (le_of_lt hx.1) (le_trans hx.2 (le_max_right 1 U)) (by linarith)
          _ ≤ (max 1 U) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left 1 U) (by linarith)
          _ = (max 1 U) ^ k := Real.rpow_natCast _ _
    have hmom_int : Integrable (fun θ => recoilMoment U k (fun E => F E θ)) μI := by
      have heq : (fun θ => recoilMoment U k (fun E => F E θ)) =
          fun θ => ((k : ℝ) + 1 / 2) * ∫ E, E ^ ((k : ℝ) - 1 / 2) * F E θ ∂(volume.restrict (Set.Ioc 0 U)) := by
        funext θ; unfold recoilMoment; rw [intervalIntegral.integral_of_le hU0]
      rw [heq]
      exact (hwt.swap.integral_prod_left).const_mul _
    exact ⟨hae_sl, hmom_int⟩
  have hBa₁s := hslice_int Ba₁ hBa₁i
  have hBa₂s := hslice_int Ba₂ hBa₂i
  have hBs₁s := hslice_int Bs₁ hBs₁i
  have hBs₂s := hslice_int Bs₂ hBs₂i
  -- Define constants c_s (from Bs) and d_s (from Bm) at sidereal mode κ_s = s * (k - q')
  set κ : ℕ := k - q'
  have hκ_pos : 1 ≤ κ := by omega
  set mδ : ℤ := s * (κ : ℤ)
  have hmδ_ne : mδ ≠ 0 := by
    dsimp only [mδ]; rcases hs_pm with rfl | rfl <;> omega
  let cBs : ℂ :=
    fourierCoeff2Pi (fun δ => ((recoilMoment U k (fun E => Bs₁ E δ) : ℝ) : ℂ)) mδ -
    fourierCoeff2Pi (fun δ => ((recoilMoment U k (fun E => Bs₂ E δ) : ℝ) : ℂ)) mδ
  let dBm : ℂ :=
    fourierCoeff2Pi (fun φ => ((recoilMoment U k (fun E => Bm₁ E φ) : ℝ) : ℂ)) mδ -
    fourierCoeff2Pi (fun φ => ((recoilMoment U k (fun E => Bm₂ E φ) : ℝ) : ℂ)) mδ
  let pCoeffDiff : ℤ → ℂ := fun m =>
    (∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg s k x.2 ((k - m).toNat, q') ∂ρ₁) -
    (∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg s k x.2 ((k - m).toNat, q') ∂ρ₂)
  let Pdiff : ℝ → ℂ := fun α =>
    ∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))
  -- For a.e. α ∈ [0, 2π], taking the mδ Fourier mode in δ gives Pdiff α + cBs + dBm * exp(-i mδ M α) = 0!
  have hα_ae : ∀ᵐ α ∂μI,
      Pdiff α + cBs + dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ)) = 0 := by
    filter_upwards [hQ_ae, hBa₁s.1, hBa₂s.1] with α hQα hBa₁α hBa₂α
    have hBm₁α := hslice_int (fun E δ => Bm₁ E (δ - M α)) (integrableOn_periodic_shift hBm₁p hBm₁i (M α))
    have hBm₂α := hslice_int (fun E δ => Bm₂ E (δ - M α)) (integrableOn_periodic_shift hBm₂p hBm₂i (M α))
    -- Pointwise equality for a.e. δ ∈ [0, 2π] of expanded recoil moments
    have hδ_ae : ∀ᵐ δ ∂μI,
        ((recoilMoment U k B0₁ + recoilMoment U k (fun E => Ba₁ E α) +
          recoilMoment U k (fun E => Bs₁ E δ) + recoilMoment U k (fun E => Bm₁ E (δ - M α)) +
          ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ₁ : ℝ) : ℂ) =
        ((recoilMoment U k B0₂ + recoilMoment U k (fun E => Ba₂ E α) +
          recoilMoment U k (fun E => Bs₂ E δ) + recoilMoment U k (fun E => Bm₂ E (δ - M α)) +
          ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ₂ : ℝ) : ℂ) := by
      filter_upwards [hQα, hBs₁s.1, hBs₂s.1, hBm₁α.1, hBm₂α.1] with δ hQδ hBs₁δ hBs₂δ hBm₁δ hBm₂δ
      have hUc : lamMax * (V + ‖twoCycleVel cfg α δ‖) ^ 2 ≤ U := by
        have hle : V + ‖twoCycleVel cfg α δ‖ ≤ V + cfg.a + cfg.b := by
          linarith [twoCycleVel_norm_le cfg α δ]
        have hsq : (V + ‖twoCycleVel cfg α δ‖) ^ 2 ≤ (V + cfg.a + cfg.b) ^ 2 := by
          nlinarith [norm_nonneg (twoCycleVel cfg α δ)]
        calc lamMax * (V + ‖twoCycleVel cfg α δ‖) ^ 2
            ≤ lamMax * (V + cfg.a + cfg.b) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (le_of_lt (lt_trans hlamMin hlam))
          _ ≤ U := hU
      have hB1_int : IntegrableOn (fun E => B₁ E α δ) (Set.Icc 0 U) volume := by
        have : (fun E => B₁ E α δ) = fun E => ((B0₁ E + Ba₁ E α) + Bs₁ E δ) + Bm₁ E (δ - M α) := by
          funext E; rw [hdec₁ E α δ]
        rw [this]; exact ((hB0₁i.add hBa₁α).add hBs₁δ).add hBm₁δ
      have hB2_int : IntegrableOn (fun E => B₂ E α δ) (Set.Icc 0 U) volume := by
        have : (fun E => B₂ E α δ) = fun E => ((B0₂ E + Ba₂ E α) + Bs₂ E δ) + Bm₂ E (δ - M α) := by
          funext E; rw [hdec₂ E α δ]
        rw [this]; exact ((hB0₂i.add hBa₂α).add hBs₂δ).add hBm₂δ
      have hQ1 := recoilMoment_eq lamMin lamMax V U ρ₁ (fun E => B₁ E α δ) (twoCycleVel cfg α δ) k
        hlamMin hlam hV hk hUc hρ₁ hB1_int
      have hQ2 := recoilMoment_eq lamMin lamMax V U ρ₂ (fun E => B₂ E α δ) (twoCycleVel cfg α δ) k
        hlamMin hlam hV hk hUc hρ₂ hB2_int
      -- Expand recoilMoment U k (B_r · α δ) into its 4 additive terms
      have hmom_add : ∀ (f g : ℝ → ℝ), IntegrableOn f (Set.Icc 0 U) volume →
          IntegrableOn g (Set.Icc 0 U) volume →
          recoilMoment U k (fun E => f E + g E) = recoilMoment U k f + recoilMoment U k g := by
        intro f g hf hg
        have hwt_int : ∀ h : ℝ → ℝ, IntegrableOn h (Set.Icc 0 U) volume →
            IntervalIntegrable (fun E => E ^ ((k : ℝ) - 1 / 2) * h E) volume 0 U := by
          intro h hh
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hU0]
          have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hcont : ContinuousOn (fun E : ℝ => E ^ ((k : ℝ) - 1 / 2)) (Set.Icc 0 U) :=
            ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)
          refine (hh.mono_set Set.Ioc_subset_Icc_self).bdd_mul (c := (max 1 U) ^ k)
            ((hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hE.1) _)]
          calc E ^ ((k : ℝ) - 1 / 2)
              ≤ (max 1 U) ^ ((k : ℝ) - 1 / 2) :=
                Real.rpow_le_rpow (le_of_lt hE.1) (le_trans hE.2 (le_max_right 1 U)) (by linarith)
            _ ≤ (max 1 U) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left 1 U) (by linarith)
            _ = (max 1 U) ^ k := Real.rpow_natCast _ _
        unfold recoilMoment
        simp_rw [mul_add]
        rw [intervalIntegral.integral_add (hwt_int f hf) (hwt_int g hg), mul_add]
      have hB1_split : recoilMoment U k (fun E => B₁ E α δ) =
          recoilMoment U k B0₁ + recoilMoment U k (fun E => Ba₁ E α) +
          recoilMoment U k (fun E => Bs₁ E δ) + recoilMoment U k (fun E => Bm₁ E (δ - M α)) := by
        have h12 : IntegrableOn (fun E => B0₁ E + Ba₁ E α) (Set.Icc 0 U) volume := hB0₁i.add hBa₁α
        have h123 : IntegrableOn (fun E => (B0₁ E + Ba₁ E α) + Bs₁ E δ) (Set.Icc 0 U) volume := h12.add hBs₁δ
        have hfn1 : (fun E => B₁ E α δ) = fun E => ((B0₁ E + Ba₁ E α) + Bs₁ E δ) + Bm₁ E (δ - M α) := by
          funext E; rw [hdec₁ E α δ]
        rw [hfn1, hmom_add _ _ h123 hBm₁δ, hmom_add _ _ h12 hBs₁δ, hmom_add _ _ hB0₁i hBa₁α]
      have hB2_split : recoilMoment U k (fun E => B₂ E α δ) =
          recoilMoment U k B0₂ + recoilMoment U k (fun E => Ba₂ E α) +
          recoilMoment U k (fun E => Bs₂ E δ) + recoilMoment U k (fun E => Bm₂ E (δ - M α)) := by
        have h12 : IntegrableOn (fun E => B0₂ E + Ba₂ E α) (Set.Icc 0 U) volume := hB0₂i.add hBa₂α
        have h123 : IntegrableOn (fun E => (B0₂ E + Ba₂ E α) + Bs₂ E δ) (Set.Icc 0 U) volume := h12.add hBs₂δ
        have hfn2 : (fun E => B₂ E α δ) = fun E => ((B0₂ E + Ba₂ E α) + Bs₂ E δ) + Bm₂ E (δ - M α) := by
          funext E; rw [hdec₂ E α δ]
        rw [hfn2, hmom_add _ _ h123 hBm₂δ, hmom_add _ _ h12 hBs₂δ, hmom_add _ _ hB0₂i hBa₂α]
      have hQeq : recoilMoment U k (fun E => recoilSpectrum (fun E => B₁ E α δ) ρ₁ E (twoCycleVel cfg α δ)) =
          recoilMoment U k (fun E => recoilSpectrum (fun E => B₂ E α δ) ρ₂ E (twoCycleVel cfg α δ)) := hQδ
      rw [hQ1, hQ2, hB1_split, hB2_split] at hQeq
      exact congr_arg Complex.ofReal hQeq
    -- Integrate both sides against (2π)⁻¹ exp(-i mδ δ) on [0, 2π]!
    have hint_mod : ∀ (f : ℝ → ℝ), IntegrableOn f (Set.Icc 0 (2 * Real.pi)) volume →
        IntervalIntegrable (fun δ => (f δ : ℂ) * Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)))
          volume 0 (2 * Real.pi) := by
      intro f hf
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      have hfC : IntegrableOn (fun δ => (f δ : ℂ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
        (Complex.ofRealCLM.integrable_comp (hf.mono_set Set.Ioc_subset_Icc_self))
      refine hfC.mul_bdd ?_ ?_ (c := 1)
      · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      · filter_upwards with δ
        rw [show -Complex.I * (mδ : ℂ) * (δ : ℂ) = (((-(mδ : ℝ) * δ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    -- Translation identity for Bm Fourier coefficient
    have hBm_shift : ∀ (Bm : ℝ → ℝ → ℝ),
        (∀ E φ, Bm E (φ + 2 * Real.pi) = Bm E φ) →
        fourierCoeff2Pi (fun δ => ((recoilMoment U k (fun E => Bm E (δ - M α)) : ℝ) : ℂ)) mδ =
        fourierCoeff2Pi (fun φ => ((recoilMoment U k (fun E => Bm E φ) : ℝ) : ℂ)) mδ *
          Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ)) := by
      intro Bm hBmp
      have hper_mom : Function.Periodic (fun φ => recoilMoment U k (fun E => Bm E φ)) (2 * Real.pi) := by
        intro φ
        change recoilMoment U k (fun E => Bm E (φ + 2 * Real.pi)) = recoilMoment U k (fun E => Bm E φ)
        congr 1; funext E; exact hBmp E φ
      have hfn_per : Function.Periodic (fun φ : ℝ =>
          ((recoilMoment U k (fun E => Bm E φ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (mδ : ℂ) * (φ : ℂ))) (2 * Real.pi) := by
        intro φ
        change ((recoilMoment U k (fun E => Bm E (φ + 2 * Real.pi)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (mδ : ℂ) * ((φ + 2 * Real.pi : ℝ) : ℂ)) = _
        have hm' : recoilMoment U k (fun E => Bm E (φ + 2 * Real.pi)) = recoilMoment U k (fun E => Bm E φ) :=
          hper_mom φ
        rw [hm']; congr 1
        rw [show -Complex.I * (mδ : ℂ) * ((φ + 2 * Real.pi : ℝ) : ℂ) =
          -Complex.I * (mδ : ℂ) * (φ : ℂ) + ((-mδ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      unfold fourierCoeff2Pi
      have hrew : ∀ δ : ℝ, ((recoilMoment U k (fun E => Bm E (δ - M α)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) =
          Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ)) *
            (((recoilMoment U k (fun E => Bm E (δ - M α)) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (mδ : ℂ) * ((δ - M α : ℝ) : ℂ))) := by
        intro δ
        have hexp : Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ)) *
            Complex.exp (-Complex.I * (mδ : ℂ) * ((δ - M α : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hexp]; ring
      simp_rw [hrew, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_comp_sub_right (fun φ =>
        ((recoilMoment U k (fun E => Bm E φ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (mδ : ℂ) * (φ : ℂ))) (M α)]
      have hper_int := hfn_per.intervalIntegral_add_eq (t := -M α) (s := 0)
      have h0 : 0 - M α = -M α := zero_sub _
      have h1 : 2 * Real.pi - M α = -M α + 2 * Real.pi := by ring
      rw [h0, h1, hper_int, zero_add]
      ring
    -- Signal Fourier coefficient in δ at mode mδ = s * (k - q')
    have hsig_fc : ∀ (ρ : Measure (ℝ × Vec3)) (hρ : IsCompactJointMeasure lamMin lamMax V ρ),
        fourierCoeff2Pi (fun δ => ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ)) mδ =
        ∑ m ∈ Finset.Icc (-(k : ℤ)) k,
          (∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg s k x.2 ((k - m).toNat, q') ∂ρ) *
            Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) := by
      intro ρ hρ
      unfold fourierCoeff2Pi
      simp_rw [moment_trig_expand cfg s hs_pm ρ hρ k α]
      have hprod_sum : ∀ δ : ℝ,
          (∑ mn ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k,
            (∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg s k x.2 ((k - mn.1).toNat, (k - s * mn.2).toNat) ∂ρ) *
              Complex.exp (Complex.I * ((mn.1 : ℂ) * (α : ℂ) + (mn.2 : ℂ) * (δ : ℂ)))) *
          Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) =
          ∑ mn ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k,
            ((∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg s k x.2 ((k - mn.1).toNat, (k - s * mn.2).toNat) ∂ρ) *
              Complex.exp (Complex.I * (mn.1 : ℂ) * (α : ℂ))) *
            Complex.exp (Complex.I * ((mn.2 - mδ : ℤ) : ℂ) * (δ : ℂ)) := by
        intro δ; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun mn _ => ?_
        have hexp : Complex.exp (Complex.I * ((mn.1 : ℂ) * (α : ℂ) + (mn.2 : ℂ) * (δ : ℂ))) *
            Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) =
            Complex.exp (Complex.I * (mn.1 : ℂ) * (α : ℂ)) *
              Complex.exp (Complex.I * ((mn.2 - mδ : ℤ) : ℂ) * (δ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [mul_assoc, hexp, ← mul_assoc]
      simp_rw [hprod_sum]
      have hint_mn : ∀ mn ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k,
          IntervalIntegrable (fun δ : ℝ =>
            ((∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg s k x.2 ((k - mn.1).toNat, (k - s * mn.2).toNat) ∂ρ) *
              Complex.exp (Complex.I * (mn.1 : ℂ) * (α : ℂ))) *
            Complex.exp (Complex.I * ((mn.2 - mδ : ℤ) : ℂ) * (δ : ℂ))) volume 0 (2 * Real.pi) :=
        fun mn _ => (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint_mn, Finset.mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmδ_mem : mδ ∈ Finset.Icc (-(k : ℤ)) k := by
        rw [Finset.mem_Icc]; dsimp only [mδ]; rcases hs_pm with rfl | rfl <;> omega
      rw [Finset.sum_eq_single mδ]
      · dsimp only
        rw [intervalIntegral.integral_const_mul, sub_self, Int.cast_zero, mul_zero,
          show (fun x : ℝ => Complex.exp (0 * (x : ℂ))) = fun _ => (1 : ℂ) by funext x; simp,
          intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_one]
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
        have hpi_cast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
        have hq_eq : ((k : ℤ) - s * mδ).toNat = q' := by
          dsimp only [mδ]; rcases hs_pm with rfl | rfl <;> omega
        rw [hq_eq, hpi_cast]; field_simp [hpi]
      · intro n _ hnm
        rw [intervalIntegral.integral_const_mul, integral_exp_int_twoPi (n - mδ)]
        simp [sub_ne_zero.mpr hnm]
      · intro h; exact absurd hmδ_mem h
    -- Combine by taking fourierCoeff2Pi · mδ of the a.e.-equal δ-functions!
    have hfc_eq : fourierCoeff2Pi (fun δ =>
        ((recoilMoment U k B0₁ + recoilMoment U k (fun E => Ba₁ E α) +
          recoilMoment U k (fun E => Bs₁ E δ) + recoilMoment U k (fun E => Bm₁ E (δ - M α)) +
          ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ₁ : ℝ) : ℂ)) mδ =
        fourierCoeff2Pi (fun δ =>
        ((recoilMoment U k B0₂ + recoilMoment U k (fun E => Ba₂ E α) +
          recoilMoment U k (fun E => Bs₂ E δ) + recoilMoment U k (fun E => Bm₂ E (δ - M α)) +
          ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ₂ : ℝ) : ℂ)) mδ := by
      unfold fourierCoeff2Pi
      congr 1
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
      refine integral_congr_ae ?_
      have hIoc := ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hδ_ae
      filter_upwards [hIoc] with δ hδ
      rw [hδ]
    have hfc_expand : ∀ (B0 : ℝ → ℝ) (Ba Bs Bm : ℝ → ℝ → ℝ) (ρ : Measure (ℝ × Vec3)),
        IsCompactJointMeasure lamMin lamMax V ρ →
        (∀ E φ, Bm E (φ + 2 * Real.pi) = Bm E φ) →
        IntegrableOn (fun δ => recoilMoment U k (fun E => Bs E δ)) (Set.Icc 0 (2 * Real.pi)) volume →
        IntegrableOn (fun δ => recoilMoment U k (fun E => Bm E (δ - M α))) (Set.Icc 0 (2 * Real.pi)) volume →
        fourierCoeff2Pi (fun δ =>
          ((recoilMoment U k B0 + recoilMoment U k (fun E => Ba E α) +
            recoilMoment U k (fun E => Bs E δ) + recoilMoment U k (fun E => Bm E (δ - M α)) +
            ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ)) mδ =
        fourierCoeff2Pi (fun δ => ((recoilMoment U k (fun E => Bs E δ) : ℝ) : ℂ)) mδ +
        fourierCoeff2Pi (fun φ => ((recoilMoment U k (fun E => Bm E φ) : ℝ) : ℂ)) mδ *
          Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ)) +
        ∑ m ∈ Finset.Icc (-(k : ℤ)) k,
          (∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg s k x.2 ((k - m).toNat, q') ∂ρ) *
            Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) := by
      intro B0 Ba Bs Bm ρ hρ hBmp hBsi hBmi
      have hsig_cont : Continuous (fun δ : ℝ =>
          ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ)) := by
        have hfn : (fun δ : ℝ => ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ)) =
            fun (δ : ℝ) => ∑ mn ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k,
              (∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg s k x.2 ((k - mn.1).toNat, (k - s * mn.2).toNat) ∂ρ) *
                Complex.exp (Complex.I * ((mn.1 : ℂ) * (α : ℂ) + (mn.2 : ℂ) * (δ : ℂ))) :=
          funext (moment_trig_expand cfg s hs_pm ρ hρ k α)
        rw [hfn]
        exact continuous_finsetSum _ fun mn _ => continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))))
      have hsig_int : IntervalIntegrable (fun δ : ℝ =>
          ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) volume 0 (2 * Real.pi) :=
        (hsig_cont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      have hc_int : IntervalIntegrable (fun δ : ℝ =>
          (((recoilMoment U k B0 + recoilMoment U k (fun E => Ba E α) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      have hfn : (fun δ : ℝ =>
          ((recoilMoment U k B0 + recoilMoment U k (fun E => Ba E α) +
            recoilMoment U k (fun E => Bs E δ) + recoilMoment U k (fun E => Bm E (δ - M α)) +
            ∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) =
          fun (δ : ℝ) =>
            ((((recoilMoment U k B0 + recoilMoment U k (fun E => Ba E α) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) +
              ((recoilMoment U k (fun E => Bs E δ) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) +
              ((recoilMoment U k (fun E => Bm E (δ - M α)) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ))) +
              ((∫ x, (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) := by
        funext δ; push_cast; ring
      have h1 := hint_mod _ hBsi
      have h2 := hint_mod _ hBmi
      unfold fourierCoeff2Pi
      rw [hfn, intervalIntegral.integral_add ((hc_int.add h1).add h2) hsig_int,
        intervalIntegral.integral_add (hc_int.add h1) h2, intervalIntegral.integral_add hc_int h1,
        mul_add, mul_add, mul_add]
      have hc0 : (2 * Real.pi : ℂ)⁻¹ * ∫ δ in (0 : ℝ)..(2 * Real.pi),
          ((recoilMoment U k B0 + recoilMoment U k (fun E => Ba E α) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (mδ : ℂ) * (δ : ℂ)) = 0 := by
        have h := fourierCoeff2Pi_const ((recoilMoment U k B0 + recoilMoment U k (fun E => Ba E α) : ℝ) : ℂ) mδ
        unfold fourierCoeff2Pi at h; rw [h]; simp [hmδ_ne]
      rw [hc0, zero_add]
      have hbm := hBm_shift Bm hBmp
      have hsg := hsig_fc ρ hρ
      unfold fourierCoeff2Pi at hbm hsg
      rw [hbm, hsg]
    rw [hfc_expand B0₁ Ba₁ Bs₁ Bm₁ ρ₁ hρ₁ hBm₁p hBs₁s.2 hBm₁α.2,
      hfc_expand B0₂ Ba₂ Bs₂ Bm₂ ρ₂ hρ₂ hBm₂p hBs₂s.2 hBm₂α.2] at hfc_eq
    dsimp only [Pdiff, pCoeffDiff, cBs, dBm]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    linear_combination hfc_eq
  -- By continuity in α, Pdiff α + cBs + dBm * exp(-i mδ M α) = 0 for ALL α ∈ [0, 2π]!
  have hcont_tot : Continuous (fun α => Pdiff α + cBs + dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))) :=
    ((continuous_finsetSum _ fun m _ => continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).add continuous_const).add
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hM.smooth.continuous))))
  have hall_α : ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Pdiff α + cBs + dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ)) = 0 :=
    continuous_eq_zero_of_ae_Icc hcont_tot hα_ae
  -- Extract mode l = k - p > 0 (0 < l ≤ k)!
  set l : ℤ := (k : ℤ) - (p : ℤ)
  have hl_pos : 0 < l := by omega
  have hl_ne : l ≠ 0 := ne_of_gt hl_pos
  have hl_le : |l| ≤ k := by rw [abs_of_pos hl_pos]; omega
  have hpdiff_eq : pCoeffDiff l = 0 := by
    by_cases hnonaff : ∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂
    · rcases hs_pm with rfl | rfl
      · -- s = -1, non-affine M: take complex conjugate so exp(+i κ M α) becomes exp(-i κ M α) = clockHarmonic M κ α!
        have hconj_zero : ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            (∑ m ∈ Finset.Icc (-(k : ℤ)) k,
              starRingEnd ℂ (pCoeffDiff (-m)) * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
            starRingEnd ℂ cBs + starRingEnd ℂ dBm * clockHarmonic M κ α = 0 := by
          intro α hα
          have h0 := congr_arg (starRingEnd ℂ) (hall_α α hα)
          rw [map_zero, map_add, map_add, map_mul] at h0
          have he : starRingEnd ℂ (Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))) = clockHarmonic M κ α := by
            unfold clockHarmonic; rw [← Complex.exp_conj]; congr 1
            dsimp only [mδ]; simp [mul_assoc]
          have hPconj : starRingEnd ℂ (Pdiff α) =
              ∑ m ∈ Finset.Icc (-(k : ℤ)) k,
                starRingEnd ℂ (pCoeffDiff (-m)) * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) := by
            dsimp only [Pdiff]; rw [map_sum]
            refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
            · intro m1 _ m2 _ h; omega
            · intro m hm; refine ⟨-m, ?_, neg_neg m⟩; rw [Finset.mem_Icc] at hm ⊢; omega
            · intro m _; rw [map_mul, neg_neg, ← Complex.exp_conj]
              congr 2; simp [mul_assoc]
          rw [hPconj, he] at h0
          exact h0
        have hrec := keplerProj_exact_recovery hM hnonaff k κ hκ_pos (l := -l)
          (neg_ne_zero.mpr hl_ne) (by rw [abs_neg]; exact hl_le)
          (fun m => starRingEnd ℂ (pCoeffDiff (-m))) (starRingEnd ℂ cBs) (starRingEnd ℂ dBm)
        have hproj0 : keplerProj M k κ (-l) (fun α =>
            (∑ m ∈ Finset.Icc (-(k : ℤ)) k,
              starRingEnd ℂ (pCoeffDiff (-m)) * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
            starRingEnd ℂ cBs + starRingEnd ℂ dBm * clockHarmonic M κ α) = 0 := by
          unfold keplerProj fourierCoeff2Pi l2Inner2Pi
          have h1 : ∫ α in (0 : ℝ)..(2 * Real.pi),
              ((∑ m ∈ Finset.Icc (-(k : ℤ)) k,
                starRingEnd ℂ (pCoeffDiff (-m)) * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
              starRingEnd ℂ cBs + starRingEnd ℂ dBm * clockHarmonic M κ α) *
              Complex.exp (-Complex.I * ((-l : ℤ) : ℂ) * (α : ℂ)) = 0 := by
            trans ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ)
            · refine intervalIntegral.integral_congr fun α hα => ?_
              rw [Set.uIcc_of_le (by positivity)] at hα
              rw [hconj_zero α hα, zero_mul]
            · simp
          have h2 : ∫ α in (0 : ℝ)..(2 * Real.pi),
              starRingEnd ℂ (clockResidual M k κ α) *
              ((∑ m ∈ Finset.Icc (-(k : ℤ)) k,
                starRingEnd ℂ (pCoeffDiff (-m)) * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) +
              starRingEnd ℂ cBs + starRingEnd ℂ dBm * clockHarmonic M κ α) = 0 := by
            trans ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ)
            · refine intervalIntegral.integral_congr fun α hα => ?_
              rw [Set.uIcc_of_le (by positivity)] at hα
              rw [hconj_zero α hα, mul_zero]
            · simp
          rw [h1, h2]; simp
        dsimp only at hrec
        rw [hproj0, neg_neg] at hrec
        exact (map_eq_zero (starRingEnd ℂ)).mp hrec.symm
      · -- s = 1, non-affine M: apply keplerProj M k κ l directly!
        have hrec := keplerProj_exact_recovery hM hnonaff k κ hκ_pos hl_ne hl_le pCoeffDiff cBs dBm
        have hproj0 : keplerProj M k κ l (fun α => Pdiff α + cBs + dBm * clockHarmonic M κ α) = 0 := by
          unfold keplerProj fourierCoeff2Pi l2Inner2Pi
          have hcl : ∀ α, clockHarmonic M κ α = Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ)) := by
            intro α; unfold clockHarmonic; dsimp only [mδ]; simp
          have h1 : ∫ α in (0 : ℝ)..(2 * Real.pi),
              (Pdiff α + cBs + dBm * clockHarmonic M κ α) *
              Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = 0 := by
            trans ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ)
            · refine intervalIntegral.integral_congr fun α hα => ?_
              rw [Set.uIcc_of_le (by positivity)] at hα
              rw [hcl α, hall_α α hα, zero_mul]
            · simp
          have h2 : ∫ α in (0 : ℝ)..(2 * Real.pi),
              starRingEnd ℂ (clockResidual M k κ α) *
              (Pdiff α + cBs + dBm * clockHarmonic M κ α) = 0 := by
            trans ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ)
            · refine intervalIntegral.integral_congr fun α hα => ?_
              rw [Set.uIcc_of_le (by positivity)] at hα
              rw [hcl α, hall_α α hα, mul_zero]
            · simp
          rw [h1, h2]; simp
        dsimp only at hrec
        rw [hproj0] at hrec
        exact hrec.symm
    · -- Affine M: s must be 1 (anti-solar sum channel!), and M(α) = α + M(0)!
      have hs1 : s = 1 := by
        rcases hs with rfl | ⟨_, hna⟩
        · rfl
        · exact absurd hna hnonaff
      subst hs1
      push Not at hnonaff
      have hderiv1 : ∀ α, deriv M α = 1 := by
        have hconst : ∀ α, deriv M α = deriv M 0 := fun α => hnonaff α 0
        have havg := smoothDegreeOneLift_avg_deriv hM
        simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at havg
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have h0 : deriv M 0 = 1 := by
          have := havg
          field_simp [hpi] at this
          linarith
        intro α; rw [hconst α, h0]
      have hM_aff : ∀ α, M α = α + M 0 := by
        intro α
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := 0) (b := α)
          (fun x _ => (hM.smooth.differentiable (by simp) x).hasDerivAt)
          ((hM.smooth.continuous_deriv (by simp)).intervalIntegrable 0 α)
        simp_rw [hderiv1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hftc
        linarith
      -- Take fourierCoeff2Pi · l of the zero function Pdiff α + cBs + dBm * exp(-i κ (α + M 0))
      have hfc0 : fourierCoeff2Pi (fun α => Pdiff α + cBs + dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))) l = 0 := by
        unfold fourierCoeff2Pi
        have h1 : ∫ α in (0 : ℝ)..(2 * Real.pi),
            (Pdiff α + cBs + dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))) *
            Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = 0 := by
          trans ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ)
          · refine intervalIntegral.integral_congr fun α hα => ?_
            rw [Set.uIcc_of_le (by positivity)] at hα
            rw [hall_α α hα, zero_mul]
          · simp
        rw [h1, mul_zero]
      have hfc_val : fourierCoeff2Pi (fun α => Pdiff α + cBs + dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))) l =
          pCoeffDiff l := by
        unfold fourierCoeff2Pi
        have hP_cont : Continuous Pdiff :=
          continuous_finsetSum _ fun m _ => continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        have hg_cont : Continuous (fun α => dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))) :=
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp hM.smooth.continuous)))
        have h1 : IntervalIntegrable (fun α => Pdiff α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)))
            volume 0 (2 * Real.pi) :=
          (hP_cont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun α => cBs * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)))
            volume 0 (2 * Real.pi) :=
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
        have h3 : IntervalIntegrable (fun α => (dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))) *
            Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) volume 0 (2 * Real.pi) :=
          (hg_cont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
        have hfn : (fun α => (Pdiff α + cBs + dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))) *
            Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) =
            fun α => (Pdiff α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) +
              cBs * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) +
              (dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))) *
                Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) := by funext α; ring
        rw [hfn, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
          mul_add, mul_add]
        have hPc : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
            Pdiff α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = pCoeffDiff l := by
          dsimp only [Pdiff]
          have hP_exp : ∀ α : ℝ,
              (∑ m ∈ Finset.Icc (-(k : ℤ)) k, pCoeffDiff m * Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) *
                Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
              ∑ m ∈ Finset.Icc (-(k : ℤ)) k,
                pCoeffDiff m * (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
                  Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))) := by
            intro α; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
          simp_rw [hP_exp]
          have hPm : ∀ m ∈ Finset.Icc (-(k : ℤ)) k, IntervalIntegrable (fun α : ℝ =>
              pCoeffDiff m * (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
                Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)))) volume 0 (2 * Real.pi) :=
            fun m _ => (continuous_const.mul ((Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal)).mul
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
        have hc0 : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
            cBs * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = 0 := by
          have h := fourierCoeff2Pi_const cBs l; unfold fourierCoeff2Pi at h; rw [h]; simp [hl_ne]
        have hd0 : (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
            (dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))) *
            Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) = 0 := by
          have hrew : ∀ α : ℝ,
              (dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M α : ℂ))) *
              Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
              (dBm * Complex.exp (-Complex.I * (mδ : ℂ) * (M 0 : ℂ))) *
                Complex.exp (Complex.I * ((-mδ - l : ℤ) : ℂ) * (α : ℂ)) := by
            intro α; rw [hM_aff α]
            have hexp : Complex.exp (-Complex.I * (mδ : ℂ) * ((α + M 0 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ)) =
                Complex.exp (-Complex.I * (mδ : ℂ) * (M 0 : ℂ)) *
                  Complex.exp (Complex.I * ((-mδ - l : ℤ) : ℂ) * (α : ℂ)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
            rw [mul_assoc, hexp, ← mul_assoc]
          simp_rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_twoPi (-mδ - l)]
          have hne : -mδ - l ≠ 0 := by dsimp only [mδ]; omega
          simp [hne]
        rw [hPc, hc0, hd0, add_zero, add_zero]
      rw [← hfc_val, hfc0]
  have hto : ((k : ℤ) - l).toNat = p := by omega
  dsimp only [pCoeffDiff] at hpdiff_eq
  rw [hto] at hpdiff_eq
  exact sub_eq_zero.mp hpdiff_eq

/-- Theorem 2(1): Mass-marginal recovery under arbitrary additive periodic backgrounds. -/
lemma thm2_part1 (cfg : TwoCycleConfig) (M : ℝ → ℝ) (lamMin lamMax V U : ℝ)
    (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hM : SmoothDegreeOneLift M)
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hB₁ : AdditivePeriodicBg M 0 U B₁)
    (hB₂ : AdditivePeriodicBg M 0 U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure 0 U),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) :
    ρ₁.map Prod.fst = ρ₂.map Prod.fst := by
  have : IsFiniteMeasure ρ₁ := hρ₁.isFinite
  have : IsFiniteMeasure ρ₂ := hρ₂.isFinite
  have hm1_supp : (ρ₁.map Prod.fst) (Set.Icc lamMin lamMax)ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst measurableSet_Icc.compl]
    exact measure_mono_null (fun p hp => by
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or]; exact Or.inl hp) hρ₁.support_subset
  have hm2_supp : (ρ₂.map Prod.fst) (Set.Icc lamMin lamMax)ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst measurableSet_Icc.compl]
    exact measure_mono_null (fun p hp => by
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or]; exact Or.inl hp) hρ₂.support_subset
  refine measure_eq_of_moments_eq_Icc hlamMin hlam hm1_supp hm2_supp fun k hk => ?_
  have hmode := periodic_bg_mode_eq hlamMin hlam hV hU hM hρ₁ hρ₂ hB₁ hB₂ hspec 1 (Or.inl rfl) k 0 0
    (by omega) (by omega)
  simp only [powDeficitCoeff_zero_zero] at hmode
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

/-- Theorem 2(2): Finite-mixture full identification and total-background recovery under
arbitrary additive periodic backgrounds. -/
lemma thm2_part2 (cfg : TwoCycleConfig) (M : ℝ → ℝ) (lamMin lamMax V U : ℝ)
    (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
    (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3)
    (B₁ B₂ : ℝ → ℝ → ℝ → ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hM : SmoothDegreeOneLift M)
    (h1 : IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁)
    (h2 : IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂)
    (hB₁ : AdditivePeriodicBg M 0 U B₁)
    (hB₂ : AdditivePeriodicBg M 0 U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure 0 U),
      recoilSpectrumPhase B₁ (finiteMixture lam₁ vel₁) (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ (finiteMixture lam₂ vel₂) (twoCycleVel cfg) p.1 p.2.1 p.2.2) :
    finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂ ∧
    (∀ᵐ p ∂(baseObsMeasure 0 U), B₁ p.1 p.2.1 p.2.2 = B₂ p.1 p.2.1 p.2.2) := by
  have hρ₁ := finiteMixture_isCompactJoint h1
  have hρ₂ := finiteMixture_isCompactJoint h2
  have hmarg := thm2_part1 cfg M lamMin lamMax V U _ _ B₁ B₂ hlamMin hlam hV hU hM hρ₁ hρ₂ hB₁ hB₂ hspec
  -- Extract K₁ = K₂ and lam₁ = lam₂ from equal mass marginals (same atomic argument as Theorem 1)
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
  -- Fixed-deficit peeling on channel s = 1 (works for BOTH affine and non-affine M!)
  have hvel_eq : ∀ j : Fin K₁, vel₁ j = vel₂ j := by
    have hdef_eq : ∀ (p q' : ℕ) (j : Fin K₁) (k : ℕ),
        ∫ v, powDeficitCoeff cfg 1 k v (p, q') ∂(vel₁ j) =
        ∫ v, powDeficitCoeff cfg 1 k v (p, q') ∂(vel₂ j) := by
      intro p q'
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
        have hint : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
            m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 → ∀ ℓ,
            Integrable (fun v => v0PowCoeff cfg 1 v ℓ (p, q')) m := by
          intro m _ hm ℓ
          obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn
            (v0PowCoeff_continuous cfg 1 ℓ (p, q')).continuousOn
          refine Integrable.mono' (integrable_const M)
            (v0PowCoeff_continuous cfg 1 ℓ (p, q')).aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hm] with v hv; exact hM v hv
        have hexp : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
            m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
            ∫ v, powDeficitCoeff cfg 1 k v (p, q') ∂m =
            (channelCoeff cfg 1 : ℂ) ^ k *
              ∑ ℓ ∈ Finset.range (p + q' + 1),
                ((Nat.choose k ℓ : ℕ) : ℂ) * ∫ v, v0PowCoeff cfg 1 v ℓ (p, q') ∂m := by
          intro m _ hm
          unfold powDeficitCoeff
          rw [integral_const_mul, integral_finsetSum _ fun ℓ _ => (hint m hm ℓ).const_mul _]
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
        have hCne : (channelCoeff cfg 1 : ℂ) ^ k ≠ 0 :=
          pow_ne_zero k (Complex.ofReal_ne_zero.mpr (ne_of_gt (channelCoeff_pos cfg 1)))
        have hmode := periodic_bg_mode_eq hlamMin hlam hV hU hM hρ₁ hρ₂ hB₁ hB₂ hspec 1 (Or.inl rfl)
          k p q' (by omega) (by omega)
        have hmix_int : ∀ (lam : Fin K₁ → ℝ) (vel : Fin K₁ → Measure Vec3),
            IsFiniteMixtureSpec lamMin lamMax V lam vel →
            ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 (p, q') ∂(finiteMixture lam vel) =
            ∑ j : Fin K₁, (lam j : ℂ) ^ k * ∫ v, powDeficitCoeff cfg 1 k v (p, q') ∂(vel j) := by
          intro lam vel hspec'
          unfold finiteMixture
          have hint_j : ∀ j : Fin K₁, Integrable (fun x : ℝ × Vec3 =>
              (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 (p, q'))
              ((Measure.dirac (lam j)).prod (vel j)) := by
            intro j
            have : IsFiniteMeasure (vel j) := hspec'.isFinite j
            have hcont : Continuous (fun v : Vec3 => (lam j : ℂ) ^ k * powDeficitCoeff cfg 1 k v (p, q')) :=
              continuous_const.mul (powDeficitCoeff_continuous cfg 1 k (p, q'))
            obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn hcont.continuousOn
            refine Integrable.mono' (integrable_const M)
              (((Complex.continuous_ofReal.comp continuous_fst).pow k).mul
                ((powDeficitCoeff_continuous cfg 1 k (p, q')).comp continuous_snd)).aestronglyMeasurable ?_
            have hae1 : ∀ᵐ x ∂((Measure.dirac (lam j)).prod (vel j)), x.1 = lam j := by
              have hdir : ∀ᵐ a ∂(Measure.dirac (lam j)), a = lam j :=
                (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl
              exact Measure.quasiMeasurePreserving_fst.ae hdir
            have hae2 : ∀ᵐ x ∂((Measure.dirac (lam j)).prod (vel j)), x.2 ∈ Metric.closedBall (0 : Vec3) V :=
              Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (hspec'.support_vel j))
            filter_upwards [hae1, hae2] with x hx1 hx2; rw [hx1]; exact hM x.2 hx2
          rw [integral_finsetSum_measure (fun j _ => hint_j j)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have : IsFiniteMeasure (vel j) := hspec'.isFinite j
          rw [integral_prod _ (hint_j j), integral_dirac]; dsimp only
          exact integral_const_mul _ _
        have hsub0 : ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 (p, q') ∂(finiteMixture lam₁ vel₁) -
            ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 (p, q') ∂(finiteMixture lam₂ vel₂) = 0 :=
          sub_eq_zero.mpr hmode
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
    intro j
    have : IsFiniteMeasure (vel₁ j) := h1.isFinite j
    have : IsFiniteMeasure (vel₂ j) := h2.isFinite j
    refine harmonic_boundary_inversion cfg (h1.support_vel j) (h2.support_vel j) fun k α δ => ?_
    have hint_pq : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
        m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 → ∀ pq : ℕ × ℕ,
        Integrable (fun v => powDeficitCoeff cfg 1 k v pq) m := by
      intro m _ hm pq
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn
        (powDeficitCoeff_continuous cfg 1 k pq).continuousOn
      refine Integrable.mono' (integrable_const M)
        (powDeficitCoeff_continuous cfg 1 k pq).aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hm] with v hv; exact hM v hv
    apply Complex.ofReal_injective
    rw [ofReal_integral, ofReal_integral]
    have hexp_m : ∀ (m : Measure Vec3) [IsFiniteMeasure m],
        m (Metric.closedBall (0 : Vec3) V)ᶜ = 0 →
        ∫ v, ((‖v - twoCycleVel cfg α δ‖ ^ (2 * k) : ℝ) : ℂ) ∂m =
        ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
          (∫ v, powDeficitCoeff cfg 1 k v pq ∂m) *
          Complex.exp (Complex.I * (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) +
            ((k : ℂ) - (pq.2 : ℂ)) * (1 : ℂ) * (δ : ℂ))) := by
      intro m _ hm
      have hpt : ∀ v : Vec3, ((‖v - twoCycleVel cfg α δ‖ ^ (2 * k) : ℝ) : ℂ) =
          ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
            powDeficitCoeff cfg 1 k v pq *
            Complex.exp (Complex.I * (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) +
              ((k : ℂ) - (pq.2 : ℂ)) * (1 : ℂ) * (δ : ℂ))) := by
        intro v; rw [pow_mul]
        simpa using norm_sub_twoCycleVel_pow_expand cfg 1 (Or.inr rfl) k v α δ
      simp_rw [hpt]
      rw [integral_finsetSum _ fun pq _ => (hint_pq m hm pq).mul_const _]
      refine Finset.sum_congr rfl fun pq _ => integral_mul_const _ _
    rw [hexp_m (vel₁ j) (h1.support_vel j), hexp_m (vel₂ j) (h2.support_vel j)]
    refine Finset.sum_congr rfl fun pq _ => by rw [hdef_eq pq.1 pq.2 j k]
  have hmix_eq : finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂ := by
    unfold finiteMixture
    refine Finset.sum_congr rfl fun j _ => by rw [congr_fun hlam_eq j, hvel_eq j]
  refine ⟨hmix_eq, ?_⟩
  filter_upwards [hspec] with x hx
  unfold recoilSpectrumPhase at hx
  rw [hmix_eq] at hx
  exact add_right_cancel hx

/-- Theorem 2 main declaration (`thm2_kepler_periodic_identifiability`). -/
theorem thm2_kepler_periodic_identifiability :
    (∀ (cfg : TwoCycleConfig) (M : ℝ → ℝ) (lamMin lamMax V U : ℝ)
        (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V →
      lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift M →
      IsCompactJointMeasure lamMin lamMax V ρ₁ →
      IsCompactJointMeasure lamMin lamMax V ρ₂ →
      AdditivePeriodicBg M 0 U B₁ →
      AdditivePeriodicBg M 0 U B₂ →
      (∀ᵐ p ∂(baseObsMeasure 0 U),
        recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      ρ₁.map Prod.fst = ρ₂.map Prod.fst) ∧
    (∀ (cfg : TwoCycleConfig) (M : ℝ → ℝ) (lamMin lamMax V U : ℝ)
        (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
        (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3)
        (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V →
      lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift M →
      IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁ →
      IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂ →
      AdditivePeriodicBg M 0 U B₁ →
      AdditivePeriodicBg M 0 U B₂ →
      (∀ᵐ p ∂(baseObsMeasure 0 U),
        recoilSpectrumPhase B₁ (finiteMixture lam₁ vel₁) (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ (finiteMixture lam₂ vel₂) (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂ ∧
      (∀ᵐ p ∂(baseObsMeasure 0 U), B₁ p.1 p.2.1 p.2.2 = B₂ p.1 p.2.1 p.2.2)) ∧
    (∀ (M : ℝ → ℝ), SmoothDegreeOneLift M → (∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂) →
      1 < clockA M ∧ 0 < clockDM M ∧
      (∀ k κ : ℕ, 1 ≤ k → 1 ≤ κ →
        0 < l2NormSq2Pi (clockResidual M k κ) ∧
        max 0 (clockA M - ((k : ℝ) / (κ : ℝ)) ^ 2) / Real.sqrt (clockDM M) ≤
          Real.sqrt (l2NormSq2Pi (clockResidual M k κ)) ∧
        (∀ (l : ℤ), l ≠ 0 → |l| ≤ k →
          ∀ (pCoeff : ℤ → ℂ) (c d : ℂ),
            let P : ℝ → ℂ := fun α =>
              ∑ j ∈ Finset.Icc (-(k : ℤ)) k, pCoeff j * Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))
            keplerProj M k κ l (fun α => P α + c + d * clockHarmonic M κ α) = pCoeff l)) ∧
      (∃ C_M : ℝ, 0 < C_M ∧ ∀ q' : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → q' < k →
        ∀ l : ℤ, l ≠ 0 → |l| ≤ k →
          ∀ Y : ℝ → ℂ, Continuous Y → (∀ α, Y (α + 2 * Real.pi) = Y α) →
            ‖keplerProj M k (k - q') l Y‖ ≤ C_M * Real.sqrt (l2NormSq2Pi Y))) := by
  refine ⟨thm2_part1, thm2_part2, fun M hM hnonaff => ?_⟩
  exact ⟨clockA_gt_one hM hnonaff, clockDM_pos hM,
    fun k κ _ hκ => ⟨l2NormSq2Pi_clockResidual_pos hM hnonaff k κ hκ,
      clockResidual_parseval_lower_bound hM k κ hκ,
      fun l hl0 hlk pCoeff c d => keplerProj_exact_recovery hM hnonaff k κ hκ hl0 hlk pCoeff c d⟩,
    keplerProj_uniform_bound hM hnonaff⟩

end DarkMatterRotation
