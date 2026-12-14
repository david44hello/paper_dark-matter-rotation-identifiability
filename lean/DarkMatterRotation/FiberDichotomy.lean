/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DarkMatterRotation.Core
public import DarkMatterRotation.ModelAndMoments
public import DarkMatterRotation.TwoCycleIdentifiability
public import DarkMatterRotation.KeplerProjection
public import DarkMatterRotation.AlgebraicSurface

/-!
# Proposition 1: Fixed-Marginal Fiber Dichotomy and Universal Background Recovery

Proves `prop1_fixed_marginal_fiber_dichotomy` (Proposition 1, Eqs. (7)--(9) of `v1.12`):
- Part (1): For every compact joint measure `ρ` on `[λ_-, λ_+] × {‖v‖ ≤ V}` under the full-energy
  (`T = 0`) two-cycle model and additive periodic backgrounds, the data uniquely determine both the
  mass marginal `M = ρ.map Prod.fst` and the total background `B` a.e. on `baseObsMeasure 0 U`.
- Part (2): For any fixed finite positive Borel measure `M` on `[λ_-, λ_+]`, the forward map is
  injective on the fiber `{ρ | ρ.map Prod.fst = M}` iff there is no nonempty open subinterval
  `(u, v) ⊆ (λ_-, λ_+)` and `ε > 0` such that `ε · volume.restrict (Ioo u v) ≤ M`.
-/

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators
open MeasureTheory

/-! ## 1. Polynomial Antiderivatives and `C^s([λ_-, λ_+])` Density of `λ^{k₀} ℝ[λ]` -/

/-- Formal polynomial antiderivative `∫ P` with zero constant term: `(polyAnti P).derivative = P`. -/
noncomputable def polyAnti (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff i / ((i + 1 : ℕ) : ℝ)) * Polynomial.X ^ (i + 1)

lemma polyAnti_derivative (P : Polynomial ℝ) : (polyAnti P).derivative = P := by
  unfold polyAnti
  rw [map_sum]
  conv_rhs => rw [P.as_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  have hne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  rw [Nat.add_sub_cancel, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hne,
    Polynomial.C_mul_X_pow_eq_monomial]

lemma hasDerivAt_poly_eval (P : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => P.eval y) (P.derivative.eval t) t := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.derivative_add, Polynomial.eval_add]
    exact (hp.add hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp)
  | monomial n a =>
    have h1 : HasDerivAt (fun y : ℝ => a * y ^ n) (a * ((n : ℝ) * t ^ (n - 1))) t :=
      ((hasDerivAt_pow n t).const_mul a)
    have heq : (fun y : ℝ => (Polynomial.monomial n a).eval y) = fun y => a * y ^ n := by
      funext y; simp [Polynomial.eval_monomial]
    rw [heq]
    convert h1 using 1
    simp [Polynomial.derivative_monomial]
    ring

lemma contDiff_poly_eval (P : Polynomial ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => P.eval y) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun y : ℝ => (p + q).eval y) = fun y => p.eval y + q.eval y := by
      funext y; simp
    rw [heq]; exact hp.add hq
  | monomial n a =>
    have heq : (fun y : ℝ => (Polynomial.monomial n a).eval y) = fun y => a * y ^ n := by
      funext y; simp [Polynomial.eval_monomial]
    rw [heq]; exact contDiff_const.mul (contDiff_id.pow n)

lemma deriv_poly_eval (P : Polynomial ℝ) :
    deriv (fun t : ℝ => P.eval t) = fun t => P.derivative.eval t := by
  funext t
  exact (hasDerivAt_poly_eval P t).deriv

lemma iteratedDeriv_poly_eval (P : Polynomial ℝ) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ => P.eval t) = fun t => (Polynomial.derivative^[m] P).eval t := by
  induction m generalizing P with
  | zero => funext t; simp
  | succ m ih =>
    funext t
    rw [iteratedDeriv_succ, ih P, deriv_poly_eval, Function.iterate_succ_apply']

/-- Uniform `C^s([a, b])` approximation of any function smooth on `(0, ∞)` by real polynomials. -/
lemma exists_poly_approx_Cs {a b : ℝ} (ha : 0 < a) (hab : a < b) (s : ℕ)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Set.Ioi 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Polynomial ℝ, ∀ ℓ ≤ s, ∀ t ∈ Set.Icc a b,
      |iteratedDeriv ℓ u t - iteratedDeriv ℓ (fun y => Q.eval y) t| ≤
        (b - a) ^ (s - ℓ) * δ := by
  -- Smoothness of `iteratedDeriv m u` on `(0, ∞)` for every `m`
  have hu_deriv : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv m u) (Set.Ioi 0) := by
    intro m
    induction m with
    | zero => simpa using hu
    | succ m ih =>
      have hsub : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (iteratedDeriv m u)) (Set.Ioi 0) := by
        have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => fderivWithin ℝ (iteratedDeriv m u) (Set.Ioi 0) t 1)
            (Set.Ioi 0) :=
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
            (ih.fderivWithin isOpen_Ioi.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)))
        refine hfd.congr fun t ht => ?_
        rw [fderivWithin_of_isOpen isOpen_Ioi ht]
        exact ((ih.differentiableOn (by decide) t ht).differentiableAt
          (isOpen_Ioi.mem_nhds ht)).hasFDerivAt.hasDerivAt.deriv
      simpa [iteratedDeriv_succ] using hsub
  -- Approximate `iteratedDeriv s u` uniformly within `δ` on `[a, b]` by a polynomial `Q₀`
  let K : Set ℝ := Set.Icc a b
  have hK : IsCompact K := isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont_s : Continuous (fun x : K => iteratedDeriv s u x.1) :=
    ((hu_deriv s).continuousOn.mono fun x hx => lt_of_lt_of_le ha hx.1).comp_continuous
      continuous_subtype_val fun x => x.2
  let fK : C(Set.Icc a b, ℝ) := ⟨fun x => iteratedDeriv s u x.1, hcont_s⟩
  obtain ⟨Q₀, hQ₀⟩ := exists_polynomial_near_continuousMap a b fK δ hδ
  have hQ₀_bound : ∀ t ∈ Set.Icc a b, |iteratedDeriv s u t - Q₀.eval t| ≤ δ := by
    intro t ht
    have h1 := ContinuousMap.norm_coe_le_norm (Q₀.toContinuousMapOn (Set.Icc a b) - fK) ⟨t, ht⟩
    have h2 : |Q₀.eval t - iteratedDeriv s u t| < δ := by
      simpa [Real.norm_eq_abs, fK] using lt_of_le_of_lt h1 hQ₀
    rw [abs_sub_comm]; exact h2.le
  -- Inductively integrate `Q₀` `k` times matching `iteratedDeriv (s - k) u a`!
  have hind : ∀ k : ℕ, k ≤ s → ∃ Q : Polynomial ℝ,
      Polynomial.derivative^[k] Q = Q₀ ∧
      ∀ j ≤ k, ∀ t ∈ Set.Icc a b,
        |iteratedDeriv (s - k + j) u t - (Polynomial.derivative^[j] Q).eval t| ≤
          (b - a) ^ (k - j) * δ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Q₀, rfl, fun j hj t ht => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hQ₀_bound t ht
    | succ k ih =>
      intro hks
      obtain ⟨Q, hQ_der, hQ_bnd⟩ := ih (by omega)
      let c0 : ℝ := iteratedDeriv (s - (k + 1)) u a - (polyAnti Q).eval a
      let Q' : Polynomial ℝ := polyAnti Q + Polynomial.C c0
      have hQ'_der : Q'.derivative = Q := by
        simp [Q', polyAnti_derivative]
      refine ⟨Q', ?_, ?_⟩
      · rw [Function.iterate_succ_apply, hQ'_der, hQ_der]
      · intro j hj t ht
        cases j with
        | zero =>
          simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.sub_zero]
          have hftc_u : iteratedDeriv (s - (k + 1)) u t - iteratedDeriv (s - (k + 1)) u a =
              ∫ x in a..t, iteratedDeriv (s - k) u x := by
            have hder : ∀ x ∈ Set.uIcc a t,
                HasDerivAt (iteratedDeriv (s - (k + 1)) u) (iteratedDeriv (s - k) u x) x := by
              intro x hx
              have hxpos : 0 < x := lt_of_lt_of_le ha (by
                rw [Set.uIcc_of_le ht.1] at hx; exact hx.1)
              have hdiff := ((hu_deriv (s - (k + 1))).differentiableOn (by decide) x hxpos).differentiableAt
                (isOpen_Ioi.mem_nhds hxpos)
              have hsucc : s - (k + 1) + 1 = s - k := by omega
              have hd := hdiff.hasDerivAt
              rwa [← iteratedDeriv_succ, hsucc] at hd
            have hint : IntervalIntegrable (iteratedDeriv (s - k) u) volume a t :=
              ((hu_deriv (s - k)).continuousOn.mono fun x hx => by
                rw [Set.uIcc_of_le ht.1] at hx
                exact lt_of_lt_of_le ha hx.1).intervalIntegrable
            exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint).symm
          have hftc_Q : Q'.eval t - Q'.eval a = ∫ x in a..t, Q.eval x := by
            have hder : ∀ x ∈ Set.uIcc a t, HasDerivAt (fun y => Q'.eval y) (Q.eval x) x := by
              intro x _
              simpa [hQ'_der] using hasDerivAt_poly_eval Q' x
            exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hder
              (Q.continuous.intervalIntegrable a t)).symm
          have hinit : Q'.eval a = iteratedDeriv (s - (k + 1)) u a := by
            simp [Q', c0]
          have hdiff : iteratedDeriv (s - (k + 1)) u t - Q'.eval t =
              ∫ x in a..t, (iteratedDeriv (s - k) u x - Q.eval x) := by
            rw [intervalIntegral.integral_sub
              (((hu_deriv (s - k)).continuousOn.mono fun x hx => by
                rw [Set.uIcc_of_le ht.1] at hx; exact lt_of_lt_of_le ha hx.1).intervalIntegrable)
              (Q.continuous.intervalIntegrable a t), ← hftc_u, ← hftc_Q, hinit]
            ring
          rw [hdiff]
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t)
            (f := fun x => iteratedDeriv (s - k) u x - Q.eval x) (C := (b - a) ^ k * δ)
            (fun x hx => by
              rw [Set.uIoc_of_le ht.1] at hx
              have hxIcc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.trans ht.2⟩
              simpa [Real.norm_eq_abs] using hQ_bnd 0 (Nat.zero_le k) x hxIcc)
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hnorm
          calc |∫ x in a..t, (iteratedDeriv (s - k) u x - Q.eval x)|
              ≤ (b - a) ^ k * δ * (t - a) := hnorm
            _ ≤ (b - a) ^ k * δ * (b - a) := by
                exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
            _ = (b - a) ^ (k + 1) * δ := by rw [pow_succ]; ring
        | succ j =>
          rw [Function.iterate_succ_apply, hQ'_der,
            show s - (k + 1) + (j + 1) = s - k + j by omega,
            show k + 1 - (j + 1) = k - j by omega]
          exact hQ_bnd j (by omega) t ht
  obtain ⟨Q, _, hQbnd⟩ := hind s le_rfl
  refine ⟨Q, fun ℓ hℓ t ht => ?_⟩
  rw [iteratedDeriv_poly_eval]
  simpa [Nat.sub_self, zero_add] using hQbnd ℓ hℓ t ht

/-- Leibniz rule for `iteratedDeriv n (f * g)` of functions smooth on `(0, ∞)`. -/
lemma iteratedDeriv_mul_on_Ioi {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)) (n : ℕ) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      iteratedDeriv n (fun y => f y * g y) t =
        ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℕ) : ℝ) * iteratedDeriv j f t * iteratedDeriv (n - j) g t := by
  have hsmooth : ∀ {h : ℝ → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) h (Set.Ioi 0) →
      ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv m h) (Set.Ioi 0) := by
    intro h hh m
    induction m with
    | zero => simpa using hh
    | succ m ih =>
      have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => fderivWithin ℝ (iteratedDeriv m h) (Set.Ioi 0) t 1)
          (Set.Ioi 0) :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
          (ih.fderivWithin isOpen_Ioi.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)))
      have hder : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (iteratedDeriv m h)) (Set.Ioi 0) :=
        hfd.congr fun t ht => by
          rw [fderivWithin_of_isOpen isOpen_Ioi ht]
          exact ((ih.differentiableOn (by decide) t ht).differentiableAt
            (isOpen_Ioi.mem_nhds ht)).hasFDerivAt.hasDerivAt.deriv
      simpa [iteratedDeriv_succ] using hder
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun y => f y * g y) =ᶠ[nhds t]
        fun y => ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℕ) : ℝ) * iteratedDeriv j f y * iteratedDeriv (n - j) g y := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy
      exact ih y hy
    rw [hev.deriv_eq]
    have hdiff_term : ∀ j ∈ Finset.range (n + 1),
        DifferentiableAt ℝ (fun y => ((n.choose j : ℕ) : ℝ) * iteratedDeriv j f y *
          iteratedDeriv (n - j) g y) t := fun j _ =>
      ((differentiableAt_const _).mul
        (((hsmooth hf j).differentiableOn (by decide) t ht).differentiableAt (isOpen_Ioi.mem_nhds ht))).mul
        (((hsmooth hg (n - j)).differentiableOn (by decide) t ht).differentiableAt (isOpen_Ioi.mem_nhds ht))
    rw [deriv_fun_sum hdiff_term]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        deriv (fun y => ((n.choose j : ℕ) : ℝ) * iteratedDeriv j f y * iteratedDeriv (n - j) g y) t =
        ((n.choose j : ℕ) : ℝ) * iteratedDeriv (j + 1) f t * iteratedDeriv (n - j) g t +
        ((n.choose j : ℕ) : ℝ) * iteratedDeriv j f t * iteratedDeriv (n + 1 - j) g t := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hf_d : DifferentiableAt ℝ (iteratedDeriv j f) t :=
        ((hsmooth hf j).differentiableOn (by decide) t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)
      have hg_d : DifferentiableAt ℝ (iteratedDeriv (n - j) g) t :=
        ((hsmooth hg (n - j)).differentiableOn (by decide) t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)
      have h1 := deriv_fun_mul (hf_d.const_mul ((n.choose j : ℕ) : ℝ)) hg_d
      rw [deriv_const_mul _ hf_d, ← iteratedDeriv_succ, ← iteratedDeriv_succ,
        show n - j + 1 = n + 1 - j by omega] at h1
      rw [h1]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun j => (((n + 1).choose j : ℕ) : ℝ) *
        iteratedDeriv j f t * iteratedDeriv (n + 1 - j) g t) (n + 1)]
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ (fun j => ((n.choose j : ℕ) : ℝ) *
        iteratedDeriv (j + 1) f t * iteratedDeriv (n - j) g t) n]
    conv_lhs =>
      arg 2
      rw [Finset.sum_range_succ' (fun j => ((n.choose j : ℕ) : ℝ) *
        iteratedDeriv j f t * iteratedDeriv (n + 1 - j) g t) n]
    rw [Finset.sum_range_succ (fun j => (((n + 1).choose (j + 1) : ℕ) : ℝ) *
        iteratedDeriv (j + 1) f t * iteratedDeriv (n + 1 - (j + 1)) g t) n]
    have hmid : (∑ j ∈ Finset.range n,
          ((n.choose j : ℕ) : ℝ) * iteratedDeriv (j + 1) f t * iteratedDeriv (n - j) g t) +
        (∑ j ∈ Finset.range n,
          ((n.choose (j + 1) : ℕ) : ℝ) * iteratedDeriv (j + 1) f t * iteratedDeriv (n + 1 - (j + 1)) g t) =
        ∑ j ∈ Finset.range n,
          (((n + 1).choose (j + 1) : ℕ) : ℝ) * iteratedDeriv (j + 1) f t *
            iteratedDeriv (n + 1 - (j + 1)) g t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
      push_cast; ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero, Nat.cast_one,
      one_mul]
    linarith

/-! ## 2. The Deficit Functional `𝒟_{p, q'}` and Universal Background Recovery (Part (1)) -/

/-- The `C^s([λ_-, λ_+])`-continuous deficit functional `𝒟_{p, q'}(f)` for two joint measures
`ρ₁, ρ₂` on channel `s = 1` (`C_-`). -/
noncomputable def deficitFunc (cfg : TwoCycleConfig) (p q' : ℕ)
    (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (f : ℝ → ℝ) : ℂ :=
  ∑ ℓ ∈ Finset.range (p + q' + 1),
    ((ℓ.factorial : ℝ)⁻¹ : ℂ) *
      ((∫ x, ((x.1 ^ ℓ * iteratedDeriv ℓ f x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ₁) -
       (∫ x, ((x.1 ^ ℓ * iteratedDeriv ℓ f x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ₂))

lemma iteratedDeriv_pow_nat (k ℓ : ℕ) (t : ℝ) :
    iteratedDeriv ℓ (fun y : ℝ => y ^ k) t = (k.descFactorial ℓ : ℝ) * t ^ (k - ℓ) := by
  induction ℓ generalizing t with
  | zero => simp
  | succ ℓ ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv ℓ (fun y : ℝ => y ^ k) =
        fun y => (k.descFactorial ℓ : ℝ) * y ^ (k - ℓ) from funext ih, deriv_const_mul_field']
    dsimp only
    rw [deriv_pow_field, show k - ℓ - 1 = k - (ℓ + 1) by omega, Nat.descFactorial_succ]
    push_cast; ring

/-- Exact identity Eq. (7): `𝒟_{p, q'}(λ^k) = C_-^{-k} ∫ λ^k powDeficitCoeff(k; p, q') d(ρ₁ - ρ₂)`
for EVERY `k ≥ 0` (including `k < ℓ`). -/
lemma deficitFunc_pow (cfg : TwoCycleConfig) {lamMin lamMax V : ℝ}
    {ρ₁ ρ₂ : Measure (ℝ × Vec3)}
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (p q' k : ℕ) :
    deficitFunc cfg p q' ρ₁ ρ₂ (fun t : ℝ => t ^ k) =
      ((channelCoeff cfg 1 : ℂ) ^ k)⁻¹ *
        ((∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 (p, q') ∂ρ₁) -
         (∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 (p, q') ∂ρ₂)) := by
  have : IsFiniteMeasure ρ₁ := hρ₁.isFinite
  have : IsFiniteMeasure ρ₂ := hρ₂.isFinite
  have hCne : (channelCoeff cfg 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (channelCoeff_pos cfg 1).ne'
  have hterm_eq : ∀ (ℓ : ℕ) (x : ℝ × Vec3),
      ((ℓ.factorial : ℝ)⁻¹ : ℂ) *
        (((x.1 ^ ℓ * iteratedDeriv ℓ (fun t : ℝ => t ^ k) x.1 : ℝ) : ℂ) *
          v0PowCoeff cfg 1 x.2 ℓ (p, q')) =
      (x.1 : ℂ) ^ k * (((Nat.choose k ℓ : ℕ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) := by
    intro ℓ x
    rw [iteratedDeriv_pow_nat]
    by_cases hle : ℓ ≤ k
    · have hpow : x.1 ^ ℓ * x.1 ^ (k - ℓ) = x.1 ^ k := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      have hch : (k.descFactorial ℓ : ℝ) / (ℓ.factorial : ℝ) = (Nat.choose k ℓ : ℝ) := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        have hdvd : ℓ.factorial ∣ k.descFactorial ℓ := Nat.factorial_dvd_descFactorial k ℓ
        exact (Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ))).symm
      have hreal : (ℓ.factorial : ℝ)⁻¹ * (x.1 ^ ℓ * ((k.descFactorial ℓ : ℝ) * x.1 ^ (k - ℓ))) =
          x.1 ^ k * (Nat.choose k ℓ : ℝ) := by
        calc (ℓ.factorial : ℝ)⁻¹ * (x.1 ^ ℓ * ((k.descFactorial ℓ : ℝ) * x.1 ^ (k - ℓ)))
            = (x.1 ^ ℓ * x.1 ^ (k - ℓ)) * ((k.descFactorial ℓ : ℝ) / (ℓ.factorial : ℝ)) := by ring
          _ = x.1 ^ k * (Nat.choose k ℓ : ℝ) := by rw [hpow, hch]
      calc ((ℓ.factorial : ℝ)⁻¹ : ℂ) *
            (((x.1 ^ ℓ * ((k.descFactorial ℓ : ℝ) * x.1 ^ (k - ℓ)) : ℝ) : ℂ) *
              v0PowCoeff cfg 1 x.2 ℓ (p, q'))
          = ((((ℓ.factorial : ℝ)⁻¹ * (x.1 ^ ℓ * ((k.descFactorial ℓ : ℝ) * x.1 ^ (k - ℓ))) : ℝ) : ℂ)) *
              v0PowCoeff cfg 1 x.2 ℓ (p, q') := by push_cast; ring
        _ = (((x.1 ^ k * (Nat.choose k ℓ : ℝ) : ℝ) : ℂ)) * v0PowCoeff cfg 1 x.2 ℓ (p, q') := by
              rw [hreal]
        _ = (x.1 : ℂ) ^ k * (((Nat.choose k ℓ : ℕ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) := by
              push_cast; ring
    · have hlt : k < ℓ := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.choose_eq_zero_of_lt hlt]
      simp
  have hint_one : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
      ∀ ℓ : ℕ, Integrable (fun x : ℝ × Vec3 =>
        (x.1 : ℂ) ^ k * (((Nat.choose k ℓ : ℕ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q'))) ρ := by
    intro ρ hρ ℓ
    have : IsFiniteMeasure ρ := hρ.isFinite
    have hcont : Continuous (fun x : ℝ × Vec3 =>
        (x.1 : ℂ) ^ k * (((Nat.choose k ℓ : ℕ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q'))) :=
      ((Complex.continuous_ofReal.comp continuous_fst).pow k).mul
        (continuous_const.mul ((v0PowCoeff_continuous cfg 1 ℓ (p, q')).comp continuous_snd))
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
    exact hM x (by simpa using hx)
  unfold deficitFunc
  have hrew : ∀ ℓ ∈ Finset.range (p + q' + 1),
      ((ℓ.factorial : ℝ)⁻¹ : ℂ) *
        ((∫ x, ((x.1 ^ ℓ * iteratedDeriv ℓ (fun t : ℝ => t ^ k) x.1 : ℝ) : ℂ) *
            v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ₁) -
         (∫ x, ((x.1 ^ ℓ * iteratedDeriv ℓ (fun t : ℝ => t ^ k) x.1 : ℝ) : ℂ) *
            v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ₂)) =
      (∫ x, (x.1 : ℂ) ^ k * (((Nat.choose k ℓ : ℕ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) ∂ρ₁) -
      (∫ x, (x.1 : ℂ) ^ k * (((Nat.choose k ℓ : ℕ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) ∂ρ₂) := by
    intro ℓ _
    rw [mul_sub, ← integral_const_mul, ← integral_const_mul]
    congr 1 <;> exact integral_congr_ae (ae_of_all _ fun x => hterm_eq ℓ x)
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib,
    ← integral_finsetSum _ (fun ℓ _ => hint_one ρ₁ hρ₁ ℓ),
    ← integral_finsetSum _ (fun ℓ _ => hint_one ρ₂ hρ₂ ℓ)]
  have hpow_side : ∀ (ρ : Measure (ℝ × Vec3)),
      ((channelCoeff cfg 1 : ℂ) ^ k)⁻¹ *
        ∫ x, (x.1 : ℂ) ^ k * powDeficitCoeff cfg 1 k x.2 (p, q') ∂ρ =
      ∫ x, ∑ ℓ ∈ Finset.range (p + q' + 1),
        (x.1 : ℂ) ^ k * (((Nat.choose k ℓ : ℕ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) ∂ρ := by
    intro ρ
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    unfold powDeficitCoeff
    rw [← Finset.mul_sum]
    have hck : ((channelCoeff cfg 1 : ℂ) ^ k)⁻¹ * ((channelCoeff cfg 1 : ℂ) ^ k) = 1 :=
      inv_mul_cancel₀ (pow_ne_zero k hCne)
    calc ((channelCoeff cfg 1 : ℂ) ^ k)⁻¹ *
          ((x.1 : ℂ) ^ k * ((channelCoeff cfg 1 : ℂ) ^ k *
            ∑ ℓ ∈ Finset.range (p + q' + 1),
              ((Nat.choose k ℓ : ℕ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')))
        = (((channelCoeff cfg 1 : ℂ) ^ k)⁻¹ * (channelCoeff cfg 1 : ℂ) ^ k) *
          ((x.1 : ℂ) ^ k * ∑ ℓ ∈ Finset.range (p + q' + 1),
              ((Nat.choose k ℓ : ℕ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) := by ring
      _ = _ := by rw [hck, one_mul]
  rw [mul_sub, hpow_side ρ₁, hpow_side ρ₂]

/-- Linearity of `deficitFunc` in `f` (subtraction of smooth functions). -/
lemma deficitFunc_sub (cfg : TwoCycleConfig) {lamMin lamMax V : ℝ}
    {ρ₁ ρ₂ : Measure (ℝ × Vec3)}
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (p q' : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    deficitFunc cfg p q' ρ₁ ρ₂ (fun t => f t - g t) =
      deficitFunc cfg p q' ρ₁ ρ₂ f - deficitFunc cfg p q' ρ₁ ρ₂ g := by
  have hint : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
      ∀ (h : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ ℓ : ℕ,
      Integrable (fun x : ℝ × Vec3 =>
        ((x.1 ^ ℓ * iteratedDeriv ℓ h x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) ρ := by
    intro ρ hρ h hh ℓ
    have : IsFiniteMeasure ρ := hρ.isFinite
    have hcont : Continuous (fun x : ℝ × Vec3 =>
        ((x.1 ^ ℓ * iteratedDeriv ℓ h x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) :=
      (Complex.continuous_ofReal.comp ((continuous_fst.pow ℓ).mul
        ((contDiff_iteratedDeriv_top hh ℓ).continuous.comp continuous_fst))).mul
        ((v0PowCoeff_continuous cfg 1 ℓ (p, q')).comp continuous_snd)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
    exact hM x (by simpa using hx)
  have hsub_id : ∀ ℓ : ℕ, iteratedDeriv ℓ (fun t => f t - g t) =
      fun t => iteratedDeriv ℓ f t - iteratedDeriv ℓ g t := by
    intro ℓ
    induction ℓ with
    | zero => funext t; simp
    | succ ℓ ih =>
      funext t
      rw [iteratedDeriv_succ, ih,
        deriv_fun_sub ((contDiff_iteratedDeriv_top hf ℓ).differentiable (by decide) t)
          ((contDiff_iteratedDeriv_top hg ℓ).differentiable (by decide) t),
        ← iteratedDeriv_succ, ← iteratedDeriv_succ]
  unfold deficitFunc
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h1 : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
      ∫ x, ((x.1 ^ ℓ * iteratedDeriv ℓ (fun t => f t - g t) x.1 : ℝ) : ℂ) *
        v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ =
      (∫ x, ((x.1 ^ ℓ * iteratedDeriv ℓ f x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ) -
      (∫ x, ((x.1 ^ ℓ * iteratedDeriv ℓ g x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ) := by
    intro ρ hρ
    rw [← integral_sub (hint ρ hρ f hf ℓ) (hint ρ hρ g hg ℓ)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [hsub_id ℓ]
    dsimp only; push_cast; ring
  rw [h1 ρ₁ hρ₁, h1 ρ₂ hρ₂]; ring

/-- Key Theorem: Equal spectra under any additive periodic background force `𝒟_{p, q'}(f) = 0`
for EVERY `p, q' : ℕ` and EVERY smooth `f ∈ C^∞(ℝ)`. -/
lemma deficitFunc_eq_zero_of_spec {cfg : TwoCycleConfig} {Mclock : ℝ → ℝ}
    {lamMin lamMax V U : ℝ} {ρ₁ ρ₂ : Measure (ℝ × Vec3)} {B₁ B₂ : ℝ → ℝ → ℝ → ℝ}
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hMclock : SmoothDegreeOneLift Mclock)
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hB₁ : AdditivePeriodicBg Mclock 0 U B₁)
    (hB₂ : AdditivePeriodicBg Mclock 0 U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure 0 U),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2)
    (p q' : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    deficitFunc cfg p q' ρ₁ ρ₂ f = 0 := by
  have : IsFiniteMeasure ρ₁ := hρ₁.isFinite
  have : IsFiniteMeasure ρ₂ := hρ₂.isFinite
  set k₀ : ℕ := max p q' + 1
  set s : ℕ := p + q'
  -- Step 1: `deficitFunc` vanishes on every monomial `t ^ k` with `k ≥ k₀`
  have hpow0 : ∀ k : ℕ, k₀ ≤ k → deficitFunc cfg p q' ρ₁ ρ₂ (fun t : ℝ => t ^ k) = 0 := by
    intro k hk
    rw [deficitFunc_pow cfg hρ₁ hρ₂ p q' k,
      periodic_bg_mode_eq hlamMin hlam hV hU hMclock hρ₁ hρ₂ hB₁ hB₂ hspec 1 (Or.inl rfl)
        k p q' (by omega) (by omega), sub_self, mul_zero]
  -- Step 2: `deficitFunc` vanishes on `t ^ k₀ * Q.eval t` for every polynomial `Q : Polynomial ℝ`
  have hpoly0 : ∀ Q : Polynomial ℝ,
      deficitFunc cfg p q' ρ₁ ρ₂ (fun t : ℝ => t ^ k₀ * Q.eval t) = 0 := by
    intro Q
    have hlin_add : ∀ (g₁ g₂ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g₁ → ContDiff ℝ (⊤ : ℕ∞) g₂ →
        deficitFunc cfg p q' ρ₁ ρ₂ g₁ = 0 → deficitFunc cfg p q' ρ₁ ρ₂ g₂ = 0 →
        deficitFunc cfg p q' ρ₁ ρ₂ (fun t => g₁ t + g₂ t) = 0 := by
      intro g₁ g₂ hg₁ hg₂ h1 h2
      have hneg : deficitFunc cfg p q' ρ₁ ρ₂ (fun t => -g₂ t) = 0 := by
        have h := deficitFunc_sub cfg hρ₁ hρ₂ p q' contDiff_const hg₂ (f := fun _ => 0)
        have h0 : deficitFunc cfg p q' ρ₁ ρ₂ (fun _ => 0) = 0 := by
          unfold deficitFunc
          refine Finset.sum_eq_zero fun ℓ _ => ?_
          simp
        simpa [h0, h2] using h
      have hsub := deficitFunc_sub cfg hρ₁ hρ₂ p q' hg₁ hg₂.neg
      simpa [sub_neg_eq_add, h1, hneg] using hsub
    have hlin_smul : ∀ (c : ℝ) (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g →
        deficitFunc cfg p q' ρ₁ ρ₂ g = 0 →
        deficitFunc cfg p q' ρ₁ ρ₂ (fun t => c * g t) = 0 := by
      intro c g _ hg0
      have hder : ∀ ℓ : ℕ, iteratedDeriv ℓ (fun t => c * g t) = fun t => c * iteratedDeriv ℓ g t := by
        intro ℓ; funext t; exact iteratedDeriv_const_mul_field (f := g) c
      have heq : deficitFunc cfg p q' ρ₁ ρ₂ (fun t => c * g t) =
          (c : ℂ) * deficitFunc cfg p q' ρ₁ ρ₂ g := by
        unfold deficitFunc
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hmul : ∀ (ρ : Measure (ℝ × Vec3)),
            ∫ x, ((x.1 ^ ℓ * iteratedDeriv ℓ (fun t => c * g t) x.1 : ℝ) : ℂ) *
              v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ =
            (c : ℂ) * ∫ x, ((x.1 ^ ℓ * iteratedDeriv ℓ g x.1 : ℝ) : ℂ) *
              v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ := by
          intro ρ
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          rw [hder ℓ]; dsimp only; push_cast; ring
        rw [hmul ρ₁, hmul ρ₂]; ring
      rw [heq, hg0, mul_zero]
    induction Q using Polynomial.induction_on' with
    | add P₁ P₂ hP₁ hP₂ =>
      have heq : (fun t : ℝ => t ^ k₀ * (P₁ + P₂).eval t) =
          fun t => t ^ k₀ * P₁.eval t + t ^ k₀ * P₂.eval t := by
        funext t; simp [mul_add]
      rw [heq]
      exact hlin_add _ _ ((contDiff_id.pow k₀).mul (contDiff_poly_eval P₁))
        ((contDiff_id.pow k₀).mul (contDiff_poly_eval P₂)) hP₁ hP₂
    | monomial n a =>
      have heq : (fun t : ℝ => t ^ k₀ * (Polynomial.monomial n a).eval t) =
          fun t => a * t ^ (k₀ + n) := by
        funext t; simp [Polynomial.eval_monomial, pow_add]; ring
      rw [heq]
      exact hlin_smul a (fun t => t ^ (k₀ + n)) (contDiff_id.pow (k₀ + n)) (hpow0 (k₀ + n) (by omega))
  -- Step 3: Continuity bound of `deficitFunc` in the `C^s([lamMin, lamMax])` norm
  have hbound : ∃ C_tot : ℝ, 0 ≤ C_tot ∧ ∀ (h : ℝ → ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ ℓ ≤ s, ∀ t ∈ Set.Icc lamMin lamMax, |iteratedDeriv ℓ h t| ≤ ε) →
      ‖deficitFunc cfg p q' ρ₁ ρ₂ h‖ ≤ C_tot * ε := by
    -- Bound each `|x.1 ^ ℓ * v0PowCoeff cfg 1 x.2 ℓ (p, q')|` uniformly on `K`
    let K : Set (ℝ × Vec3) := Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 V)
    have hMv : ∀ ℓ : ℕ, ∃ M_ℓ : ℝ, 0 ≤ M_ℓ ∧ ∀ x ∈ K,
        ‖((x.1 ^ ℓ : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')‖ ≤ M_ℓ := by
      intro ℓ
      have hcont : Continuous (fun x : ℝ × Vec3 =>
          ((x.1 ^ ℓ : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) :=
        (Complex.continuous_ofReal.comp (continuous_fst.pow ℓ)).mul
          ((v0PowCoeff_continuous cfg 1 ℓ (p, q')).comp continuous_snd)
      obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
      exact ⟨max M0 0, le_max_right _ _, fun x hx => (hM0 x hx).trans (le_max_left _ _)⟩
    choose Mv hMv_nn hMv_le using hMv
    let C_tot : ℝ := ∑ ℓ ∈ Finset.range (s + 1),
      (ℓ.factorial : ℝ)⁻¹ * (Mv ℓ * ((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal))
    refine ⟨C_tot, Finset.sum_nonneg fun ℓ _ => by
        have := hMv_nn ℓ; have := ENNReal.toReal_nonneg (a := ρ₁ Set.univ)
        have := ENNReal.toReal_nonneg (a := ρ₂ Set.univ); positivity, fun h ε hε h_le => ?_⟩
    unfold deficitFunc
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hℓs : ℓ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hside : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        ‖∫ x, ((x.1 ^ ℓ * iteratedDeriv ℓ h x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ‖ ≤
          Mv ℓ * ε * (ρ Set.univ).toReal := by
      intro ρ hρ
      have : IsFiniteMeasure ρ := hρ.isFinite
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle_ae : ∀ᵐ x ∂ρ,
          ‖((x.1 ^ ℓ * iteratedDeriv ℓ h x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')‖ ≤ Mv ℓ * ε := by
        filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
        have hxK : x ∈ K := by simpa [K] using hx
        have heq : ((x.1 ^ ℓ * iteratedDeriv ℓ h x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q') =
            ((iteratedDeriv ℓ h x.1 : ℝ) : ℂ) * (((x.1 ^ ℓ : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) := by
          push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul (hMv_le ℓ x hxK) (h_le ℓ hℓs x.1 hxK.1) (abs_nonneg _) (hMv_nn ℓ)
      calc ∫ x, ‖((x.1 ^ ℓ * iteratedDeriv ℓ h x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')‖ ∂ρ
          ≤ ∫ _x, (Mv ℓ * ε) ∂ρ := by
            by_cases hint : Integrable (fun x => ‖((x.1 ^ ℓ * iteratedDeriv ℓ h x.1 : ℝ) : ℂ) *
                v0PowCoeff cfg 1 x.2 ℓ (p, q')‖) ρ
            · exact integral_mono_ae hint (integrable_const _) hle_ae
            · rw [integral_undef hint]
              exact integral_nonneg fun _ => mul_nonneg (hMv_nn ℓ) hε
        _ = Mv ℓ * ε * (ρ Set.univ).toReal := by
            rw [integral_const, smul_eq_mul, mul_comm]; rfl
    have htri := (norm_sub_le _ _).trans (add_le_add (hside ρ₁ hρ₁) (hside ρ₂ hρ₂))
    calc (ℓ.factorial : ℝ)⁻¹ * ‖(∫ x, _ ∂ρ₁) - ∫ x, _ ∂ρ₂‖
        ≤ (ℓ.factorial : ℝ)⁻¹ * (Mv ℓ * ε * (ρ₁ Set.univ).toReal + Mv ℓ * ε * (ρ₂ Set.univ).toReal) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (ℓ.factorial : ℝ)⁻¹ * (Mv ℓ * ((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal)) * ε := by ring
  obtain ⟨C_tot, hC_nn, hC_bnd⟩ := hbound
  -- Step 4: Approximate `u(t) = f(t) / t^k₀` in `C^s([lamMin, lamMax])` by polynomials `Q`
  let u : ℝ → ℝ := fun t => f t / t ^ k₀
  have hu_sm : ContDiffOn ℝ (⊤ : ℕ∞) u (Set.Ioi 0) :=
    hf.contDiffOn.div (contDiff_id.pow k₀).contDiffOn fun t ht => pow_ne_zero k₀ (ne_of_gt ht)
  -- Bound Leibniz constant for `t ↦ t ^ k₀` on `[lamMin, lamMax]`
  have hpow_bnd : ∃ B_pow : ℝ, 0 < B_pow ∧ ∀ ℓ ≤ s, ∀ j ≤ ℓ, ∀ t ∈ Set.Icc lamMin lamMax,
      ((ℓ.choose j : ℕ) : ℝ) * |iteratedDeriv j (fun y : ℝ => y ^ k₀) t| * (lamMax - lamMin) ^ (s - (ℓ - j)) ≤
        B_pow := by
    let B : ℝ := 1 + ∑ ℓ ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (ℓ + 1),
      ((ℓ.choose j : ℕ) : ℝ) * (k₀.descFactorial j : ℝ) * (max 1 lamMax) ^ k₀ *
        (lamMax - lamMin) ^ (s - (ℓ - j))
    refine ⟨B, ?_, fun ℓ hℓ j hj t ht => ?_⟩
    · have hnn : 0 ≤ ∑ ℓ ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (ℓ + 1),
          ((ℓ.choose j : ℕ) : ℝ) * (k₀.descFactorial j : ℝ) * (max 1 lamMax) ^ k₀ *
            (lamMax - lamMin) ^ (s - (ℓ - j)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          have : 0 ≤ lamMax - lamMin := sub_nonneg.mpr hlam.le
          have : 0 ≤ max 1 lamMax := le_trans zero_le_one (le_max_left _ _)
          positivity
      linarith
    · rw [iteratedDeriv_pow_nat, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
        abs_of_pos (lt_of_lt_of_le hlamMin ht.1)]
      have ht_le : t ^ (k₀ - j) ≤ (max 1 lamMax) ^ k₀ := by
        calc t ^ (k₀ - j) ≤ (max 1 lamMax) ^ (k₀ - j) :=
              pow_le_pow_left₀ (lt_of_lt_of_le hlamMin ht.1).le (ht.2.trans (le_max_right _ _)) _
          _ ≤ (max 1 lamMax) ^ k₀ := pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _)
      have h1 : ((ℓ.choose j : ℕ) : ℝ) * ((k₀.descFactorial j : ℝ) * t ^ (k₀ - j)) *
            (lamMax - lamMin) ^ (s - (ℓ - j)) ≤
          ((ℓ.choose j : ℕ) : ℝ) * (k₀.descFactorial j : ℝ) * (max 1 lamMax) ^ k₀ *
            (lamMax - lamMin) ^ (s - (ℓ - j)) := by
        have hdiff_nn : 0 ≤ (lamMax - lamMin) ^ (s - (ℓ - j)) := pow_nonneg (sub_nonneg.mpr hlam.le) _
        have hc_nn : 0 ≤ ((ℓ.choose j : ℕ) : ℝ) * (k₀.descFactorial j : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left ht_le hc_nn]
      have hterm_le : ((ℓ.choose j : ℕ) : ℝ) * (k₀.descFactorial j : ℝ) * (max 1 lamMax) ^ k₀ *
            (lamMax - lamMin) ^ (s - (ℓ - j)) ≤
          ∑ ℓ' ∈ Finset.range (s + 1), ∑ j' ∈ Finset.range (ℓ' + 1),
            ((ℓ'.choose j' : ℕ) : ℝ) * (k₀.descFactorial j' : ℝ) * (max 1 lamMax) ^ k₀ *
              (lamMax - lamMin) ^ (s - (ℓ' - j')) := by
        have hinner : ((ℓ.choose j : ℕ) : ℝ) * (k₀.descFactorial j : ℝ) * (max 1 lamMax) ^ k₀ *
              (lamMax - lamMin) ^ (s - (ℓ - j)) ≤
            ∑ j' ∈ Finset.range (ℓ + 1),
              ((ℓ.choose j' : ℕ) : ℝ) * (k₀.descFactorial j' : ℝ) * (max 1 lamMax) ^ k₀ *
                (lamMax - lamMin) ^ (s - (ℓ - j')) :=
          Finset.single_le_sum (f := fun j' => ((ℓ.choose j' : ℕ) : ℝ) * (k₀.descFactorial j' : ℝ) *
            (max 1 lamMax) ^ k₀ * (lamMax - lamMin) ^ (s - (ℓ - j')))
            (fun _ _ => by
              have : 0 ≤ lamMax - lamMin := sub_nonneg.mpr hlam.le
              have : 0 ≤ max 1 lamMax := le_trans zero_le_one (le_max_left _ _)
              positivity) (Finset.mem_range.mpr (by omega))
        exact hinner.trans (Finset.single_le_sum
          (f := fun ℓ' => ∑ j' ∈ Finset.range (ℓ' + 1),
            ((ℓ'.choose j' : ℕ) : ℝ) * (k₀.descFactorial j' : ℝ) * (max 1 lamMax) ^ k₀ *
              (lamMax - lamMin) ^ (s - (ℓ' - j')))
          (fun _ _ => Finset.sum_nonneg fun _ _ => by
            have : 0 ≤ lamMax - lamMin := sub_nonneg.mpr hlam.le
            have : 0 ≤ max 1 lamMax := le_trans zero_le_one (le_max_left _ _)
            positivity) (Finset.mem_range.mpr (by omega)))
      linarith
  obtain ⟨B_pow, hB_pos, hB_le⟩ := hpow_bnd
  -- Show `‖deficitFunc f‖ ≤ ε` for every `ε > 0`
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  let δ : ℝ := ε / ((C_tot + 1) * ((s + 1 : ℕ) : ℝ) * B_pow)
  have hδ : 0 < δ := by positivity
  obtain ⟨Q, hQ⟩ := exists_poly_approx_Cs hlamMin hlam s hu_sm hδ
  have hpow_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ k₀) := contDiff_id.pow k₀
  have hdiff_eq : deficitFunc cfg p q' ρ₁ ρ₂ f =
      deficitFunc cfg p q' ρ₁ ρ₂ (fun t => f t - t ^ k₀ * Q.eval t) := by
    rw [deficitFunc_sub cfg hρ₁ hρ₂ p q' hf (hpow_sm.mul (contDiff_poly_eval Q)),
      hpoly0 Q, sub_zero]
  rw [hdiff_eq]
  have hderiv_bnd : ∀ ℓ ≤ s, ∀ t ∈ Set.Icc lamMin lamMax,
      |iteratedDeriv ℓ (fun y => f y - y ^ k₀ * Q.eval y) t| ≤ ((s + 1 : ℕ) : ℝ) * B_pow * δ := by
    intro ℓ hℓ t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hlamMin ht.1
    have hiter_eq : ∀ (m : ℕ) (y : ℝ), 0 < y →
        iteratedDeriv m (fun z => f z - z ^ k₀ * Q.eval z) y =
        iteratedDeriv m (fun z => z ^ k₀ * (u z - Q.eval z)) y := by
      intro m
      induction m with
      | zero =>
        intro y hy
        have hy0 : y ^ k₀ ≠ 0 := pow_ne_zero k₀ (ne_of_gt hy)
        rw [iteratedDeriv_zero, iteratedDeriv_zero]
        dsimp only [u]; field_simp [hy0]
      | succ m ihm =>
        intro y hy
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hev' : iteratedDeriv m (fun z => f z - z ^ k₀ * Q.eval z) =ᶠ[nhds y]
            iteratedDeriv m (fun z => z ^ k₀ * (u z - Q.eval z)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz; exact ihm z hz
        exact hev'.deriv_eq
    rw [hiter_eq ℓ t ht_pos, iteratedDeriv_mul_on_Ioi hpow_sm.contDiffOn
      (hu_sm.sub (contDiff_poly_eval Q).contDiffOn) ℓ t ht_pos]
    have hsub_uQ : ∀ m : ℕ, iteratedDeriv m (fun y => u y - Q.eval y) t =
        iteratedDeriv m u t - iteratedDeriv m (fun y => Q.eval y) t := by
      intro m
      have hgen : ∀ (m : ℕ) (y : ℝ), 0 < y →
          iteratedDeriv m (fun z => u z - Q.eval z) y =
            iteratedDeriv m u y - iteratedDeriv m (fun z => Q.eval z) y := by
        intro m
        induction m with
        | zero => intro y _; simp
        | succ m ihm =>
          intro y hy
          rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
          have hev_m : iteratedDeriv m (fun z => u z - Q.eval z) =ᶠ[nhds y]
              fun z => iteratedDeriv m u z - iteratedDeriv m (fun z => Q.eval z) z := by
            filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz; exact ihm z hz
          rw [hev_m.deriv_eq]
          have hu_m : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv m u) (Set.Ioi 0) := by
            clear ihm hev_m
            induction m with
            | zero => simpa using hu_sm
            | succ m ih =>
              have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => fderivWithin ℝ (iteratedDeriv m u) (Set.Ioi 0) z 1)
                  (Set.Ioi 0) :=
                ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
                  (ih.fderivWithin isOpen_Ioi.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)))
              have hder : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (iteratedDeriv m u)) (Set.Ioi 0) :=
                hfd.congr fun z hz => by
                  rw [fderivWithin_of_isOpen isOpen_Ioi hz]
                  exact ((ih.differentiableOn (by decide) z hz).differentiableAt
                    (isOpen_Ioi.mem_nhds hz)).hasFDerivAt.hasDerivAt.deriv
              simpa [iteratedDeriv_succ] using hder
          exact deriv_fun_sub
            ((hu_m.differentiableOn (by decide) y hy).differentiableAt (isOpen_Ioi.mem_nhds hy))
            ((contDiff_iteratedDeriv_top (contDiff_poly_eval Q) m).differentiable (by decide) y)
      exact hgen m t ht_pos
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range (ℓ + 1),
          |((ℓ.choose j : ℕ) : ℝ) * iteratedDeriv j (fun y : ℝ => y ^ k₀) t *
            iteratedDeriv (ℓ - j) (fun y => u y - Q.eval y) t|
        ≤ ∑ _j ∈ Finset.range (ℓ + 1), (B_pow * δ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjℓ : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hsub_uQ (ℓ - j), abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 := hQ (ℓ - j) (by omega) t ht
          have h2 := hB_le ℓ hℓ j hjℓ t ht
          calc ((ℓ.choose j : ℕ) : ℝ) * |iteratedDeriv j (fun y : ℝ => y ^ k₀) t| *
                |iteratedDeriv (ℓ - j) u t - iteratedDeriv (ℓ - j) (fun y => Q.eval y) t|
              ≤ ((ℓ.choose j : ℕ) : ℝ) * |iteratedDeriv j (fun y : ℝ => y ^ k₀) t| *
                ((lamMax - lamMin) ^ (s - (ℓ - j)) * δ) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (((ℓ.choose j : ℕ) : ℝ) * |iteratedDeriv j (fun y : ℝ => y ^ k₀) t| *
                (lamMax - lamMin) ^ (s - (ℓ - j))) * δ := by ring
            _ ≤ B_pow * δ := mul_le_mul_of_nonneg_right h2 hδ.le
      _ = ((ℓ + 1 : ℕ) : ℝ) * (B_pow * δ) := by simp
      _ ≤ ((s + 1 : ℕ) : ℝ) * B_pow * δ := by
          have hls : ((ℓ + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ hℓ)
          nlinarith [mul_pos hB_pos hδ]
  refine (hC_bnd _ (((s + 1 : ℕ) : ℝ) * B_pow * δ) (by positivity) hderiv_bnd).trans ?_
  have hpos_den : 0 < (C_tot + 1) * ((s + 1 : ℕ) : ℝ) * B_pow := by positivity
  calc C_tot * (((s + 1 : ℕ) : ℝ) * B_pow * δ)
      ≤ (C_tot + 1) * (((s + 1 : ℕ) : ℝ) * B_pow * δ) := by
        nlinarith [mul_pos (mul_pos (show (0 : ℝ) < ((s + 1 : ℕ) : ℝ) by positivity) hB_pos) hδ]
    _ = ε := by dsimp only [δ]; field_simp [hpos_den.ne']

/-- Proposition 1(1): Universal mass-marginal and total-background recovery for arbitrary compact
joint measures under additive periodic backgrounds. -/
lemma prop1_part1_bg_recovery (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ)
    (lamMin lamMax V U : ℝ) (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hMclock : SmoothDegreeOneLift Mclock)
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hB₁ : AdditivePeriodicBg Mclock 0 U B₁)
    (hB₂ : AdditivePeriodicBg Mclock 0 U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure 0 U),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) :
    ρ₁.map Prod.fst = ρ₂.map Prod.fst ∧
    (∀ᵐ p ∂(baseObsMeasure 0 U), B₁ p.1 p.2.1 p.2.2 = B₂ p.1 p.2.1 p.2.2) := by
  have : IsFiniteMeasure ρ₁ := hρ₁.isFinite
  have : IsFiniteMeasure ρ₂ := hρ₂.isFinite
  refine ⟨thm2_part1 cfg Mclock lamMin lamMax V U ρ₁ ρ₂ B₁ B₂
    hlamMin hlam hV hU hMclock hρ₁ hρ₂ hB₁ hB₂ hspec, ?_⟩
  -- For EVERY `(α, δ)` and EVERY `E > 0`, the signal integrals of `ρ₁` and `ρ₂` agree!
  have hsig_eq : ∀ (E α δ : ℝ), 0 < E →
      ∫ x, recoilKernel E (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ₁ =
      ∫ x, recoilKernel E (x.1 * ‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ∂ρ₂ := by
    intro E α δ hE
    let c := twoCycleVel cfg α δ
    -- Step A: All moments `∫ (λ ‖v - c‖²)^k dρ_i` agree for every `k : ℕ`
    have hmom_all : ∀ k : ℕ,
        ∫ x, (x.1 * ‖x.2 - c‖ ^ 2) ^ k ∂ρ₁ = ∫ x, (x.1 * ‖x.2 - c‖ ^ 2) ^ k ∂ρ₂ := by
      intro k
      apply Complex.ofReal_injective
      rw [moment_trig_expand cfg 1 (Or.inr rfl) ρ₁ hρ₁ k α δ,
        moment_trig_expand cfg 1 (Or.inr rfl) ρ₂ hρ₂ k α δ]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      have h0 := deficitFunc_eq_zero_of_spec hlamMin hlam hV hU hMclock hρ₁ hρ₂ hB₁ hB₂ hspec
        (k - m.1).toNat (k - 1 * m.2).toNat (show ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ k) from contDiff_id.pow k)
      rw [deficitFunc_pow cfg hρ₁ hρ₂] at h0
      have hCne : ((channelCoeff cfg 1 : ℂ) ^ k)⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero k (Complex.ofReal_ne_zero.mpr (channelCoeff_pos cfg 1).ne'))
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hCne)
    -- Step B: Pushforward of `ψ(x) = x.1 * ‖x.2 - c‖² + 1` onto `[1, U + 1]` agrees!
    let ψ : ℝ × Vec3 → ℝ := fun x => x.1 * ‖x.2 - c‖ ^ 2 + 1
    have hψ_cont : Continuous ψ :=
      (continuous_fst.mul ((continuous_snd.sub continuous_const).norm.pow 2)).add continuous_const
    have hψ_meas : Measurable ψ := hψ_cont.measurable
    have : IsFiniteMeasure (ρ₁.map ψ) := Measure.isFiniteMeasure_map ρ₁ ψ
    have : IsFiniteMeasure (ρ₂.map ψ) := Measure.isFiniteMeasure_map ρ₂ ψ
    have hUpos : 0 < U := by
      have : 0 < lamMax := hlamMin.trans hlam
      have : 0 < cfg.a := cfg.ha; have : 0 < cfg.b := cfg.hb
      exact lt_of_lt_of_le (by positivity) hU
    have hsupp : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        (ρ.map ψ) (Set.Icc (1 : ℝ) (U + 1))ᶜ = 0 := by
      intro ρ hρ
      rw [Measure.map_apply hψ_meas measurableSet_Icc.compl]
      refine measure_mono_null (fun x hx => ?_) hρ.support_subset
      intro hmem
      apply hx
      have h1 : 0 ≤ x.1 * ‖x.2 - c‖ ^ 2 :=
        mul_nonneg (hlamMin.le.trans hmem.1.1) (sq_nonneg _)
      have hv : ‖x.2‖ ≤ V := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem.2
      have hvc : ‖x.2 - c‖ ≤ V + cfg.a + cfg.b := by
        calc ‖x.2 - c‖ ≤ ‖x.2‖ + ‖c‖ := norm_sub_le _ _
          _ ≤ V + (cfg.a + cfg.b) := add_le_add hv (twoCycleVel_norm_le cfg α δ)
          _ = V + cfg.a + cfg.b := by ring
      have h2 : x.1 * ‖x.2 - c‖ ^ 2 ≤ U := by
        calc x.1 * ‖x.2 - c‖ ^ 2 ≤ lamMax * (V + cfg.a + cfg.b) ^ 2 :=
              mul_le_mul hmem.1.2 (pow_le_pow_left₀ (norm_nonneg _) hvc 2) (sq_nonneg _)
                (hlamMin.trans hlam).le
          _ ≤ U := hU
      exact ⟨by linarith, by linarith⟩
    have hmap_eq : ρ₁.map ψ = ρ₂.map ψ := by
      refine measure_eq_of_moments_eq_Icc zero_lt_one (by linarith) (hsupp ρ₁ hρ₁) (hsupp ρ₂ hρ₂)
        fun k _ => ?_
      rw [integral_map (f := fun t : ℝ => t ^ k) hψ_meas.aemeasurable (continuous_pow k).aestronglyMeasurable,
        integral_map (f := fun t : ℝ => t ^ k) hψ_meas.aemeasurable (continuous_pow k).aestronglyMeasurable]
      have hexp : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
          ∫ x, (x.1 * ‖x.2 - c‖ ^ 2 + 1) ^ k ∂ρ =
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ∫ x, (x.1 * ‖x.2 - c‖ ^ 2) ^ j ∂ρ := by
        intro ρ hρ
        have : IsFiniteMeasure ρ := hρ.isFinite
        have hrew : (fun x : ℝ × Vec3 => (x.1 * ‖x.2 - c‖ ^ 2 + 1) ^ k) =
            fun x => ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (x.1 * ‖x.2 - c‖ ^ 2) ^ j := by
          funext x; rw [add_pow]; refine Finset.sum_congr rfl fun j _ => by simp; ring
        rw [hrew, integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
        · intro j _
          have hcont : Continuous (fun x : ℝ × Vec3 => (k.choose j : ℝ) * (x.1 * ‖x.2 - c‖ ^ 2) ^ j) :=
            continuous_const.mul ((continuous_fst.mul ((continuous_snd.sub continuous_const).norm.pow 2)).pow j)
          obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
            hcont.continuousOn
          refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
          exact hM x (by simpa using hx)
      change ∫ x, (x.1 * ‖x.2 - c‖ ^ 2 + 1) ^ k ∂ρ₁ = ∫ x, (x.1 * ‖x.2 - c‖ ^ 2 + 1) ^ k ∂ρ₂
      rw [hexp ρ₁ hρ₁, hexp ρ₂ hρ₂]
      refine Finset.sum_congr rfl fun j _ => by rw [hmom_all j]
    -- Step C: Integrate bounded measurable `q ↦ recoilKernel E (q - 1)` against `ρ₁.map ψ = ρ₂.map ψ`
    let K_shift : ℝ → ℝ := fun q => recoilKernel E (q - 1)
    have hK_meas : Measurable K_shift := by
      unfold K_shift recoilKernel
      have hsub : Measurable (fun q : ℝ => q - 1) := measurable_id.sub measurable_const
      have hset : MeasurableSet {q : ℝ | 0 < q - 1 ∧ 0 < E ∧ E ≤ q - 1} := by
        have heq : {q : ℝ | 0 < q - 1 ∧ 0 < E ∧ E ≤ q - 1} =
            {q : ℝ | 0 < q - 1} ∩ ({q : ℝ | 0 < E} ∩ {q : ℝ | E ≤ q - 1}) := rfl
        rw [heq]
        exact (measurableSet_lt measurable_const hsub).inter
          ((measurableSet_lt measurable_const measurable_const).inter
            (measurableSet_le measurable_const hsub))
      exact Measurable.ite hset (hsub.sqrt.inv) measurable_const
    have h1 := integral_map (μ := ρ₁) hψ_meas.aemeasurable hK_meas.aestronglyMeasurable
    have h2 := integral_map (μ := ρ₂) hψ_meas.aemeasurable hK_meas.aestronglyMeasurable
    have hsimp : ∀ x : ℝ × Vec3, K_shift (ψ x) = recoilKernel E (x.1 * ‖x.2 - c‖ ^ 2) := fun x => by
      simp [K_shift, ψ]
    simp_rw [hsimp] at h1 h2
    rw [← h1, ← h2, hmap_eq]
  -- Subtract equal signals from `hspec` a.e. on `baseObsMeasure 0 U` (where `E > 0` a.e.!)
  have hEpos_ae : ∀ᵐ p ∂(baseObsMeasure 0 U), 0 < p.1 := by
    have h0 : (volume.restrict (Set.Icc (0 : ℝ) U)) {0} = 0 := by
      rw [Measure.restrict_apply (MeasurableSet.singleton (0 : ℝ))]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    have hle : ∀ᵐ E ∂(volume.restrict (Set.Icc (0 : ℝ) U)), 0 < E := by
      have hmem := ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := U))
      have hne0 : ∀ᵐ E ∂(volume.restrict (Set.Icc (0 : ℝ) U)), E ≠ 0 := by
        rw [ae_iff]; simp [h0]
      filter_upwards [hmem, hne0] with E hE hne
      exact lt_of_le_of_ne hE.1 hne.symm
    exact Measure.quasiMeasurePreserving_fst.ae hle
  filter_upwards [hspec, hEpos_ae] with p hp hE
  unfold recoilSpectrumPhase at hp
  rw [hsig_eq p.1 p.2.1 p.2.2 hE] at hp
  linarith

/-! ## 3. Iterated Primitives, Antitone Continuity, Open Interval Decomposition, and BV Criterion -/

/-- `n`-fold primitive anchored at `a`: `iterPrim a 0 g = g`,
`iterPrim a (n+1) g x = ∫ t in a..x, iterPrim a n g t`. -/
noncomputable def iterPrim (a : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | n + 1, g => fun x => ∫ t in a..x, iterPrim a n g t

lemma contDiff_iterPrim (a : ℝ) (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (iterPrim a n g) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    have hder : ∀ x : ℝ, HasDerivAt (iterPrim a (n + 1) g) (iterPrim a n g x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (ih.continuous.intervalIntegrable a x)
        (ih.continuous.stronglyMeasurableAtFilter volume (nhds x)) ih.continuous.continuousAt
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hder x).differentiableAt, ?_⟩
    have heq : deriv (iterPrim a (n + 1) g) = iterPrim a n g := funext fun x => (hder x).deriv
    rw [heq]; exact ih

lemma deriv_iterPrim (a : ℝ) (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    deriv (iterPrim a (n + 1) g) = iterPrim a n g := by
  funext x
  have hsm := contDiff_iterPrim a n hg
  exact (intervalIntegral.integral_hasDerivAt_right (hsm.continuous.intervalIntegrable a x)
    (hsm.continuous.stronglyMeasurableAtFilter volume (nhds x)) hsm.continuous.continuousAt).deriv

lemma iteratedDeriv_iterPrim (a : ℝ) {r ℓ : ℕ} (hℓr : ℓ ≤ r) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    iteratedDeriv ℓ (iterPrim a r g) = iterPrim a (r - ℓ) g := by
  induction ℓ generalizing r with
  | zero => simp
  | succ ℓ ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    have heq : r - ℓ = (r - (ℓ + 1)) + 1 := by omega
    rw [heq, deriv_iterPrim a _ hg]

/-- Cauchy's repeated integration formula: for `m ≥ 1` and `a ≤ x`,
`iterPrim a m g x = ∫ t in a..x, ((x - t)^{m-1} / (m-1)!) * g t`. -/
lemma iterPrim_eq_cauchy (a : ℝ) {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ) :
    iterPrim a m g x =
      ∫ t in a..x, ((x - t) ^ (m - 1) / ((m - 1).factorial : ℝ)) * g t := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k generalizing x with
  | zero => simp [iterPrim]
  | succ k ih =>
    -- Prove equality by differentiating both sides in `x` and checking equality at `x = a`!
    let L : ℝ → ℝ := iterPrim a (k + 2) g
    let R : ℝ → ℝ := fun y => ∫ t in a..y, ((y - t) ^ (k + 1) / ((k + 1).factorial : ℝ)) * g t
    have hL_der : ∀ y : ℝ, HasDerivAt L (iterPrim a (k + 1) g y) y := fun y =>
      intervalIntegral.integral_hasDerivAt_right
        ((contDiff_iterPrim a (k + 1) hg).continuous.intervalIntegrable a y)
        ((contDiff_iterPrim a (k + 1) hg).continuous.stronglyMeasurableAtFilter volume (nhds y))
        (contDiff_iterPrim a (k + 1) hg).continuous.continuousAt
    -- Expand `(y - t)^{k+1} = ∑ j, C(k+1, j) y^j (-t)^{k+1-j}` so `R` is a finite sum of `y^j * ∫_a^y (-t)^{...} g(t)`!
    have hR_der : ∀ y : ℝ, HasDerivAt R (iterPrim a (k + 1) g y) y := by
      intro y
      let F : ℕ → ℝ → ℝ := fun j z =>
        ((k + 1).choose j : ℝ) / ((k + 1).factorial : ℝ) * z ^ j *
          ∫ t in a..z, (-t) ^ (k + 1 - j) * g t
      have hReq : R = fun z => ∑ j ∈ Finset.range (k + 2), F j z := by
        funext z
        dsimp only [R, F]
        have hbin : ∀ t : ℝ, ((z - t) ^ (k + 1) / ((k + 1).factorial : ℝ)) * g t =
            ∑ j ∈ Finset.range (k + 2),
              (((k + 1).choose j : ℝ) / ((k + 1).factorial : ℝ) * z ^ j) *
                ((-t) ^ (k + 1 - j) * g t) := by
          intro t
          rw [show z - t = z + (-t) by ring, add_pow, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hbin]
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_const_mul]
        · intro j _
          exact (continuous_const.mul (((continuous_neg.pow _).mul hg.continuous))).intervalIntegrable _ _
      have hFj_der : ∀ j ∈ Finset.range (k + 2),
          HasDerivAt (F j)
            (((k + 1).choose j : ℝ) / ((k + 1).factorial : ℝ) *
              (((j : ℝ) * y ^ (j - 1)) * (∫ t in a..y, (-t) ^ (k + 1 - j) * g t) +
                y ^ j * ((-y) ^ (k + 1 - j) * g y))) y := by
        intro j _
        have h1 : HasDerivAt (fun z : ℝ => z ^ j) ((j : ℝ) * y ^ (j - 1)) y := hasDerivAt_pow j y
        have hc : Continuous (fun t : ℝ => (-t) ^ (k + 1 - j) * g t) :=
          (continuous_neg.pow _).mul hg.continuous
        have h2 : HasDerivAt (fun z => ∫ t in a..z, (-t) ^ (k + 1 - j) * g t)
            ((-y) ^ (k + 1 - j) * g y) y :=
          intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a y)
            (hc.stronglyMeasurableAtFilter volume (nhds y)) hc.continuousAt
        have h3 := (h1.mul h2).const_mul (((k + 1).choose j : ℝ) / ((k + 1).factorial : ℝ))
        exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
          simp only [F, Pi.mul_apply]; ring)
      have hsum : HasDerivAt R
          (∑ j ∈ Finset.range (k + 2),
            ((k + 1).choose j : ℝ) / ((k + 1).factorial : ℝ) *
              (((j : ℝ) * y ^ (j - 1)) * (∫ t in a..y, (-t) ^ (k + 1 - j) * g t) +
                y ^ j * ((-y) ^ (k + 1 - j) * g y))) y :=
        (HasDerivAt.sum hFj_der).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => by rw [hReq]; simp)
      have hsum_val : (∑ j ∈ Finset.range (k + 2),
          ((k + 1).choose j : ℝ) / ((k + 1).factorial : ℝ) *
            ((j : ℝ) * y ^ (j - 1) * (∫ t in a..y, (-t) ^ (k + 1 - j) * g t) +
              y ^ j * ((-y) ^ (k + 1 - j) * g y))) = iterPrim a (k + 1) g y := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hvan : ∑ j ∈ Finset.range (k + 2),
            ((k + 1).choose j : ℝ) / ((k + 1).factorial : ℝ) * (y ^ j * ((-y) ^ (k + 1 - j) * g y)) = 0 := by
          have h1 : ∑ j ∈ Finset.range (k + 2),
              ((k + 1).choose j : ℝ) / ((k + 1).factorial : ℝ) * (y ^ j * ((-y) ^ (k + 1 - j) * g y)) =
              (g y / ((k + 1).factorial : ℝ)) *
                ∑ j ∈ Finset.range (k + 2), y ^ j * (-y) ^ (k + 1 - j) * ((k + 1).choose j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1, ← add_pow, add_neg_cancel, zero_pow (Nat.succ_ne_zero k), mul_zero]
        rw [hvan, add_zero, ih y (by omega), Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
        have hbin' : ∀ t : ℝ, ((y - t) ^ k / (k.factorial : ℝ)) * g t =
            ∑ j ∈ Finset.range (k + 1),
              ((k.choose j : ℝ) / (k.factorial : ℝ) * y ^ j) * ((-t) ^ (k - j) * g t) := by
          intro t
          rw [show y - t = y + (-t) by ring, add_pow, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hbin']
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [intervalIntegral.integral_const_mul]
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hch : (((k + 1).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
              ((k + 1 : ℕ) : ℝ) * ((k.choose j : ℕ) : ℝ) := by
            have := Nat.add_one_mul_choose_eq k j
            have hcast : ((k + 1 : ℕ) : ℝ) * ((k.choose j : ℕ) : ℝ) =
                (((k + 1).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
              exact_mod_cast this
            exact hcast.symm
          have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ k
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hcoeff : ((k + 1).choose (j + 1) : ℝ) / ((k + 1).factorial : ℝ) * ((j + 1 : ℕ) : ℝ) =
              (k.choose j : ℝ) / (k.factorial : ℝ) := by
            rw [hfac]; field_simp [hk1, hkf]; linarith
          simp only [Nat.succ_sub_succ]
          calc ((k + 1).choose (j + 1) : ℝ) / ((k + 1).factorial : ℝ) *
                (((j + 1 : ℕ) : ℝ) * y ^ j * ∫ t in a..y, (-t) ^ (k - j) * g t)
              = (((k + 1).choose (j + 1) : ℝ) / ((k + 1).factorial : ℝ) * ((j + 1 : ℕ) : ℝ)) *
                (y ^ j * ∫ t in a..y, (-t) ^ (k - j) * g t) := by ring
            _ = (k.choose j : ℝ) / (k.factorial : ℝ) * (y ^ j * ∫ t in a..y, (-t) ^ (k - j) * g t) := by
                rw [hcoeff]
            _ = _ := by ring
        · intro j _
          exact (continuous_const.mul ((continuous_neg.pow _).mul hg.continuous)).intervalIntegrable _ _
      rwa [hsum_val] at hsum
    have hdiff_zero : ∀ y : ℝ, deriv (fun z => L z - R z) y = 0 := fun y => by
      have h := (hL_der y).sub (hR_der y)
      rw [sub_self] at h; exact h.deriv
    have hconst : L x - R x = L a - R a :=
      is_const_of_deriv_eq_zero (fun y => ((hL_der y).sub (hR_der y)).differentiableAt)
        hdiff_zero x a
    have hLa : L a = 0 := by simp [L, iterPrim]
    have hRa : R a = 0 := by simp [R]
    change L x = R x
    linarith

/-- Every antitone real function `f : ℝ → ℝ` has at most countably many discontinuity points. -/
lemma countable_not_continuousAt_antitone {f : ℝ → ℝ} (hf : Antitone f) :
    { t : ℝ | ¬ ContinuousAt f t }.Countable := by
  -- Negation `-f` is monotone, and has the exact same discontinuity points
  have hmono : Monotone (fun t => -f t) := fun a b hab => neg_le_neg (hf hab)
  have hset : { t : ℝ | ¬ ContinuousAt f t } = { t : ℝ | ¬ ContinuousAt (fun s => -f s) t } := by
    ext t
    exact not_congr ⟨fun h => h.neg, fun h => by
      have h' : ContinuousAt (fun s => - -f s) t := h.neg
      simp only [neg_neg] at h'; exact h'⟩
  rw [hset]
  exact hmono.countable_not_continuousAt

/-- Every open subset `W ⊆ (u, v)` satisfies `c • volume W ≤ M W` whenever `c • volume (Ioo a b) ≤ M (Ioo a b)`
for all `u ≤ a < b ≤ v`, hence `c • volume.restrict (Ioo u v) ≤ M`. -/
lemma measure_le_of_le_Ioo {u v c : ℝ} (_huv : u < v) (_hc : 0 < c) {M : Measure ℝ}
    [IsFiniteMeasure M]
    (hIoo : ∀ a b : ℝ, u ≤ a → a < b → b ≤ v →
      ENNReal.ofReal c * volume (Set.Ioo a b) ≤ M (Set.Ioo a b)) :
    ENNReal.ofReal c • volume.restrict (Set.Ioo u v) ≤ M := by
  -- Step 1: Inequality holds for every open `W ⊆ Ioo u v` via connected-component decomposition
  have hopen : ∀ W : Set ℝ, IsOpen W → W ⊆ Set.Ioo u v →
      ENNReal.ofReal c * volume W ≤ M W := by
    intro W hW hWsub
    -- For each `x ∈ W`, let `comp x = {y ∈ W | Set.uIcc x y ⊆ W}` (the open-interval component of `x`)
    let comp : ℝ → Set ℝ := fun x => { y ∈ W | Set.uIcc x y ⊆ W }
    have hcomp_Ioo : ∀ x ∈ W, ∃ a b : ℝ, u ≤ a ∧ a < x ∧ x < b ∧ b ≤ v ∧ comp x = Set.Ioo a b := by
      intro x hx
      let a := sInf (comp x)
      let b := sSup (comp x)
      have hx_mem : x ∈ comp x := ⟨hx, by simp [hx]⟩
      have hsub_W : comp x ⊆ W := fun _ hy => hy.1
      have hsub_uv : comp x ⊆ Set.Ioo u v := hsub_W.trans hWsub
      have hbddB : BddBelow (comp x) := ⟨u, fun y hy => (hsub_uv hy).1.le⟩
      have hbddA : BddAbove (comp x) := ⟨v, fun y hy => (hsub_uv hy).2.le⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW x hx
      have hax : a < x := by
        have hmem : x - r / 2 ∈ comp x := by
          refine ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
            abs_of_pos (show 0 < r / 2 by positivity)]; linarith), ?_⟩
          intro z hz
          rw [Set.uIcc_of_ge (by linarith)] at hz
          apply hball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        exact lt_of_le_of_lt (csInf_le hbddB hmem) (by linarith)
      have hxb : x < b := by
        have hmem : x + r / 2 ∈ comp x := by
          refine ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
            abs_of_pos (show 0 < r / 2 by positivity)]; linarith), ?_⟩
          intro z hz
          rw [Set.uIcc_of_le (by linarith)] at hz
          apply hball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        exact lt_of_lt_of_le (by linarith) (le_csSup hbddA hmem)
      have hua : u ≤ a := le_csInf ⟨x, hx_mem⟩ fun y hy => (hsub_uv hy).1.le
      have hbv : b ≤ v := csSup_le ⟨x, hx_mem⟩ fun y hy => (hsub_uv hy).2.le
      refine ⟨a, b, hua, hax, hxb, hbv, ?_⟩
      ext y
      constructor
      · intro hy
        have hya : a ≤ y := csInf_le hbddB hy
        have hyb : y ≤ b := le_csSup hbddA hy
        obtain ⟨ry, hry, hbally⟩ := Metric.isOpen_iff.mp hW y hy.1
        have hlt1 : a < y := by
          have hmem : y - ry / 2 ∈ comp x := by
            have h1 : y - ry / 2 ∈ W := hbally (by rw [Metric.mem_ball, Real.dist_eq,
              sub_sub_cancel_left, abs_neg, abs_of_pos (show 0 < ry / 2 by positivity)]; linarith)
            refine ⟨h1, fun z hz => ?_⟩
            by_cases hzy : z ≤ y
            · by_cases hzx : z ∈ Set.uIcc x y
              · exact hy.2 hzx
              · apply hbally; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                have hlo : y - ry / 2 ≤ z := by
                  rcases le_total x (y - ry / 2) with h | h
                  · rw [Set.uIcc_of_le h] at hz
                    rcases le_total x y with hxy | hyx
                    · rw [Set.uIcc_of_le hxy] at hzx; exfalso; exact hzx ⟨hz.1, hzy⟩
                    · linarith
                  · rw [Set.uIcc_of_ge h] at hz; exact hz.1
                exact ⟨by linarith, by linarith⟩
            · push Not at hzy
              apply hy.2
              rcases le_total x (y - ry / 2) with h | h
              · rw [Set.uIcc_of_le h] at hz; linarith [hz.2]
              · rw [Set.uIcc_of_ge h] at hz
                rw [Set.uIcc_of_ge (by linarith [hz.2])]; exact ⟨by linarith, hz.2⟩
          exact lt_of_le_of_lt (csInf_le hbddB hmem) (by linarith)
        have hlt2 : y < b := by
          have hmem : y + ry / 2 ∈ comp x := by
            have h1 : y + ry / 2 ∈ W := hbally (by rw [Metric.mem_ball, Real.dist_eq,
              add_sub_cancel_left, abs_of_pos (show 0 < ry / 2 by positivity)]; linarith)
            refine ⟨h1, fun z hz => ?_⟩
            by_cases hzy : y ≤ z
            · by_cases hzx : z ∈ Set.uIcc x y
              · exact hy.2 hzx
              · apply hbally; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                have hhi : z ≤ y + ry / 2 := by
                  rcases le_total x (y + ry / 2) with h | h
                  · rw [Set.uIcc_of_le h] at hz; exact hz.2
                  · rw [Set.uIcc_of_ge h] at hz
                    rw [Set.uIcc_of_ge (by linarith)] at hzx
                    exfalso; exact hzx ⟨hzy, hz.2⟩
                exact ⟨by linarith, by linarith⟩
            · push Not at hzy
              apply hy.2
              rcases le_total x (y + ry / 2) with h | h
              · rw [Set.uIcc_of_le h] at hz
                rw [Set.uIcc_of_le (by linarith [hz.1])]; exact ⟨hz.1, by linarith⟩
              · rw [Set.uIcc_of_ge h] at hz; linarith [hz.1]
          exact lt_of_lt_of_le (by linarith) (le_csSup hbddA hmem)
        exact ⟨hlt1, hlt2⟩
      · intro ⟨hya, hyb⟩
        by_cases hyx : y ≤ x
        · obtain ⟨z, hz_mem, hzy⟩ := exists_lt_of_csInf_lt ⟨x, hx_mem⟩ hya
          have hsub : Set.uIcc x y ⊆ Set.uIcc x z := by
            intro w hw
            rw [Set.uIcc_of_ge hyx] at hw
            rw [Set.uIcc_of_ge (hzy.le.trans hyx)]
            exact ⟨hzy.le.trans hw.1, hw.2⟩
          exact ⟨hz_mem.2 (hsub Set.right_mem_uIcc), hsub.trans hz_mem.2⟩
        · push Not at hyx
          obtain ⟨z, hz_mem, hyz⟩ := exists_lt_of_lt_csSup ⟨x, hx_mem⟩ hyb
          have hsub : Set.uIcc x y ⊆ Set.uIcc x z := by
            intro w hw
            rw [Set.uIcc_of_le hyx.le] at hw
            rw [Set.uIcc_of_le (hyx.le.trans hyz.le)]
            exact ⟨hw.1, hw.2.trans hyz.le⟩
          exact ⟨hz_mem.2 (hsub Set.right_mem_uIcc), hsub.trans hz_mem.2⟩
    -- Two components are either equal or disjoint
    have huIcc_trans : ∀ x y z : ℝ, Set.uIcc x z ⊆ Set.uIcc x y ∪ Set.uIcc y z := by
      intro x y z w hw
      rw [Set.mem_uIcc] at hw
      rw [Set.mem_union, Set.mem_uIcc, Set.mem_uIcc]
      rcases le_total w y with hwy | hyw <;> rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl ⟨h1, hwy⟩)
      · exact Or.inr (Or.inr ⟨h1, hwy⟩)
      · exact Or.inr (Or.inl ⟨hyw, h2⟩)
      · exact Or.inl (Or.inr ⟨hyw, h2⟩)
    have hcomp_eq : ∀ x y : ℝ, x ∈ W → y ∈ comp x → comp y = comp x := by
      intro x y hx hy
      ext z
      constructor
      · intro hz
        refine ⟨hz.1, (huIcc_trans x y z).trans (Set.union_subset hy.2 hz.2)⟩
      · intro hz
        have hxy_sym : Set.uIcc y x ⊆ W := by rw [Set.uIcc_comm]; exact hy.2
        refine ⟨hz.1, (huIcc_trans y x z).trans (Set.union_subset hxy_sym hz.2)⟩
    -- Countable indexing by `ℚ`: `W = ⋃ q : ℚ with (q : ℝ) ∈ W, comp (q : ℝ)`
    let 𝒞 : Set (Set ℝ) := (fun q : ℚ => comp (q : ℝ)) '' { q : ℚ | (q : ℝ) ∈ W }
    have h𝒞_count : 𝒞.Countable := (Set.to_countable _).image _
    have h𝒞_union : ⋃₀ 𝒞 = W := by
      ext x
      constructor
      · rintro ⟨S, ⟨q, hq, rfl⟩, hxS⟩; exact hxS.1
      · intro hx
        obtain ⟨a, b, _, hax, hxb, _, hEq⟩ := hcomp_Ioo x hx
        obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (hax.trans hxb)
        have hq_mem : (q : ℝ) ∈ comp x := by rw [hEq]; exact ⟨hqa, hqb⟩
        refine ⟨comp (q : ℝ), ⟨q, hq_mem.1, rfl⟩, ?_⟩
        rw [hcomp_eq x (q : ℝ) hx hq_mem]
        exact ⟨hx, by simp [hx]⟩
    have h𝒞_disj : 𝒞.PairwiseDisjoint id := by
      rintro S ⟨q₁, hq₁, rfl⟩ T ⟨q₂, hq₂, rfl⟩ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      apply hne
      dsimp only at hz₁ hz₂ ⊢
      rw [← hcomp_eq (q₁ : ℝ) z hq₁ hz₁, hcomp_eq (q₂ : ℝ) z hq₂ hz₂]
    have h𝒞_meas : ∀ S ∈ 𝒞, MeasurableSet S := by
      rintro S ⟨q, hq, rfl⟩
      obtain ⟨a, b, _, _, _, _, hEq⟩ := hcomp_Ioo (q : ℝ) hq
      dsimp only; rw [hEq]; exact measurableSet_Ioo
    have h𝒞_le : ∀ S ∈ 𝒞, ENNReal.ofReal c * volume S ≤ M S := by
      rintro S ⟨q, hq, rfl⟩
      obtain ⟨a, b, hua, hax, hxb, hbv, hEq⟩ := hcomp_Ioo (q : ℝ) hq
      dsimp only; rw [hEq]; exact hIoo a b hua (hax.trans hxb) hbv
    rw [← h𝒞_union, MeasureTheory.measure_sUnion h𝒞_count h𝒞_disj h𝒞_meas,
      MeasureTheory.measure_sUnion h𝒞_count h𝒞_disj h𝒞_meas, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun ⟨S, hS⟩ => h𝒞_le S hS
  -- Step 2: Extend from open sets to ALL sets by outer regularity of finite Borel measure `M`!
  refine Measure.le_iff'.mpr fun A => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ioo]
  have hreg : M (A ∩ Set.Ioo u v) = ⨅ (W : Set ℝ) (_ : A ∩ Set.Ioo u v ⊆ W) (_ : IsOpen W), M W :=
    (A ∩ Set.Ioo u v).measure_eq_iInf_isOpen M
  refine le_trans (b := M (A ∩ Set.Ioo u v)) ?_ (measure_mono Set.inter_subset_left)
  rw [hreg]
  refine le_iInf fun W => le_iInf fun hAW => le_iInf fun hW => ?_
  have hW' : IsOpen (W ∩ Set.Ioo u v) := hW.inter isOpen_Ioo
  have hAW' : A ∩ Set.Ioo u v ⊆ W ∩ Set.Ioo u v :=
    Set.subset_inter hAW Set.inter_subset_right
  calc ENNReal.ofReal c * volume (A ∩ Set.Ioo u v)
      ≤ ENNReal.ofReal c * volume (W ∩ Set.Ioo u v) := mul_le_mul' le_rfl (measure_mono hAW')
    _ ≤ M (W ∩ Set.Ioo u v) := hopen _ hW' Set.inter_subset_right
    _ ≤ M W := measure_mono Set.inter_subset_left

private lemma continuousAt_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) t) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Core BV / Bounded-Variation Vanishing Lemma (Proposition 1(2) forward engine):
if `M` dominates no `ε · volume.restrict (Ioo u v)` on `[lamMin, lamMax]`, and `ρ₁, ρ₂` share
marginal `M` and satisfy `∑_{ℓ ≤ s} ∫ f^{(ℓ)}(λ) a_ℓ(λ, v) d(ρ₁ - ρ₂) = 0` for all `f ∈ C^∞(ℝ)`,
then EACH level vanishes individually: `∫ h(λ) a_ℓ(λ, v) d(ρ₁ - ρ₂) = 0` for all `ℓ ≤ s` and all
continuous `h : ℝ → ℝ`! -/
lemma vanish_each_level_of_no_lebesgue_dom {lamMin lamMax V : ℝ}
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (_hV : 0 < V)
    {M : Measure ℝ} [IsFiniteMeasure M]
    {ρ₁ ρ₂ : Measure (ℝ × Vec3)}
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hM₁ : ρ₁.map Prod.fst = M) (hM₂ : ρ₂.map Prod.fst = M)
    (hno : ¬ ∃ (u v ε : ℝ), lamMin ≤ u ∧ u < v ∧ v ≤ lamMax ∧ 0 < ε ∧
      ENNReal.ofReal ε • volume.restrict (Set.Ioo u v) ≤ M)
    (s : ℕ) (a : ℕ → ℝ × Vec3 → ℝ) (ha_cont : ∀ ℓ ≤ s, Continuous (a ℓ))
    (hsum0 : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ∑ ℓ ∈ Finset.range (s + 1),
        ((∫ x, iteratedDeriv ℓ f x.1 * a ℓ x ∂ρ₁) - (∫ x, iteratedDeriv ℓ f x.1 * a ℓ x ∂ρ₂)) = 0) :
    ∀ ℓ ≤ s, ∀ h : ℝ → ℝ, Continuous h →
      (∫ x, h x.1 * a ℓ x ∂ρ₁) = (∫ x, h x.1 * a ℓ x ∂ρ₂) := by
  have : IsFiniteMeasure ρ₁ := hρ₁.isFinite
  have : IsFiniteMeasure ρ₂ := hρ₂.isFinite
  -- Uniform bounds `|a ℓ x| ≤ C_a ℓ` on `K`
  let K : Set (ℝ × Vec3) := Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 V)
  have hCa_ex : ∀ ℓ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (ℓ ≤ s → ∀ x ∈ K, |a ℓ x| ≤ C) := by
    intro ℓ
    by_cases hℓ : ℓ ≤ s
    · obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (ha_cont ℓ hℓ).continuousOn
      exact ⟨max C0 0, le_max_right _ _, fun _ x hx => (hC0 x hx).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hℓ⟩
  choose Ca hCa_nn hCa_le using hCa_ex
  -- Helper: `μ_ℓ h = 0` for all smooth `h` implies `μ_ℓ h = 0` for all continuous `h`!
  have hsmooth_to_cont : ∀ ℓ ≤ s,
      (∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g →
        (∫ x, g x.1 * a ℓ x ∂ρ₁) = (∫ x, g x.1 * a ℓ x ∂ρ₂)) →
      ∀ h : ℝ → ℝ, Continuous h →
        (∫ x, h x.1 * a ℓ x ∂ρ₁) = (∫ x, h x.1 * a ℓ x ∂ρ₂) := by
    intro ℓ hℓ hsm h hh
    let I : Set ℝ := Set.Icc lamMin lamMax
    have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    let fI : C(I, ℝ) := ⟨fun x => h x.1, hh.comp continuous_subtype_val⟩
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    let B : ℝ := Ca ℓ * ((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal) + 1
    have hB : 0 < B := by
      have := hCa_nn ℓ; have := ENNReal.toReal_nonneg (a := ρ₁ Set.univ)
      have := ENNReal.toReal_nonneg (a := ρ₂ Set.univ); positivity
    obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap lamMin lamMax fI (ε / B) (by positivity)
    have hP_bnd : ∀ t ∈ Set.Icc lamMin lamMax, |h t - P.eval t| ≤ ε / B := by
      intro t ht
      have h1 := ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc lamMin lamMax) - fI) ⟨t, ht⟩
      have h2 : |P.eval t - h t| < ε / B := by
        simpa [Real.norm_eq_abs, fI] using lt_of_le_of_lt h1 hP
      rw [abs_sub_comm]; exact h2.le
    have hint_c : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        ∀ (u : ℝ → ℝ), Continuous u → Integrable (fun x => u x.1 * a ℓ x) ρ := by
      intro ρ hρ u hu
      have : IsFiniteMeasure ρ := hρ.isFinite
      have hcont : Continuous (fun x : ℝ × Vec3 => u x.1 * a ℓ x) :=
        (hu.comp continuous_fst).mul (ha_cont ℓ hℓ)
      obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
      refine Integrable.mono' (integrable_const M0) hcont.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
      exact hM0 x (by simpa [K] using hx)
    have hdiff : (∫ x, h x.1 * a ℓ x ∂ρ₁) - (∫ x, h x.1 * a ℓ x ∂ρ₂) =
        (∫ x, (h x.1 - P.eval x.1) * a ℓ x ∂ρ₁) - (∫ x, (h x.1 - P.eval x.1) * a ℓ x ∂ρ₂) := by
      have hPeq := hsm (fun t => P.eval t) (contDiff_poly_eval P)
      have hsub1 : ∫ x, (h x.1 - P.eval x.1) * a ℓ x ∂ρ₁ =
          (∫ x, h x.1 * a ℓ x ∂ρ₁) - (∫ x, P.eval x.1 * a ℓ x ∂ρ₁) := by
        rw [← integral_sub (hint_c ρ₁ hρ₁ h hh) (hint_c ρ₁ hρ₁ _ P.continuous)]
        refine integral_congr_ae (ae_of_all _ fun x => by ring)
      have hsub2 : ∫ x, (h x.1 - P.eval x.1) * a ℓ x ∂ρ₂ =
          (∫ x, h x.1 * a ℓ x ∂ρ₂) - (∫ x, P.eval x.1 * a ℓ x ∂ρ₂) := by
        rw [← integral_sub (hint_c ρ₂ hρ₂ h hh) (hint_c ρ₂ hρ₂ _ P.continuous)]
        refine integral_congr_ae (ae_of_all _ fun x => by ring)
      rw [hsub1, hsub2, hPeq]; ring
    rw [hdiff]
    have hside : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        |∫ x, (h x.1 - P.eval x.1) * a ℓ x ∂ρ| ≤ (ε / B) * Ca ℓ * (ρ Set.univ).toReal := by
      intro ρ hρ
      have : IsFiniteMeasure ρ := hρ.isFinite
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle_ae : ∀ᵐ x ∂ρ, ‖(h x.1 - P.eval x.1) * a ℓ x‖ ≤ (ε / B) * Ca ℓ := by
        filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
        have hxK : x ∈ K := by simpa [K] using hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hP_bnd x.1 hxK.1) (hCa_le ℓ hℓ x hxK) (abs_nonneg _) (by positivity)
      calc ∫ x, ‖(h x.1 - P.eval x.1) * a ℓ x‖ ∂ρ
          ≤ ∫ _x, ((ε / B) * Ca ℓ) ∂ρ :=
            integral_mono_ae (hint_c ρ hρ _ (hh.sub P.continuous)).norm (integrable_const _) hle_ae
        _ = (ε / B) * Ca ℓ * (ρ Set.univ).toReal := by
            rw [integral_const, smul_eq_mul, mul_comm]; rfl
    calc |(∫ x, (h x.1 - P.eval x.1) * a ℓ x ∂ρ₁) - ∫ x, (h x.1 - P.eval x.1) * a ℓ x ∂ρ₂|
        ≤ |∫ x, (h x.1 - P.eval x.1) * a ℓ x ∂ρ₁| + |∫ x, (h x.1 - P.eval x.1) * a ℓ x ∂ρ₂| := abs_sub _ _
      _ ≤ (ε / B) * Ca ℓ * (ρ₁ Set.univ).toReal + (ε / B) * Ca ℓ * (ρ₂ Set.univ).toReal :=
          add_le_add (hside ρ₁ hρ₁) (hside ρ₂ hρ₂)
      _ ≤ (ε / B) * B := by
          have : 0 ≤ ε / B := by positivity
          nlinarith
      _ = ε := div_mul_cancel₀ ε hB.ne'
  -- Prove by contradiction: if some level is nonzero, pick the LARGEST `r ≤ s` that is nonzero!
  classical
  by_contra hnot
  push Not at hnot
  let bad : Finset ℕ := (Finset.range (s + 1)).filter fun ℓ =>
    ∃ h : ℝ → ℝ, Continuous h ∧ (∫ x, h x.1 * a ℓ x ∂ρ₁) ≠ (∫ x, h x.1 * a ℓ x ∂ρ₂)
  have hbad_ne : bad.Nonempty := by
    obtain ⟨ℓ, hℓs, h, hh, hne⟩ := hnot
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨h, hh, hne⟩⟩⟩
  let r : ℕ := bad.max' hbad_ne
  have hr_mem : r ∈ bad := Finset.max'_mem bad hbad_ne
  have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
  have hr_bad : ∃ h : ℝ → ℝ, Continuous h ∧ (∫ x, h x.1 * a r x ∂ρ₁) ≠ (∫ x, h x.1 * a r x ∂ρ₂) :=
    (Finset.mem_filter.mp hr_mem).2
  have habove : ∀ ℓ, r < ℓ → ℓ ≤ s → ∀ h : ℝ → ℝ, Continuous h →
      (∫ x, h x.1 * a ℓ x ∂ρ₁) = (∫ x, h x.1 * a ℓ x ∂ρ₂) := by
    intro ℓ hrl hℓs h hh
    by_contra hne
    have hmem : ℓ ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨h, hh, hne⟩⟩
    have hle : ℓ ≤ r := Finset.le_max' bad ℓ hmem
    omega
  -- Truncated sum vanishes for all smooth `f`: `∑ ℓ ∈ range (r + 1), μ_ℓ(f^(ℓ)) = 0`!
  have hsum_r : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ∑ ℓ ∈ Finset.range (r + 1),
        ((∫ x, iteratedDeriv ℓ f x.1 * a ℓ x ∂ρ₁) - (∫ x, iteratedDeriv ℓ f x.1 * a ℓ x ∂ρ₂)) = 0 := by
    intro f hf
    have hfull := hsum0 f hf
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrs)) (fun ℓ hℓ hnot_r => by
      have hℓs : ℓ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      have hrl : r < ℓ := by rw [Finset.mem_range] at hnot_r; omega
      rw [habove ℓ hrl hℓs _ (contDiff_iteratedDeriv_top hf ℓ).continuous, sub_self])] at hfull
    exact hfull
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · obtain ⟨h, hh, hne⟩ := hr_bad
    apply hne
    rw [hr0] at hrs hsum_r ⊢
    refine hsmooth_to_cont 0 hrs (fun g hg => ?_) h hh
    have h0 := hsum_r g hg
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero] at h0
    exact sub_eq_zero.mp h0
  · set r' := r - 1
    have hr_succ : r = r' + 1 := by omega
    -- Define the BV/tail kernel `H(t)` on `ℝ` (Eq. (8))!
    let ker : ℕ → ℝ → ℝ → ℝ := fun ℓ t y =>
      if t ≤ y then (y - t) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ) else 0
    let H : ℝ → ℝ := fun t =>
      - ∑ ℓ ∈ Finset.range r,
          ((∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₁) - (∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₂))
    -- Step A: Fubini identity `μ_r g = ∫ t in Icc lamMin lamMax, g t * H t` for all smooth `g`!
    have hfub : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g →
        (∫ x, g x.1 * a r x ∂ρ₁) - (∫ x, g x.1 * a r x ∂ρ₂) =
        ∫ t in Set.Icc lamMin lamMax, g t * H t := by
      intro g hg
      have h0 := hsum_r (iterPrim lamMin r g) (contDiff_iterPrim lamMin r hg)
      rw [Finset.sum_range_succ, iteratedDeriv_iterPrim lamMin le_rfl hg, Nat.sub_self] at h0
      simp only [iterPrim] at h0
      have hmu_r : (∫ x, g x.1 * a r x ∂ρ₁) - (∫ x, g x.1 * a r x ∂ρ₂) =
          - ∑ ℓ ∈ Finset.range r,
              ((∫ x, iterPrim lamMin (r - ℓ) g x.1 * a ℓ x ∂ρ₁) -
               (∫ x, iterPrim lamMin (r - ℓ) g x.1 * a ℓ x ∂ρ₂)) := by
        have hrew : ∀ ℓ ∈ Finset.range r,
            iteratedDeriv ℓ (iterPrim lamMin r g) = iterPrim lamMin (r - ℓ) g := fun ℓ hℓ =>
          iteratedDeriv_iterPrim lamMin (by have := Finset.mem_range.mp hℓ; omega) hg
        have hsum_eq : ∑ ℓ ∈ Finset.range r,
            ((∫ x, iteratedDeriv ℓ (iterPrim lamMin r g) x.1 * a ℓ x ∂ρ₁) -
             (∫ x, iteratedDeriv ℓ (iterPrim lamMin r g) x.1 * a ℓ x ∂ρ₂)) =
            ∑ ℓ ∈ Finset.range r,
              ((∫ x, iterPrim lamMin (r - ℓ) g x.1 * a ℓ x ∂ρ₁) -
               (∫ x, iterPrim lamMin (r - ℓ) g x.1 * a ℓ x ∂ρ₂)) :=
          Finset.sum_congr rfl fun ℓ hℓ => by rw [hrew ℓ hℓ]
        rw [hsum_eq] at h0
        linarith
      rw [hmu_r]
      -- Swap `∫_x` and `∫_{t ∈ Icc lamMin lamMax}` for each `ℓ < r` and `ρ ∈ {ρ₁, ρ₂}`!
      set μI : Measure ℝ := volume.restrict (Set.Icc lamMin lamMax)
      have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
      have hswap_one : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
          ∀ ℓ ∈ Finset.range r,
            (∫ x, iterPrim lamMin (r - ℓ) g x.1 * a ℓ x ∂ρ) =
            ∫ t, g t * (∫ x, ker ℓ t x.1 * a ℓ x ∂ρ) ∂μI := by
        intro ρ hρ ℓ hℓ
        have : IsFiniteMeasure ρ := hρ.isFinite
        have hℓr : ℓ < r := Finset.mem_range.mp hℓ
        have hℓs : ℓ ≤ s := by omega
        -- On `x ∈ K` (`lamMin ≤ x.1 ≤ lamMax`), `iterPrim = ∫ t in Icc lamMin lamMax, ker ℓ t x.1 * g t`!
        have hpt : ∀ᵐ x ∂ρ, iterPrim lamMin (r - ℓ) g x.1 * a ℓ x =
            ∫ t, (g t * (ker ℓ t x.1 * a ℓ x)) ∂μI := by
          filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
          have hxK : x ∈ K := by simpa [K] using hx
          rw [iterPrim_eq_cauchy lamMin (by omega) hg x.1, intervalIntegral.integral_of_le hxK.1.1,
            ← integral_mul_const]
          have hIoc_eq : (∫ t in Set.Ioc lamMin x.1,
              ((x.1 - t) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ)) * g t * a ℓ x) =
              ∫ t in Set.Icc lamMin lamMax, g t * (ker ℓ t x.1 * a ℓ x) := by
            have hind_eq : Set.Ioc lamMin x.1 = Set.Ioc lamMin x.1 ∩ Set.Icc lamMin lamMax :=
              Set.Subset.antisymm (Set.subset_inter Set.Subset.rfl
                (fun t ht => ⟨ht.1.le, ht.2.trans hxK.1.2⟩)) Set.inter_subset_left
            rw [hind_eq, ← Measure.restrict_restrict measurableSet_Ioc,
              ← integral_indicator measurableSet_Ioc]
            refine integral_congr_ae ?_
            have hne_a : ∀ᵐ t ∂μI, t ≠ lamMin := by
              rw [ae_iff]; simp [μI]
            filter_upwards [ae_restrict_mem measurableSet_Icc, hne_a] with t ht hta
            by_cases htx : t ≤ x.1
            · have hmem : t ∈ Set.Ioc lamMin x.1 := ⟨lt_of_le_of_ne ht.1 hta.symm, htx⟩
              simp only [Set.indicator_of_mem hmem, ker, ite_eq_left htx]; ring
            · have hnot : t ∉ Set.Ioc lamMin x.1 := fun h => htx h.2
              simp only [Set.indicator_of_notMem hnot, ker, ite_eq_right htx, zero_mul, mul_zero]
          exact hIoc_eq
        rw [integral_congr_ae hpt]
        -- Joint integrability on `ρ.prod μI`
        have hF_int : Integrable (fun p : (ℝ × Vec3) × ℝ => g p.2 * (ker ℓ p.2 p.1.1 * a ℓ p.1))
            (ρ.prod μI) := by
          have hmeas : Measurable (fun p : (ℝ × Vec3) × ℝ => g p.2 * (ker ℓ p.2 p.1.1 * a ℓ p.1)) := by
            refine (hg.continuous.measurable.comp measurable_snd).mul ?_
            refine (Measurable.ite (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
              ((((measurable_fst.comp measurable_fst).sub measurable_snd).pow_const _).div_const _)
              measurable_const).mul ((ha_cont ℓ hℓs).measurable.comp measurable_fst)
          obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
          let Mtot : ℝ := max Mg 0 * ((lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ)) * Ca ℓ
          refine Integrable.mono' (integrable_const Mtot) hmeas.aestronglyMeasurable ?_
          have hae1 : ∀ᵐ p ∂(ρ.prod μI), p.1 ∈ K :=
            Measure.quasiMeasurePreserving_fst.ae (by filter_upwards [ae_iff.mpr hρ.support_subset] with x hx; simpa [K] using hx)
          have hae2 : ∀ᵐ p ∂(ρ.prod μI), p.2 ∈ Set.Icc lamMin lamMax :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
          filter_upwards [hae1, hae2] with p hp1 hp2
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hg_le : |g p.2| ≤ max Mg 0 := (hMg p.2 hp2).trans (le_max_left _ _)
          have ha_le : |a ℓ p.1| ≤ Ca ℓ := hCa_le ℓ hℓs p.1 hp1
          have hker_le : |ker ℓ p.2 p.1.1| ≤ (lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ) := by
            dsimp only [ker]
            split_ifs with hle
            · rw [abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hle) _) (Nat.cast_nonneg _))]
              exact div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (sub_nonneg.mpr hle) (by linarith [hp1.1.2, hp2.1]) _)
                (Nat.cast_nonneg _)
            · rw [abs_zero]
              exact div_nonneg (pow_nonneg (sub_nonneg.mpr hlam.le) _) (Nat.cast_nonneg _)
          have h1 : |ker ℓ p.2 p.1.1| * |a ℓ p.1| ≤
              ((lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ)) * Ca ℓ :=
            mul_le_mul hker_le ha_le (abs_nonneg _) (div_nonneg (pow_nonneg (sub_nonneg.mpr hlam.le) _) (Nat.cast_nonneg _))
          have h2 := mul_le_mul hg_le h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right _ _)
          linarith
        rw [integral_integral_swap hF_int]
        refine integral_congr_ae (ae_of_all _ fun t => integral_const_mul _ _)
      -- Combine the swapped integrals over `ℓ ∈ range r`
      have hterm_int : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
          ∀ ℓ ∈ Finset.range r,
            Integrable (fun t => g t * (∫ x, ker ℓ t x.1 * a ℓ x ∂ρ)) μI := by
        intro ρ hρ ℓ hℓ
        have : IsFiniteMeasure ρ := hρ.isFinite
        have hℓr : ℓ < r := Finset.mem_range.mp hℓ
        have hℓs : ℓ ≤ s := by omega
        -- Same joint integrability on `ρ.prod μI`, then `Integrable.integral_prod_right`!
        have hF_int : Integrable (fun p : (ℝ × Vec3) × ℝ => g p.2 * (ker ℓ p.2 p.1.1 * a ℓ p.1))
            (ρ.prod μI) := by
          have hmeas : Measurable (fun p : (ℝ × Vec3) × ℝ => g p.2 * (ker ℓ p.2 p.1.1 * a ℓ p.1)) := by
            refine (hg.continuous.measurable.comp measurable_snd).mul ?_
            refine (Measurable.ite (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
              ((((measurable_fst.comp measurable_fst).sub measurable_snd).pow_const _).div_const _)
              measurable_const).mul ((ha_cont ℓ hℓs).measurable.comp measurable_fst)
          obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
          let Mtot : ℝ := max Mg 0 * ((lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ)) * Ca ℓ
          refine Integrable.mono' (integrable_const Mtot) hmeas.aestronglyMeasurable ?_
          have hae1 : ∀ᵐ p ∂(ρ.prod μI), p.1 ∈ K :=
            Measure.quasiMeasurePreserving_fst.ae (by filter_upwards [ae_iff.mpr hρ.support_subset] with x hx; simpa [K] using hx)
          have hae2 : ∀ᵐ p ∂(ρ.prod μI), p.2 ∈ Set.Icc lamMin lamMax :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
          filter_upwards [hae1, hae2] with p hp1 hp2
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hg_le : |g p.2| ≤ max Mg 0 := (hMg p.2 hp2).trans (le_max_left _ _)
          have ha_le : |a ℓ p.1| ≤ Ca ℓ := hCa_le ℓ hℓs p.1 hp1
          have hker_le : |ker ℓ p.2 p.1.1| ≤ (lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ) := by
            dsimp only [ker]
            split_ifs with hle
            · rw [abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hle) _) (Nat.cast_nonneg _))]
              exact div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (sub_nonneg.mpr hle) (by linarith [hp1.1.2, hp2.1]) _)
                (Nat.cast_nonneg _)
            · rw [abs_zero]
              exact div_nonneg (pow_nonneg (sub_nonneg.mpr hlam.le) _) (Nat.cast_nonneg _)
          have h1 : |ker ℓ p.2 p.1.1| * |a ℓ p.1| ≤
              ((lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ)) * Ca ℓ :=
            mul_le_mul hker_le ha_le (abs_nonneg _) (div_nonneg (pow_nonneg (sub_nonneg.mpr hlam.le) _) (Nat.cast_nonneg _))
          have h2 := mul_le_mul hg_le h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right _ _)
          linarith
        have hright := hF_int.integral_prod_right
        exact hright.congr (ae_of_all _ fun t => by dsimp only; exact integral_const_mul _ _)
      have hcomb : ∀ ℓ ∈ Finset.range r,
          (∫ x, iterPrim lamMin (r - ℓ) g x.1 * a ℓ x ∂ρ₁) -
          (∫ x, iterPrim lamMin (r - ℓ) g x.1 * a ℓ x ∂ρ₂) =
          ∫ t, g t * ((∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₁) - (∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₂)) ∂μI := by
        intro ℓ hℓ
        rw [hswap_one ρ₁ hρ₁ ℓ hℓ, hswap_one ρ₂ hρ₂ ℓ hℓ,
          ← integral_sub (hterm_int ρ₁ hρ₁ ℓ hℓ) (hterm_int ρ₂ hρ₂ ℓ hℓ)]
        refine integral_congr_ae (ae_of_all _ fun t => by ring)
      rw [Finset.sum_congr rfl hcomb, ← integral_finsetSum _ (fun ℓ hℓ => by
        have := (hterm_int ρ₁ hρ₁ ℓ hℓ).sub (hterm_int ρ₂ hρ₂ ℓ hℓ)
        exact this.congr (ae_of_all _ fun t => by
          change g t * _ - g t * _ = _; ring)), ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [H]; rw [mul_neg, Finset.mul_sum]
    -- Step B: `H` is continuous outside a countable set!
    have hH_disc_count : { t : ℝ | ¬ ContinuousAt H t }.Countable := by
      -- Every `(ℓ, ρ)` term `t ↦ ∫ x, ker ℓ t x.1 * a ℓ x ∂ρ` is continuous outside a countable set!
      have hterm_count : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
          ∀ ℓ ∈ Finset.range r,
            { t : ℝ | ¬ ContinuousAt (fun t => ∫ x, ker ℓ t x.1 * a ℓ x ∂ρ) t }.Countable := by
        intro ρ hρ ℓ hℓ
        have : IsFiniteMeasure ρ := hρ.isFinite
        have hℓr : ℓ < r := Finset.mem_range.mp hℓ
        have hℓs : ℓ ≤ s := by omega
        by_cases htop : ℓ = r'
        · -- `ℓ = r - 1`: split `a ℓ = max (a ℓ) 0 - max (-a ℓ) 0`; each piece is antitone!
          let fp : ℝ → ℝ := fun t => ∫ x, (if t ≤ x.1 then (1 : ℝ) else 0) * max (a ℓ x) 0 ∂ρ
          let fm : ℝ → ℝ := fun t => ∫ x, (if t ≤ x.1 then (1 : ℝ) else 0) * max (-a ℓ x) 0 ∂ρ
          have hint_pm : ∀ (b : ℝ × Vec3 → ℝ), Continuous b → (∀ x, 0 ≤ b x) →
              ∀ t : ℝ, Integrable (fun x : ℝ × Vec3 => (if t ≤ x.1 then (1 : ℝ) else 0) * b x) ρ := by
            intro b hb _ t
            obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
            refine Integrable.mono' (integrable_const (max Mb 0))
              (((Measurable.ite (measurableSet_le measurable_const measurable_fst)
                measurable_const measurable_const).mul hb.measurable).aestronglyMeasurable) ?_
            filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
            have hxK : x ∈ K := by simpa [K] using hx
            split_ifs
            · rw [one_mul]; exact (hMb x hxK).trans (le_max_left _ _)
            · simp
          have hanti : ∀ (b : ℝ × Vec3 → ℝ), Continuous b → (∀ x, 0 ≤ b x) →
              Antitone (fun t : ℝ => ∫ x, (if t ≤ x.1 then (1 : ℝ) else 0) * b x ∂ρ) := by
            intro b hb hnn t₁ t₂ ht
            refine integral_mono (hint_pm b hb hnn t₂) (hint_pm b hb hnn t₁) fun x => ?_
            by_cases h2 : t₂ ≤ x.1
            · have h1 : t₁ ≤ x.1 := ht.trans h2
              simp [h1, h2]
            · rw [ite_eq_right h2, zero_mul]
              split_ifs
              · simp [hnn x]
              · simp
          have hfp_anti : Antitone fp := hanti (fun x => max (a ℓ x) 0) ((ha_cont ℓ hℓs).max continuous_const) fun _ => le_max_right _ _
          have hfm_anti : Antitone fm := hanti (fun x => max (-a ℓ x) 0) ((ha_cont ℓ hℓs).neg.max continuous_const) fun _ => le_max_right _ _
          have heq : (fun t => ∫ x, ker ℓ t x.1 * a ℓ x ∂ρ) = fun t => fp t - fm t := by
            funext t
            dsimp only [fp, fm]
            rw [← integral_sub
              (hint_pm (fun x => max (a ℓ x) 0) ((ha_cont ℓ hℓs).max continuous_const) (fun _ => le_max_right _ _) t)
              (hint_pm (fun x => max (-a ℓ x) 0) ((ha_cont ℓ hℓs).neg.max continuous_const) (fun _ => le_max_right _ _) t)]
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            dsimp only
            have hpm : max (a ℓ x) 0 - max (-a ℓ x) 0 = a ℓ x := by
              rcases le_total 0 (a ℓ x) with h | h <;> simp [h]
            have hker : ker ℓ t x.1 = if t ≤ x.1 then 1 else 0 := by
              have hsub0 : r - ℓ - 1 = 0 := by omega
              simp [ker, hsub0]
            rw [hker, ← mul_sub, hpm]
          rw [heq]
          refine ((countable_not_continuousAt_antitone hfp_anti).union
            (countable_not_continuousAt_antitone hfm_anti)).mono fun t ht => ?_
          by_contra hnot
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
          exact ht (hnot.1.sub hnot.2)
        · -- `ℓ < r - 1`: `r - ℓ - 1 ≥ 1`, so `t ↦ ker ℓ t x.1` is continuous everywhere!
          have hpos_exp : 1 ≤ r - ℓ - 1 := by omega
          have hcont_all : Continuous (fun t => ∫ x, ker ℓ t x.1 * a ℓ x ∂ρ) := by
            rw [continuous_iff_continuousAt]
            intro t₀
            -- Local domination on `Metric.ball t₀ 1`
            let R0 : ℝ := (|t₀| + 1 + max |lamMin| |lamMax|) ^ (r - ℓ - 1) /
              ((r - ℓ - 1).factorial : ℝ) * Ca ℓ
            refine continuousAt_of_dominated (F := fun t x => ker ℓ t x.1 * a ℓ x)
              (bound := fun _ => R0) (x₀ := t₀) ?_ ?_ (integrable_const R0) ?_
            · filter_upwards with t
              exact ((Measurable.ite (measurableSet_le measurable_const measurable_fst)
                (((measurable_fst.sub measurable_const).pow_const _).div_const _)
                measurable_const).mul (ha_cont ℓ hℓs).measurable).aestronglyMeasurable
            · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
              filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
              have hxK : x ∈ K := by simpa [K] using hx
              rw [Metric.mem_ball, Real.dist_eq] at ht
              have ht_abs : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
              have hx_abs : |x.1| ≤ max |lamMin| |lamMax| := by
                rcases le_total 0 x.1 with h0 | h0
                · rw [abs_of_nonneg h0]
                  exact hxK.1.2.trans ((le_abs_self _).trans (le_max_right _ _))
                · rw [abs_of_nonpos h0]
                  exact (neg_le_neg hxK.1.1).trans ((neg_le_abs _).trans (le_max_left _ _))
              rw [Real.norm_eq_abs, abs_mul]
              have hker_le : |ker ℓ t x.1| ≤ (|t₀| + 1 + max |lamMin| |lamMax|) ^ (r - ℓ - 1) /
                  ((r - ℓ - 1).factorial : ℝ) := by
                dsimp only [ker]
                split_ifs with hle
                · rw [abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hle) _) (Nat.cast_nonneg _))]
                  have hsub_le : x.1 - t ≤ |t₀| + 1 + max |lamMin| |lamMax| := by
                    calc x.1 - t ≤ |x.1| + |t| := by linarith [le_abs_self x.1, neg_le_abs t]
                      _ ≤ max |lamMin| |lamMax| + (|t₀| + 1) := add_le_add hx_abs ht_abs
                      _ = |t₀| + 1 + max |lamMin| |lamMax| := by ring
                  exact div_le_div_of_nonneg_right
                    (pow_le_pow_left₀ (sub_nonneg.mpr hle) hsub_le _) (Nat.cast_nonneg _)
                · rw [abs_zero]
                  have : 0 ≤ |t₀| + 1 + max |lamMin| |lamMax| := by positivity
                  exact div_nonneg (pow_nonneg this _) (Nat.cast_nonneg _)
              exact mul_le_mul hker_le (hCa_le ℓ hℓs x hxK) (abs_nonneg _)
                (div_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _))
            · filter_upwards with x
              have hker_cont : Continuous (fun t : ℝ => ker ℓ t x.1) := by
                have heq : (fun t : ℝ => ker ℓ t x.1) =
                    fun t => (max (x.1 - t) 0) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ) := by
                  funext t
                  dsimp only [ker]
                  by_cases hle : t ≤ x.1
                  · rw [ite_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
                  · rw [ite_eq_right hle, max_eq_right (by linarith), zero_pow (by omega), zero_div]
                rw [heq]
                exact (((continuous_const.sub continuous_id).max continuous_const).pow _).div_const _
              exact (hker_cont.mul continuous_const).continuousAt
          have hemp : { t : ℝ | ¬ ContinuousAt (fun t => ∫ x, ker ℓ t x.1 * a ℓ x ∂ρ) t } = ∅ := by
            ext t; simp [hcont_all.continuousAt]
          rw [hemp]; exact Set.countable_empty
      have hsub : { t : ℝ | ¬ ContinuousAt H t } ⊆
          ⋃ ℓ ∈ Finset.range r,
            ({ t : ℝ | ¬ ContinuousAt (fun t => ∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₁) t } ∪
             { t : ℝ | ¬ ContinuousAt (fun t => ∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₂) t }) := by
        intro t ht
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_not] at hnot
        apply ht
        have hsum_c : ContinuousAt (fun t => ∑ ℓ ∈ Finset.range r,
            ((∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₁) - (∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₂))) t :=
          continuousAt_finset_sum_aux (Finset.range r) (fun ℓ hℓ => (hnot ℓ hℓ).1.sub (hnot ℓ hℓ).2)
        exact hsum_c.neg
      exact ((Finset.range r).countable_toSet.biUnion fun ℓ hℓ =>
        (hterm_count ρ₁ hρ₁ ℓ hℓ).union (hterm_count ρ₂ hρ₂ ℓ hℓ)).mono hsub
    -- Step C: Find an interior continuity point `t₀ ∈ Ioo lamMin lamMax` where `H t₀ ≠ 0`!
    have hex_pt : ∃ t₀ ∈ Set.Ioo lamMin lamMax, ContinuousAt H t₀ ∧ H t₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hae0 : ∀ᵐ t ∂(volume.restrict (Set.Icc lamMin lamMax)), H t = 0 := by
        have hdisc0 : volume { t : ℝ | ¬ ContinuousAt H t } = 0 := hH_disc_count.measure_zero volume
        have hbd0 : volume ({lamMin, lamMax} : Set ℝ) = 0 :=
          (Set.to_countable _).measure_zero volume
        have hae_cont : ∀ᵐ t ∂(volume.restrict (Set.Icc lamMin lamMax)), ContinuousAt H t := by
          rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
          exact measure_mono_null Set.inter_subset_left hdisc0
        have hae_int : ∀ᵐ t ∂(volume.restrict (Set.Icc lamMin lamMax)), t ∈ Set.Ioo lamMin lamMax := by
          have hmem := ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Set.Icc lamMin lamMax))
          have hnot_bd : ∀ᵐ t ∂(volume.restrict (Set.Icc lamMin lamMax)), t ∉ ({lamMin, lamMax} : Set ℝ) := by
            rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
            refine measure_mono_null (fun t ht => ?_) hbd0
            have h1 : t ∈ ({lamMin, lamMax} : Set ℝ) := by
              by_contra hnot; exact ht.1 hnot
            exact h1
          filter_upwards [hmem, hnot_bd] with t ht hnb
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnb
          exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hnb.1), lt_of_le_of_ne ht.2 hnb.2⟩
        filter_upwards [hae_int, hae_cont] with t ht hct
        exact hall t ht hct
      -- Then `μ_r g = 0` for all smooth `g`, hence for all continuous `h`, contradicting `hr_bad`!
      obtain ⟨h, hh, hne⟩ := hr_bad
      apply hne
      refine hsmooth_to_cont r hrs (fun g hg => ?_) h hh
      apply sub_eq_zero.mp
      rw [hfub g hg]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with t ht; simp [ht]
    obtain ⟨t₀, ht₀, hHcont, hHne⟩ := hex_pt
    set δ₁ : ℝ := |H t₀| / 2
    have hδ₁ : 0 < δ₁ := by positivity
    -- Open neighborhood `(u, v) ⊆ (lamMin, lamMax)` around `t₀` where `|H t| ≥ δ₁` with constant sign!
    obtain ⟨ρ_rad, hρ_pos, hball_H⟩ := Metric.continuousAt_iff.mp hHcont δ₁ hδ₁
    let rad : ℝ := min (ρ_rad / 2) (min (t₀ - lamMin) (lamMax - t₀))
    have hrad_pos : 0 < rad := lt_min (by positivity) (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
    let u : ℝ := t₀ - rad
    let v : ℝ := t₀ + rad
    have hu_ge : lamMin ≤ u := by
      have : rad ≤ t₀ - lamMin := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hv_le : v ≤ lamMax := by
      have : rad ≤ lamMax - t₀ := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have huv : u < v := by linarith
    have hH_sign : (∀ t ∈ Set.Ioo u v, δ₁ ≤ H t) ∨ (∀ t ∈ Set.Ioo u v, H t ≤ -δ₁) := by
      have hdist : ∀ t ∈ Set.Ioo u v, |H t - H t₀| < δ₁ := fun t ht => by
        have h1 : dist t t₀ < ρ_rad := by
          rw [Real.dist_eq, abs_lt]
          have : rad ≤ ρ_rad / 2 := min_le_left _ _
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simpa [Real.dist_eq] using hball_H h1
      rcases lt_or_gt_of_ne hHne with hneg | hpos
      · right; intro t ht
        have hd := (abs_lt.mp (hdist t ht)).2
        have habs : |H t₀| = -H t₀ := abs_of_neg hneg
        have hδeq : δ₁ = -H t₀ / 2 := by rw [show δ₁ = |H t₀| / 2 from rfl, habs]
        linarith
      · left; intro t ht
        have hd := (abs_lt.mp (hdist t ht)).1
        have habs : |H t₀| = H t₀ := abs_of_pos hpos
        have hδeq : δ₁ = H t₀ / 2 := by rw [show δ₁ = |H t₀| / 2 from rfl, habs]
        linarith
    -- Step D: Derive `ENNReal.ofReal ε • volume.restrict (Ioo u v) ≤ M`, contradicting `hno`!
    let ε : ℝ := δ₁ / (2 * Ca r + 1)
    have hε_pos : 0 < ε := by have := hCa_nn r; positivity
    apply hno
    refine ⟨u, v, ε, hu_ge, huv, hv_le, hε_pos, ?_⟩
    refine measure_le_of_le_Ioo huv hε_pos fun a' b' hua hab hbv => ?_
    rw [Real.volume_Ioo, ← ENNReal.ofReal_mul hε_pos.le]
    have hM_fin : M (Set.Ioo a' b') ≠ ⊤ := measure_ne_top M _
    rw [← ENNReal.ofReal_toReal hM_fin]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Use smooth bumps `b_n` inside `(a', b')` approaching `1_{(a', b')}` from below!
    have hlim : ∀ η : ℝ, 0 < η → η < (b' - a') / 2 →
        ε * (b' - a' - 2 * η) ≤ (M (Set.Ioo a' b')).toReal := by
      intro η hη hη_lt
      let mid : ℝ := (a' + b') / 2
      let rOut : ℝ := (b' - a') / 2
      let rIn : ℝ := (b' - a') / 2 - η
      let bump : ContDiffBump mid := ⟨rIn, rOut, by dsimp only [rIn]; linarith, by dsimp only [rIn, rOut]; linarith⟩
      let g : ℝ → ℝ := bump
      have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := bump.contDiff
      have hg_nn : ∀ t, 0 ≤ g t := fun _ => bump.nonneg
      have hg_le1 : ∀ t, g t ≤ 1 := fun _ => bump.le_one
      have hg_out : ∀ t, t ∉ Set.Ioo a' b' → g t = 0 := by
        intro t ht
        apply bump.zero_of_le_dist
        rw [Real.dist_eq]
        by_contra hlt
        push Not at hlt
        have habs := abs_lt.mp hlt
        dsimp only [bump, mid, rOut] at habs
        exact ht ⟨by linarith [habs.1], by linarith [habs.2]⟩
      have hg_one : ∀ t ∈ Set.Icc (a' + η) (b' - η), g t = 1 := fun t ht =>
        bump.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          dsimp only [bump, mid, rIn]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      -- Upper bound: `|μ_r g| ≤ (2 * Ca r) * (M (Ioo a' b')).toReal`
      have hup : |(∫ x, g x.1 * a r x ∂ρ₁) - (∫ x, g x.1 * a r x ∂ρ₂)| ≤
          2 * Ca r * (M (Set.Ioo a' b')).toReal := by
        have hside : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
            ρ.map Prod.fst = M →
            |∫ x, g x.1 * a r x ∂ρ| ≤ Ca r * (M (Set.Ioo a' b')).toReal := by
          intro ρ hρ hMρ
          have : IsFiniteMeasure ρ := hρ.isFinite
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hle_ae : ∀ᵐ x ∂ρ, ‖g x.1 * a r x‖ ≤ Ca r * (Set.Ioo a' b').indicator (fun _ => (1 : ℝ)) x.1 := by
            filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
            have hxK : x ∈ K := by simpa [K] using hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn x.1)]
            by_cases hmem : x.1 ∈ Set.Ioo a' b'
            · rw [Set.indicator_of_mem hmem, mul_one]
              calc g x.1 * |a r x| ≤ 1 * Ca r :=
                    mul_le_mul (hg_le1 x.1) (hCa_le r hrs x hxK) (abs_nonneg _) zero_le_one
                _ = Ca r := one_mul _
            · rw [Set.indicator_of_notMem hmem, mul_zero, hg_out x.1 hmem, zero_mul]
          have hint_rhs : Integrable (fun x : ℝ × Vec3 =>
              Ca r * (Set.Ioo a' b').indicator (fun _ => (1 : ℝ)) x.1) ρ :=
            ((integrable_const (1 : ℝ)).indicator (measurable_fst measurableSet_Ioo)).const_mul (Ca r)
          have hint_lhs : Integrable (fun x : ℝ × Vec3 => ‖g x.1 * a r x‖) ρ := by
            have hcont : Continuous (fun x : ℝ × Vec3 => g x.1 * a r x) :=
              (hg_sm.continuous.comp continuous_fst).mul (ha_cont r hrs)
            obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
            refine (Integrable.mono' (integrable_const M0) hcont.aestronglyMeasurable ?_).norm
            filter_upwards [ae_iff.mpr hρ.support_subset] with x hx; exact hM0 x (by simpa [K] using hx)
          calc ∫ x, ‖g x.1 * a r x‖ ∂ρ
              ≤ ∫ x, Ca r * (Set.Ioo a' b').indicator (fun _ => (1 : ℝ)) x.1 ∂ρ :=
                integral_mono_ae hint_lhs hint_rhs hle_ae
            _ = Ca r * ∫ x, (Set.Ioo a' b').indicator (fun _ => (1 : ℝ)) x.1 ∂ρ := integral_const_mul _ _
            _ = Ca r * ∫ t, (Set.Ioo a' b').indicator (fun _ => (1 : ℝ)) t ∂M := by
                rw [← hMρ, integral_map (f := (Set.Ioo a' b').indicator (fun _ => (1 : ℝ)))
                  measurable_fst.aemeasurable
                  ((measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable)]
            _ = Ca r * (M (Set.Ioo a' b')).toReal := by
                change Ca r * ∫ t, (Set.Ioo a' b').indicator 1 t ∂M = _
                rw [integral_indicator_one measurableSet_Ioo]; rfl
        exact (abs_sub _ _).trans (by linarith [hside ρ₁ hρ₁ hM₁, hside ρ₂ hρ₂ hM₂])
      -- Lower bound: `δ₁ * (b' - a' - 2 * η) ≤ |∫ t in Icc lamMin lamMax, g t * H t|`
      have hlo : δ₁ * (b' - a' - 2 * η) ≤ |∫ t in Set.Icc lamMin lamMax, g t * H t| := by
        have hIcc_sub : Set.Icc (a' + η) (b' - η) ⊆ Set.Icc lamMin lamMax := fun t ht =>
          ⟨by linarith [hua, hu_ge, ht.1], by linarith [hbv, hv_le, ht.2]⟩
        have hgH_int : IntegrableOn (fun t => g t * H t) (Set.Icc lamMin lamMax) volume := by
          -- Bounded measurable on `Icc lamMin lamMax`
          have hmeas_H : Measurable H := by
            refine (Finset.measurable_sum _ fun ℓ hℓ => ?_).neg
            have hℓr : ℓ < r := Finset.mem_range.mp hℓ
            have hℓs : ℓ ≤ s := by omega
            have hmeas_one : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
                Measurable (fun t : ℝ => ∫ x, ker ℓ t x.1 * a ℓ x ∂ρ) := by
              intro ρ hρ
              have : IsFiniteMeasure ρ := hρ.isFinite
              have h2 : StronglyMeasurable (Function.uncurry fun (t : ℝ) (x : ℝ × Vec3) =>
                  ker ℓ t x.1 * a ℓ x) :=
                ((Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
                  ((((measurable_fst.comp measurable_snd).sub measurable_fst).pow_const _).div_const _)
                  measurable_const).mul ((ha_cont ℓ hℓs).measurable.comp measurable_snd)).stronglyMeasurable
              exact h2.integral_prod_right.measurable
            exact (hmeas_one ρ₁ hρ₁).sub (hmeas_one ρ₂ hρ₂)
          have hHbnd : ∃ MH : ℝ, ∀ t ∈ Set.Icc lamMin lamMax, |H t| ≤ MH := by
            let MH : ℝ := ∑ ℓ ∈ Finset.range r,
              ((lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ)) * Ca ℓ *
                ((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal)
            refine ⟨MH, fun t ht => ?_⟩
            dsimp only [H]
            rw [abs_neg]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
            have hℓs : ℓ ≤ s := by have := Finset.mem_range.mp hℓ; omega
            have hside : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
                |∫ x, ker ℓ t x.1 * a ℓ x ∂ρ| ≤
                  ((lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ)) * Ca ℓ * (ρ Set.univ).toReal := by
              intro ρ hρ
              have : IsFiniteMeasure ρ := hρ.isFinite
              rw [← Real.norm_eq_abs]
              refine (norm_integral_le_integral_norm _).trans ?_
              have hle_ae : ∀ᵐ x ∂ρ, ‖ker ℓ t x.1 * a ℓ x‖ ≤
                  ((lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ)) * Ca ℓ := by
                filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
                have hxK : x ∈ K := by simpa [K] using hx
                rw [Real.norm_eq_abs, abs_mul]
                have hk_le : |ker ℓ t x.1| ≤ (lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ) := by
                  dsimp only [ker]
                  split_ifs with hle
                  · rw [abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hle) _) (Nat.cast_nonneg _))]
                    exact div_le_div_of_nonneg_right
                      (pow_le_pow_left₀ (sub_nonneg.mpr hle) (by linarith [hxK.1.2, ht.1]) _)
                      (Nat.cast_nonneg _)
                  · rw [abs_zero]; exact div_nonneg (pow_nonneg (sub_nonneg.mpr hlam.le) _) (Nat.cast_nonneg _)
                exact mul_le_mul hk_le (hCa_le ℓ hℓs x hxK) (abs_nonneg _)
                  (div_nonneg (pow_nonneg (sub_nonneg.mpr hlam.le) _) (Nat.cast_nonneg _))
              calc ∫ x, ‖ker ℓ t x.1 * a ℓ x‖ ∂ρ
                  ≤ ∫ _x, (((lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ)) * Ca ℓ) ∂ρ := by
                    by_cases hi : Integrable (fun x => ‖ker ℓ t x.1 * a ℓ x‖) ρ
                    · exact integral_mono_ae hi (integrable_const _) hle_ae
                    · rw [integral_undef hi]
                      exact integral_nonneg fun _ => mul_nonneg
                        (div_nonneg (pow_nonneg (sub_nonneg.mpr hlam.le) _) (Nat.cast_nonneg _)) (hCa_nn ℓ)
                _ = ((lamMax - lamMin) ^ (r - ℓ - 1) / ((r - ℓ - 1).factorial : ℝ)) * Ca ℓ * (ρ Set.univ).toReal := by
                    rw [integral_const, smul_eq_mul, mul_comm]; rfl
            calc |(∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₁) - ∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₂|
                ≤ |∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₁| + |∫ x, ker ℓ t x.1 * a ℓ x ∂ρ₂| := abs_sub _ _
              _ ≤ _ := by linarith [hside ρ₁ hρ₁, hside ρ₂ hρ₂]
          obtain ⟨MH, hMH⟩ := hHbnd
          refine Integrable.mono' (integrableOn_const (C := max MH 0) (hs := by simp))
            ((hg_sm.continuous.measurable.mul hmeas_H).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn t)]
          calc g t * |H t| ≤ 1 * max MH 0 :=
                mul_le_mul (hg_le1 t) ((hMH t ht).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one
            _ = max MH 0 := one_mul _
        have hind_int : IntegrableOn (fun t => δ₁ * (Set.Icc (a' + η) (b' - η)).indicator (fun _ => (1 : ℝ)) t)
            (Set.Icc lamMin lamMax) volume :=
          ((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).indicator measurableSet_Icc).const_mul δ₁
        have hind_val : ∫ t in Set.Icc lamMin lamMax,
            δ₁ * (Set.Icc (a' + η) (b' - η)).indicator (fun _ => (1 : ℝ)) t = δ₁ * (b' - a' - 2 * η) := by
          rw [integral_const_mul, setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_right.mpr hIcc_sub, setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Icc_of_le (by linarith)]
          ring
        rcases hH_sign with hpos | hneg
        · refine (le_trans ?_ (le_abs_self _))
          rw [← hind_val]
          refine setIntegral_mono_on hind_int hgH_int measurableSet_Icc fun t _ => ?_
          by_cases hmem : t ∈ Set.Icc (a' + η) (b' - η)
          · rw [Set.indicator_of_mem hmem, mul_one, hg_one t hmem, one_mul]
            exact hpos t ⟨by linarith [hua, hmem.1], by linarith [hbv, hmem.2]⟩
          · rw [Set.indicator_of_notMem hmem, mul_zero]
            by_cases hab_m : t ∈ Set.Ioo a' b'
            · exact mul_nonneg (hg_nn t) (hδ₁.le.trans (hpos t ⟨hua.trans_lt hab_m.1, hab_m.2.trans_le hbv⟩))
            · rw [hg_out t hab_m, zero_mul]
        · refine (le_trans ?_ (neg_le_abs _))
          rw [← integral_neg, ← hind_val]
          refine setIntegral_mono_on hind_int hgH_int.neg measurableSet_Icc fun t _ => ?_
          by_cases hmem : t ∈ Set.Icc (a' + η) (b' - η)
          · rw [Set.indicator_of_mem hmem, mul_one, hg_one t hmem, one_mul]
            have := hneg t ⟨by linarith [hua, hmem.1], by linarith [hbv, hmem.2]⟩
            linarith
          · rw [Set.indicator_of_notMem hmem, mul_zero]
            by_cases hab_m : t ∈ Set.Ioo a' b'
            · have := hneg t ⟨hua.trans_lt hab_m.1, hab_m.2.trans_le hbv⟩
              have : 0 ≤ -H t := by linarith
              have : 0 ≤ g t * (-H t) := mul_nonneg (hg_nn t) this
              linarith
            · rw [hg_out t hab_m, zero_mul, neg_zero]
      rw [← hfub g hg_sm] at hlo
      have hstep : δ₁ * (b' - a' - 2 * η) ≤ (2 * Ca r + 1) * (M (Set.Ioo a' b')).toReal := by
        have hMnn : 0 ≤ (M (Set.Ioo a' b')).toReal := ENNReal.toReal_nonneg
        linarith
      have hden_pos : 0 < 2 * Ca r + 1 := by have := hCa_nn r; positivity
      calc ε * (b' - a' - 2 * η) = (δ₁ * (b' - a' - 2 * η)) / (2 * Ca r + 1) := by
            dsimp only [ε]; ring
        _ ≤ ((2 * Ca r + 1) * (M (Set.Ioo a' b')).toReal) / (2 * Ca r + 1) :=
            div_le_div_of_nonneg_right hstep hden_pos.le
        _ = (M (Set.Ioo a' b')).toReal := mul_div_cancel_left₀ _ hden_pos.ne'
    -- Take `η → 0+` in `ε * (b' - a' - 2 * η) ≤ (M (Set.Ioo a' b')).toReal`!
    by_contra hlt
    push Not at hlt
    let η : ℝ := min ((b' - a') / 4) ((ε * (b' - a') - (M (Set.Ioo a' b')).toReal) / (4 * ε))
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos (by linarith) (by positivity))
    have hη_lt : η < (b' - a') / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hlim η hη_pos hη_lt
    have h2 : η ≤ (ε * (b' - a') - (M (Set.Ioo a' b')).toReal) / (4 * ε) := min_le_right _ _
    have h3 : 4 * ε * η ≤ ε * (b' - a') - (M (Set.Ioo a' b')).toReal := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * ε by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith [mul_pos hε_pos hη_pos]

/-! ## 4. Proposition 1(2) Forward Direction: Injectivity on the Fixed-Marginal Fiber -/

lemma prop1_part2_forward (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ)
    (lamMin lamMax V U : ℝ) (M : Measure ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hMclock : SmoothDegreeOneLift Mclock)
    (hMfin : IsFiniteMeasure M)
    (hno : ¬ ∃ (u v ε : ℝ), lamMin ≤ u ∧ u < v ∧ v ≤ lamMax ∧ 0 < ε ∧
      ENNReal.ofReal ε • volume.restrict (Set.Ioo u v) ≤ M)
    (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ)
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hM₁ : ρ₁.map Prod.fst = M) (hM₂ : ρ₂.map Prod.fst = M)
    (hB₁ : AdditivePeriodicBg Mclock 0 U B₁)
    (hB₂ : AdditivePeriodicBg Mclock 0 U B₂)
    (hspec : ∀ᵐ p ∂(baseObsMeasure 0 U),
      recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) :
    ρ₁ = ρ₂ := by
  have : IsFiniteMeasure ρ₁ := hρ₁.isFinite
  have : IsFiniteMeasure ρ₂ := hρ₂.isFinite
  -- Step 1: Every `(p, q', ℓ)` level vanishes against every continuous `h : ℝ → ℝ`!
  have hlevel_zero : ∀ (p q' ℓ : ℕ) (h : ℝ → ℝ), Continuous h →
      ∫ x, (h x.1 : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ₁ =
      ∫ x, (h x.1 : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q') ∂ρ₂ := by
    intro p q' ℓ h hh
    by_cases hℓ : ℓ ≤ p + q'
    · -- Apply `vanish_each_level_of_no_lebesgue_dom` to real and imaginary parts of `𝒟_{p, q'}`!
      let aRe : ℕ → ℝ × Vec3 → ℝ := fun j x =>
        (j.factorial : ℝ)⁻¹ * x.1 ^ j * (v0PowCoeff cfg 1 x.2 j (p, q')).re
      let aIm : ℕ → ℝ × Vec3 → ℝ := fun j x =>
        (j.factorial : ℝ)⁻¹ * x.1 ^ j * (v0PowCoeff cfg 1 x.2 j (p, q')).im
      have haRe_cont : ∀ j ≤ p + q', Continuous (aRe j) := fun j _ =>
        (continuous_const.mul (continuous_fst.pow j)).mul
          (Complex.continuous_re.comp ((v0PowCoeff_continuous cfg 1 j (p, q')).comp continuous_snd))
      have haIm_cont : ∀ j ≤ p + q', Continuous (aIm j) := fun j _ =>
        (continuous_const.mul (continuous_fst.pow j)).mul
          (Complex.continuous_im.comp ((v0PowCoeff_continuous cfg 1 j (p, q')).comp continuous_snd))
      have hsplit_re_im : ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
          (∑ j ∈ Finset.range (p + q' + 1),
            ((∫ x, iteratedDeriv j f x.1 * aRe j x ∂ρ₁) - (∫ x, iteratedDeriv j f x.1 * aRe j x ∂ρ₂)) = 0) ∧
          (∑ j ∈ Finset.range (p + q' + 1),
            ((∫ x, iteratedDeriv j f x.1 * aIm j x ∂ρ₁) - (∫ x, iteratedDeriv j f x.1 * aIm j x ∂ρ₂)) = 0) := by
        intro f hf
        have hD0 := deficitFunc_eq_zero_of_spec hlamMin hlam hV hU hMclock hρ₁ hρ₂ hB₁ hB₂ hspec p q' hf
        have hint_c : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
            ∀ j : ℕ, Integrable (fun x : ℝ × Vec3 =>
              ((x.1 ^ j * iteratedDeriv j f x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 j (p, q')) ρ := by
          intro ρ hρ j
          have : IsFiniteMeasure ρ := hρ.isFinite
          have hcont : Continuous (fun x : ℝ × Vec3 =>
              ((x.1 ^ j * iteratedDeriv j f x.1 : ℝ) : ℂ) * v0PowCoeff cfg 1 x.2 j (p, q')) :=
            (Complex.continuous_ofReal.comp ((continuous_fst.pow j).mul
              ((contDiff_iteratedDeriv_top hf j).continuous.comp continuous_fst))).mul
              ((v0PowCoeff_continuous cfg 1 j (p, q')).comp continuous_snd)
          obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
            hcont.continuousOn
          refine Integrable.mono' (integrable_const M0) hcont.aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hρ.support_subset] with x hx; exact hM0 x (by simpa using hx)
        have hre := congr_arg Complex.re hD0
        have him := congr_arg Complex.im hD0
        have hfac_re : ∀ j : ℕ, (((j.factorial : ℝ)⁻¹ : ℂ)).re = (j.factorial : ℝ)⁻¹ := fun j => by
          rw [← Complex.ofReal_inv, Complex.ofReal_re]
        have hfac_im : ∀ j : ℕ, (((j.factorial : ℝ)⁻¹ : ℂ)).im = 0 := fun j => by
          rw [← Complex.ofReal_inv, Complex.ofReal_im]
        simp only [deficitFunc, Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum,
          Complex.mul_re, Complex.mul_im, hfac_re, hfac_im, zero_mul, sub_zero, add_zero,
          Complex.sub_re, Complex.sub_im] at hre him
        constructor
        · rw [← hre]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
            ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint_c ρ₁ hρ₁ j),
            ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint_c ρ₂ hρ₂ j),
            mul_sub, ← integral_const_mul, ← integral_const_mul]
          congr 1 <;> refine integral_congr_ae (ae_of_all _ fun x => ?_) <;>
            (simp only [aRe, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]; ring)
        · rw [← him]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
            ← ContinuousLinearMap.integral_comp_comm Complex.imCLM (hint_c ρ₁ hρ₁ j),
            ← ContinuousLinearMap.integral_comp_comm Complex.imCLM (hint_c ρ₂ hρ₂ j),
            mul_sub, ← integral_const_mul, ← integral_const_mul]
          congr 1 <;> refine integral_congr_ae (ae_of_all _ fun x => ?_) <;>
            (simp only [aIm, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero]; ring)
      have hRe0 := vanish_each_level_of_no_lebesgue_dom hlamMin hlam hV hρ₁ hρ₂ hM₁ hM₂ hno
        (p + q') aRe haRe_cont (fun f hf => (hsplit_re_im f hf).1) ℓ hℓ
      have hIm0 := vanish_each_level_of_no_lebesgue_dom hlamMin hlam hV hρ₁ hρ₂ hM₁ hM₂ hno
        (p + q') aIm haIm_cont (fun f hf => (hsplit_re_im f hf).2) ℓ hℓ
      -- Cancel `(ℓ!)⁻¹ * λ^ℓ` using continuous `h'(t) = h(t) * ℓ! / (max t lamMin)^ℓ`!
      let h' : ℝ → ℝ := fun t => h t * (ℓ.factorial : ℝ) / (max t lamMin) ^ ℓ
      have hh'_cont : Continuous h' :=
        (hh.mul continuous_const).div ((continuous_id.max continuous_const).pow ℓ) fun t =>
          pow_ne_zero ℓ (lt_of_lt_of_le hlamMin (le_max_right t lamMin)).ne'
      have hRe_eq := hRe0 h' hh'_cont
      have hIm_eq := hIm0 h' hh'_cont
      have hcancel : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
          (∫ x, h' x.1 * aRe ℓ x ∂ρ = ∫ x, h x.1 * (v0PowCoeff cfg 1 x.2 ℓ (p, q')).re ∂ρ) ∧
          (∫ x, h' x.1 * aIm ℓ x ∂ρ = ∫ x, h x.1 * (v0PowCoeff cfg 1 x.2 ℓ (p, q')).im ∂ρ) := by
        intro ρ hρ
        constructor <;> refine integral_congr_ae ?_ <;>
          filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
        · have hxK : x ∈ Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V := by simpa using hx
          have hx1 : lamMin ≤ x.1 := hxK.1.1
          have hxpos : x.1 ≠ 0 := (lt_of_lt_of_le hlamMin hx1).ne'
          have hfac : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
          dsimp only [h', aRe]
          rw [max_eq_left hx1]
          field_simp [hxpos, hfac]
        · have hxK : x ∈ Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V := by simpa using hx
          have hx1 : lamMin ≤ x.1 := hxK.1.1
          have hxpos : x.1 ≠ 0 := (lt_of_lt_of_le hlamMin hx1).ne'
          have hfac : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
          dsimp only [h', aIm]
          rw [max_eq_left hx1]
          field_simp [hxpos, hfac]
      rw [(hcancel ρ₁ hρ₁).1, (hcancel ρ₂ hρ₂).1] at hRe_eq
      rw [(hcancel ρ₁ hρ₁).2, (hcancel ρ₂ hρ₂).2] at hIm_eq
      -- Recombine real and imaginary parts into the complex integral!
      have hint_hv : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
          Integrable (fun x : ℝ × Vec3 => (h x.1 : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) ρ := by
        intro ρ hρ
        have : IsFiniteMeasure ρ := hρ.isFinite
        have hcont : Continuous (fun x : ℝ × Vec3 => (h x.1 : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) :=
          (Complex.continuous_ofReal.comp (hh.comp continuous_fst)).mul
            ((v0PowCoeff_continuous cfg 1 ℓ (p, q')).comp continuous_snd)
        obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
          hcont.continuousOn
        refine Integrable.mono' (integrable_const M0) hcont.aestronglyMeasurable ?_
        filter_upwards [ae_iff.mpr hρ.support_subset] with x hx; exact hM0 x (by simpa using hx)
      apply Complex.ext
      · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint_hv ρ₁ hρ₁),
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint_hv ρ₂ hρ₂)]
        have h1 : ∀ (ρ : Measure (ℝ × Vec3)),
            ∫ x, Complex.reCLM ((h x.1 : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) ∂ρ =
            ∫ x, h x.1 * (v0PowCoeff cfg 1 x.2 ℓ (p, q')).re ∂ρ := fun ρ =>
          integral_congr_ae (ae_of_all _ fun x => by simp [Complex.mul_re])
        rw [h1 ρ₁, h1 ρ₂, hRe_eq]
      · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.imCLM (hint_hv ρ₁ hρ₁),
          ← ContinuousLinearMap.integral_comp_comm Complex.imCLM (hint_hv ρ₂ hρ₂)]
        have h1 : ∀ (ρ : Measure (ℝ × Vec3)),
            ∫ x, Complex.imCLM ((h x.1 : ℂ) * v0PowCoeff cfg 1 x.2 ℓ (p, q')) ∂ρ =
            ∫ x, h x.1 * (v0PowCoeff cfg 1 x.2 ℓ (p, q')).im ∂ρ := fun ρ =>
          integral_congr_ae (ae_of_all _ fun x => by simp [Complex.mul_im])
        rw [h1 ρ₁, h1 ρ₂, hIm_eq]
    · -- `ℓ > p + q'`: `v0PowCoeff cfg 1 v ℓ (p, q') = 0` identically!
      have h0 : ∀ v : Vec3, v0PowCoeff cfg 1 v ℓ (p, q') = 0 := fun v =>
        v0PowCoeff_eq_zero_of_lt cfg 1 v ℓ (p, q') (by omega)
      simp [h0]
  -- Step 2: For every nonnegative continuous `a₀ : ℝ → ℝ` and every continuous `b₀ : Vec3 → ℝ`,
  -- `∫ a₀(λ) b₀(v) dρ₁ = ∫ a₀(λ) b₀(v) dρ₂` via `harmonic_boundary_inversion`!
  have hprod_nn : ∀ (a₀ : ℝ → ℝ) (b₀ : Vec3 → ℝ), Continuous a₀ → (∀ t, 0 ≤ a₀ t) → Continuous b₀ →
      ∫ x, a₀ x.1 * b₀ x.2 ∂ρ₁ = ∫ x, a₀ x.1 * b₀ x.2 ∂ρ₂ := by
    intro a₀ b₀ ha₀ ha₀_nn hb₀
    have ha₀_int : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        Integrable (fun x : ℝ × Vec3 => a₀ x.1) ρ := by
      intro ρ hρ
      have : IsFiniteMeasure ρ := hρ.isFinite
      obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
        (ha₀.comp continuous_fst).continuousOn
      refine Integrable.mono' (integrable_const M0) (ha₀.comp continuous_fst).aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hρ.support_subset] with x hx
      exact hM0 x (by simpa using hx : x ∈ Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V)
    let μ₁ : Measure (ℝ × Vec3) := ρ₁.withDensity (fun x => ENNReal.ofReal (a₀ x.1))
    let μ₂ : Measure (ℝ × Vec3) := ρ₂.withDensity (fun x => ENNReal.ofReal (a₀ x.1))
    have hμ_fin : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        IsFiniteMeasure (ρ.withDensity (fun x => ENNReal.ofReal (a₀ x.1))) := by
      intro ρ hρ
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x : ℝ × Vec3 => ha₀_nn x.1)).mp
        (ha₀_int ρ hρ).hasFiniteIntegral
    have : IsFiniteMeasure μ₁ := hμ_fin ρ₁ hρ₁
    have : IsFiniteMeasure μ₂ := hμ_fin ρ₂ hρ₂
    let ν₁ : Measure Vec3 := μ₁.map Prod.snd
    let ν₂ : Measure Vec3 := μ₂.map Prod.snd
    have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map μ₁ Prod.snd
    have : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map μ₂ Prod.snd
    have hν_supp : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        ((ρ.withDensity (fun x => ENNReal.ofReal (a₀ x.1))).map Prod.snd)
          (Metric.closedBall (0 : Vec3) V)ᶜ = 0 := by
      intro ρ hρ
      rw [Measure.map_apply measurable_snd Metric.isClosed_closedBall.measurableSet.compl,
        withDensity_apply _ (measurable_snd Metric.isClosed_closedBall.measurableSet.compl)]
      refine (setLIntegral_eq_zero_iff (measurable_snd Metric.isClosed_closedBall.measurableSet.compl)
        (ha₀.measurable.comp measurable_fst).ennreal_ofReal).mpr ?_
      filter_upwards [ae_iff.mpr hρ.support_subset] with x hx hxnot
      have hxK : x ∈ Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V := by simpa using hx
      exact absurd hxK.2 hxnot
    have hν_eq : ν₁ = ν₂ := by
      refine harmonic_boundary_inversion cfg (hν_supp ρ₁ hρ₁) (hν_supp ρ₂ hρ₂) fun k α δ => ?_
      have hmom_side : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
          ∫ v, ‖v - twoCycleVel cfg α δ‖ ^ (2 * k) ∂((ρ.withDensity (fun x => ENNReal.ofReal (a₀ x.1))).map Prod.snd) =
          ∫ x, a₀ x.1 * (‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ := by
        intro ρ _
        rw [integral_map (f := fun v : Vec3 => ‖v - twoCycleVel cfg α δ‖ ^ (2 * k))
            measurable_snd.aemeasurable
            (((continuous_id.sub continuous_const).norm.pow (2 * k)).aestronglyMeasurable),
          integral_withDensity_eq_integral_toReal_smul (f := fun x : ℝ × Vec3 => ENNReal.ofReal (a₀ x.1))
            (ha₀.measurable.comp measurable_fst).ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (ha₀_nn x.1), smul_eq_mul, pow_mul]
      rw [hmom_side ρ₁ hρ₁, hmom_side ρ₂ hρ₂]
      apply Complex.ofReal_injective
      -- Expand `(‖v - c(α, δ)‖²)^k` using `norm_sub_twoCycleVel_pow_expand` and `hlevel_zero`!
      have hexp_c : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
          ((∫ x, a₀ x.1 * (‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k ∂ρ : ℝ) : ℂ) =
          ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
            (channelCoeff cfg 1 : ℂ) ^ k *
            Complex.exp (Complex.I *
              (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) + ((k : ℂ) - (pq.2 : ℂ)) * (1 : ℂ) * (δ : ℂ))) *
            ∑ ℓ ∈ Finset.range (pq.1 + pq.2 + 1),
              ((Nat.choose k ℓ : ℕ) : ℂ) *
                ∫ x, (a₀ x.1 : ℂ) * v0PowCoeff cfg 1 x.2 ℓ pq ∂ρ := by
        intro ρ hρ
        have : IsFiniteMeasure ρ := hρ.isFinite
        rw [ofReal_integral]
        have hrew : (fun x : ℝ × Vec3 => ((a₀ x.1 * (‖x.2 - twoCycleVel cfg α δ‖ ^ 2) ^ k : ℝ) : ℂ)) =
            fun x => ∑ pq ∈ Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1),
              ∑ ℓ ∈ Finset.range (pq.1 + pq.2 + 1),
                ((channelCoeff cfg 1 : ℂ) ^ k *
                  Complex.exp (Complex.I *
                    (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) + ((k : ℂ) - (pq.2 : ℂ)) * (1 : ℂ) * (δ : ℂ))) *
                  ((Nat.choose k ℓ : ℕ) : ℂ)) *
                ((a₀ x.1 : ℂ) * v0PowCoeff cfg 1 x.2 ℓ pq) := by
          funext x
          rw [Complex.ofReal_mul, norm_sub_twoCycleVel_pow_expand cfg 1 (Or.inr rfl) k x.2 α δ,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun pq _ => ?_
          unfold powDeficitCoeff
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => by simp only [Int.cast_one]; ring
        rw [hrew, integral_finsetSum]
        · refine Finset.sum_congr rfl fun pq _ => ?_
          rw [integral_finsetSum, Finset.mul_sum]
          · refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [integral_const_mul, mul_assoc]
          · intro ℓ _
            have hcont : Continuous (fun x : ℝ × Vec3 =>
                ((channelCoeff cfg 1 : ℂ) ^ k *
                  Complex.exp (Complex.I *
                    (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) + ((k : ℂ) - (pq.2 : ℂ)) * (1 : ℂ) * (δ : ℂ))) *
                  ((Nat.choose k ℓ : ℕ) : ℂ)) *
                ((a₀ x.1 : ℂ) * v0PowCoeff cfg 1 x.2 ℓ pq)) :=
              continuous_const.mul ((Complex.continuous_ofReal.comp (ha₀.comp continuous_fst)).mul
                ((v0PowCoeff_continuous cfg 1 ℓ pq).comp continuous_snd))
            obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
              hcont.continuousOn
            refine Integrable.mono' (integrable_const M0) hcont.aestronglyMeasurable ?_
            filter_upwards [ae_iff.mpr hρ.support_subset] with x hx; exact hM0 x (by simpa using hx)
        · intro pq _
          refine integrable_finsetSum _ fun ℓ _ => ?_
          have hcont : Continuous (fun x : ℝ × Vec3 =>
              ((channelCoeff cfg 1 : ℂ) ^ k *
                Complex.exp (Complex.I *
                  (((k : ℂ) - (pq.1 : ℂ)) * (α : ℂ) + ((k : ℂ) - (pq.2 : ℂ)) * (1 : ℂ) * (δ : ℂ))) *
                ((Nat.choose k ℓ : ℕ) : ℂ)) *
              ((a₀ x.1 : ℂ) * v0PowCoeff cfg 1 x.2 ℓ pq)) :=
            continuous_const.mul ((Complex.continuous_ofReal.comp (ha₀.comp continuous_fst)).mul
              ((v0PowCoeff_continuous cfg 1 ℓ pq).comp continuous_snd))
          obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
            hcont.continuousOn
          refine Integrable.mono' (integrable_const M0) hcont.aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hρ.support_subset] with x hx; exact hM0 x (by simpa using hx)
      rw [hexp_c ρ₁ hρ₁, hexp_c ρ₂ hρ₂]
      refine Finset.sum_congr rfl fun pq _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [hlevel_zero pq.1 pq.2 ℓ a₀ ha₀]
    -- Integrate `b₀` against `ν₁ = ν₂`
    have hside : ∀ (ρ : Measure (ℝ × Vec3)),
        ∫ v, b₀ v ∂((ρ.withDensity (fun x => ENNReal.ofReal (a₀ x.1))).map Prod.snd) =
        ∫ x, a₀ x.1 * b₀ x.2 ∂ρ := fun ρ => by
      rw [integral_map measurable_snd.aemeasurable hb₀.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul (f := fun x : ℝ × Vec3 => ENNReal.ofReal (a₀ x.1))
          (ha₀.measurable.comp measurable_fst).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (ha₀_nn x.1), smul_eq_mul]
    rw [← hside ρ₁, ← hside ρ₂]
    change ∫ v, b₀ v ∂ν₁ = ∫ v, b₀ v ∂ν₂
    rw [hν_eq]
  -- Step 3: Extend to all continuous `a₀` and conclude `ρ₁ = ρ₂` via Stone--Weierstrass on `K`!
  have hprod_all : ∀ (a₀ : ℝ → ℝ) (b₀ : Vec3 → ℝ), Continuous a₀ → Continuous b₀ →
      ∫ x, a₀ x.1 * b₀ x.2 ∂ρ₁ = ∫ x, a₀ x.1 * b₀ x.2 ∂ρ₂ := by
    intro a₀ b₀ ha₀ hb₀
    have hint_ab : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        ∀ (u : ℝ → ℝ), Continuous u → Integrable (fun x => u x.1 * b₀ x.2) ρ := by
      intro ρ hρ u hu
      have : IsFiniteMeasure ρ := hρ.isFinite
      have hcont : Continuous (fun x : ℝ × Vec3 => u x.1 * b₀ x.2) :=
        (hu.comp continuous_fst).mul (hb₀.comp continuous_snd)
      obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
        hcont.continuousOn
      refine Integrable.mono' (integrable_const M0) hcont.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hρ.support_subset] with x hx; exact hM0 x (by simpa using hx)
    have hsplit : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        ∫ x, a₀ x.1 * b₀ x.2 ∂ρ =
        (∫ x, max (a₀ x.1) 0 * b₀ x.2 ∂ρ) - (∫ x, max (-a₀ x.1) 0 * b₀ x.2 ∂ρ) := by
      intro ρ hρ
      rw [← integral_sub (hint_ab ρ hρ (fun t => max (a₀ t) 0) (ha₀.max continuous_const))
        (hint_ab ρ hρ (fun t => max (-a₀ t) 0) (ha₀.neg.max continuous_const))]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have hpm : max (a₀ x.1) 0 - max (-a₀ x.1) 0 = a₀ x.1 := by
        rcases le_total 0 (a₀ x.1) with h | h <;> simp [h]
      rw [← sub_mul, hpm]
    rw [hsplit ρ₁ hρ₁, hsplit ρ₂ hρ₂,
      hprod_nn (fun t => max (a₀ t) 0) b₀ (ha₀.max continuous_const) (fun _ => le_max_right _ _) hb₀,
      hprod_nn (fun t => max (-a₀ t) 0) b₀ (ha₀.neg.max continuous_const) (fun _ => le_max_right _ _) hb₀]
  -- Stone--Weierstrass on `K = [lamMin, lamMax] × closedBall 0 V`
  let K : Set (ℝ × Vec3) := Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 V)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let fLam : C(K, ℝ) := ⟨fun x => x.1.1, continuous_fst.comp continuous_subtype_val⟩
  let fV0 : C(K, ℝ) := ⟨fun x => x.1.2 0, ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_snd).comp continuous_subtype_val⟩
  let fV1 : C(K, ℝ) := ⟨fun x => x.1.2 1, ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_snd).comp continuous_subtype_val⟩
  let fV2 : C(K, ℝ) := ⟨fun x => x.1.2 2, ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_snd).comp continuous_subtype_val⟩
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ ({fLam, fV0, fV1, fV2} : Set C(K, ℝ))
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    by_cases h1 : x.1.1 ≠ y.1.1
    · exact ⟨fLam, ⟨fLam, Algebra.subset_adjoin (by simp), rfl⟩, h1⟩
    · push Not at h1
      have h2 : x.1.2 ≠ y.1.2 := fun hv => hxy (Subtype.ext (Prod.ext h1 hv))
      have hex : ∃ i : Fin 3, x.1.2 i ≠ y.1.2 i := by
        by_contra hall; push Not at hall
        exact h2 (by ext i; exact hall i)
      obtain ⟨i, hi⟩ := hex
      fin_cases i
      · exact ⟨fV0, ⟨fV0, Algebra.subset_adjoin (by simp), rfl⟩, hi⟩
      · exact ⟨fV1, ⟨fV1, Algebra.subset_adjoin (by simp), rfl⟩, hi⟩
      · exact ⟨fV2, ⟨fV2, Algebra.subset_adjoin (by simp), rfl⟩, hi⟩
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  classical
  have hint_A : ∀ g ∈ A,
      ∫ x, (if h : x ∈ K then g ⟨x, h⟩ else 0) ∂ρ₁ =
      ∫ x, (if h : x ∈ K then g ⟨x, h⟩ else 0) ∂ρ₂ := by
    let S : Subalgebra ℝ C(K, ℝ) :=
      { carrier := { g : C(K, ℝ) | ∃ (n : ℕ) (a₀ : Fin n → ℝ → ℝ) (b₀ : Fin n → Vec3 → ℝ),
          (∀ i, Continuous (a₀ i) ∧ Continuous (b₀ i)) ∧
          ∀ x : K, g x = ∑ i : Fin n, a₀ i x.1.1 * b₀ i x.1.2 }
        mul_mem' := by
          rintro f₁ f₂ ⟨n₁, a₁, b₁, hc₁, h₁⟩ ⟨n₂, a₂, b₂, hc₂, h₂⟩
          let e := finProdFinEquiv (m := n₁) (n := n₂)
          refine ⟨n₁ * n₂, fun k t => a₁ (e.symm k).1 t * a₂ (e.symm k).2 t,
            fun k v => b₁ (e.symm k).1 v * b₂ (e.symm k).2 v,
            fun k => ⟨(hc₁ _).1.mul (hc₂ _).1, (hc₁ _).2.mul (hc₂ _).2⟩, fun x => ?_⟩
          simp only [ContinuousMap.mul_apply, h₁ x, h₂ x, Finset.sum_mul_sum, ← Finset.sum_product']
          change ∑ p : Fin n₁ × Fin n₂, a₁ p.1 x.1.1 * b₁ p.1 x.1.2 * (a₂ p.2 x.1.1 * b₂ p.2 x.1.2) = _
          refine Fintype.sum_equiv e _ _ fun p => ?_
          simp only [Equiv.symm_apply_apply]; ring
        one_mem' := ⟨1, fun _ _ => 1, fun _ _ => 1, fun _ => ⟨continuous_const, continuous_const⟩,
          fun _ => by simp⟩
        add_mem' := by
          rintro f₁ f₂ ⟨n₁, a₁, b₁, hc₁, h₁⟩ ⟨n₂, a₂, b₂, hc₂, h₂⟩
          refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, fun k => ?_, fun x => ?_⟩
          · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
            · simpa [Fin.append_left] using hc₁ i
            · simpa [Fin.append_right] using hc₂ j
          · simp only [ContinuousMap.add_apply, h₁ x, h₂ x, Fin.sum_univ_add,
              Fin.append_left, Fin.append_right]
        zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ => by simp⟩
        algebraMap_mem' := fun r => ⟨1, fun _ _ => r, fun _ _ => 1,
          fun _ => ⟨continuous_const, continuous_const⟩, fun _ => by simp⟩ }
    have hAS : A ≤ S := Algebra.adjoin_le (by
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact ⟨1, fun _ t => t, fun _ _ => 1, fun _ => ⟨continuous_id, continuous_const⟩,
          fun x => by change x.1.1 = ∑ _i : Fin 1, x.1.1 * 1; simp⟩
      · exact ⟨1, fun _ _ => 1, fun _ v => v 0,
          fun _ => ⟨continuous_const, (EuclideanSpace.proj (0 : Fin 3)).continuous⟩,
          fun x => by change x.1.2 0 = ∑ _i : Fin 1, 1 * x.1.2 0; simp⟩
      · exact ⟨1, fun _ _ => 1, fun _ v => v 1,
          fun _ => ⟨continuous_const, (EuclideanSpace.proj (1 : Fin 3)).continuous⟩,
          fun x => by change x.1.2 1 = ∑ _i : Fin 1, 1 * x.1.2 1; simp⟩
      · exact ⟨1, fun _ _ => 1, fun _ v => v 2,
          fun _ => ⟨continuous_const, (EuclideanSpace.proj (2 : Fin 3)).continuous⟩,
          fun x => by change x.1.2 2 = ∑ _i : Fin 1, 1 * x.1.2 2; simp⟩)
    intro g hg
    obtain ⟨n, a₀, b₀, hc, hgeq⟩ := hAS hg
    have hside : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        ∫ x, (if h : x ∈ K then g ⟨x, h⟩ else 0) ∂ρ =
        ∑ i : Fin n, ∫ y : ℝ × Vec3, a₀ i y.1 * b₀ i y.2 ∂ρ := by
      intro ρ hρ
      have : IsFiniteMeasure ρ := hρ.isFinite
      have hae : (fun x => if h : x ∈ K then g ⟨x, h⟩ else 0) =ᵐ[ρ]
          fun y => ∑ i : Fin n, a₀ i y.1 * b₀ i y.2 := by
        filter_upwards [ae_iff.mpr hρ.support_subset] with y hy
        have hyK : y ∈ K := by simpa [K] using hy
        simp only [dite_eq_left hyK, hgeq ⟨y, hyK⟩]
      rw [integral_congr_ae hae, integral_finsetSum]
      intro i _
      have hci : Continuous (fun y : ℝ × Vec3 => a₀ i y.1 * b₀ i y.2) :=
        ((hc i).1.comp continuous_fst).mul ((hc i).2.comp continuous_snd)
      obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hci.continuousOn
      refine Integrable.mono' (integrable_const M0) hci.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hρ.support_subset] with y hy; exact hM0 y (by simpa [K] using hy)
    rw [hside ρ₁ hρ₁, hside ρ₂ hρ₂]
    refine Finset.sum_congr rfl fun i _ => hprod_all (a₀ i) (b₀ i) (hc i).1 (hc i).2
  -- Conclude `ρ₁ = ρ₂` via `measure_eq_of_integral_eq_continuous`!
  refine measure_eq_of_integral_eq_continuous hK hρ₁.support_subset hρ₂.support_subset fun fK => ?_
  have hint_ext : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
      ∀ (φ : C(K, ℝ)), Integrable (fun x => if h : x ∈ K then φ ⟨x, h⟩ else 0) ρ := by
    intro ρ hρ φ
    have : IsFiniteMeasure ρ := hρ.isFinite
    obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
    refine Integrable.mono' (integrable_const (max 0 M0))
      (Measurable.dite φ.continuous.measurable measurable_const hK.isClosed.measurableSet).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [dite_eq_left hx]; exact (hM0 ⟨x, hx⟩ (Set.mem_univ _)).trans (le_max_right _ _)
    · simp only [dite_eq_right hx, norm_zero]; exact le_max_left _ _
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  let Btot : ℝ := (ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal + 1
  have hBtot : 0 < Btot := by
    have := ENNReal.toReal_nonneg (a := ρ₁ Set.univ)
    have := ENNReal.toReal_nonneg (a := ρ₂ Set.univ); positivity
  have hmem0 : fK ∈ A.topologicalClosure := hdense.symm ▸ Set.mem_univ fK
  have hmem : fK ∈ closure (A : Set C(K, ℝ)) := hmem0
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨g, hgA, hdist⟩ := hmem (ε / Btot) (by positivity)
  have hside : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
      |∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ -
        ∫ x, (if h : x ∈ K then g ⟨x, h⟩ else 0) ∂ρ| ≤ (ε / Btot) * (ρ Set.univ).toReal := by
    intro ρ hρ
    have : IsFiniteMeasure ρ := hρ.isFinite
    rw [← integral_sub (hint_ext ρ hρ fK) (hint_ext ρ hρ g), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x, ‖(if h : x ∈ K then fK ⟨x, h⟩ else 0) - (if h : x ∈ K then g ⟨x, h⟩ else 0)‖ ∂ρ
        ≤ ∫ _x, (ε / Btot) ∂ρ :=
          integral_mono ((hint_ext ρ hρ fK).sub (hint_ext ρ hρ g)).norm (integrable_const _) fun x => by
            by_cases hx : x ∈ K
            · simp only [dite_eq_left hx]
              have h1 := ContinuousMap.dist_apply_le_dist (f := fK) (g := g) ⟨x, hx⟩
              rw [Real.dist_eq] at h1
              exact h1.trans hdist.le
            · simp only [dite_eq_right hx, sub_self, norm_zero]; positivity
      _ = (ε / Btot) * (ρ Set.univ).toReal := by rw [integral_const, smul_eq_mul, mul_comm]; rfl
  have h1 := hside ρ₁ hρ₁
  have h2 := hside ρ₂ hρ₂
  have hgoal_eq : (∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₁) -
      (∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₂) =
      ((∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₁) -
        (∫ x, (if h : x ∈ K then g ⟨x, h⟩ else 0) ∂ρ₁)) -
      ((∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₂) -
        (∫ x, (if h : x ∈ K then g ⟨x, h⟩ else 0) ∂ρ₂)) := by
    rw [hint_A g hgA]; ring
  have hcalc : |∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₁ -
        ∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₂| ≤ ε := by
    calc |∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₁ -
          ∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₂|
        = |((∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₁) - ∫ x, (if h : x ∈ K then g ⟨x, h⟩ else 0) ∂ρ₁) -
            ((∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₂) - ∫ x, (if h : x ∈ K then g ⟨x, h⟩ else 0) ∂ρ₂)| :=
          congr_arg abs hgoal_eq
      _ ≤ |∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₁ - ∫ x, (if h : x ∈ K then g ⟨x, h⟩ else 0) ∂ρ₁| +
          |∫ x, (if h : x ∈ K then fK ⟨x, h⟩ else 0) ∂ρ₂ - ∫ x, (if h : x ∈ K then g ⟨x, h⟩ else 0) ∂ρ₂| :=
            abs_sub _ _
      _ ≤ (ε / Btot) * (ρ₁ Set.univ).toReal + (ε / Btot) * (ρ₂ Set.univ).toReal := add_le_add h1 h2
      _ ≤ (ε / Btot) * Btot := by
          have : 0 ≤ ε / Btot := by positivity
          nlinarith
      _ = ε := div_mul_cancel₀ ε hBtot.ne'
  convert hcalc using 2
  congr 1 <;> refine integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ K <;> simp [hx])

/-! ## 5. Proposition 1(2) Converse Direction and Full Assembly -/

lemma prop1_part2_converse (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ)
    (lamMin lamMax V U : ℝ) (M : Measure ℝ)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hU : lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U)
    (hMclock : SmoothDegreeOneLift Mclock)
    (hMfin : IsFiniteMeasure M) (hMsupp : M (Set.Icc lamMin lamMax)ᶜ = 0)
    (hinj : ∀ (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      IsCompactJointMeasure lamMin lamMax V ρ₁ →
      IsCompactJointMeasure lamMin lamMax V ρ₂ →
      ρ₁.map Prod.fst = M → ρ₂.map Prod.fst = M →
      AdditivePeriodicBg Mclock 0 U B₁ →
      AdditivePeriodicBg Mclock 0 U B₂ →
      (∀ᵐ p ∂(baseObsMeasure 0 U),
        recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      ρ₁ = ρ₂) :
    ¬ ∃ (u v ε : ℝ), lamMin ≤ u ∧ u < v ∧ v ≤ lamMax ∧ 0 < ε ∧
      ENNReal.ofReal ε • volume.restrict (Set.Ioo u v) ≤ M := by
  rintro ⟨u, v, ε, hu_ge, huv, hv_le, hε, hleM⟩
  -- Open box `B = (u, v) × (-V/3, V/3)^3 ⊆ (lamMin, lamMax) × {‖v‖ < V}`
  let B : Set (Fin 4 → ℝ) :=
    { x | u < x 0 ∧ x 0 < v ∧ |x 1| < V / 3 ∧ |x 2| < V / 3 ∧ |x 3| < V / 3 }
  have hBopen : IsOpen B :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        ((isOpen_lt (continuous_apply 1).abs continuous_const).inter
          ((isOpen_lt (continuous_apply 2).abs continuous_const).inter
            (isOpen_lt (continuous_apply 3).abs continuous_const))))
  have hBne : B.Nonempty := ⟨![(u + v) / 2, 0, 0, 0], by
    simp only [B, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, abs_zero]
    exact ⟨by linarith, by linarith, by positivity, by positivity, by positivity⟩⟩
  have hBsub : ∀ x ∈ B, lamMin < x 0 ∧ x 0 < lamMax ∧ ‖(fromFin4 x).2‖ < V := by
    intro x hx
    refine ⟨lt_of_le_of_lt hu_ge hx.1, lt_of_lt_of_le hx.2.1 hv_le, ?_⟩
    have hsq : ‖(fromFin4 x).2‖ ^ 2 < V ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [fromFin4, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have h1 : x 1 ^ 2 < (V / 3) ^ 2 := by nlinarith [abs_lt.mp hx.2.2.1]
      have h2 : x 2 ^ 2 < (V / 3) ^ 2 := by nlinarith [abs_lt.mp hx.2.2.2.1]
      have h3 : x 3 ^ 2 < (V / 3) ^ 2 := by nlinarith [abs_lt.mp hx.2.2.2.2]
      nlinarith
    nlinarith [norm_nonneg (fromFin4 x).2]
  -- Apply Theorem 3(1)-(2) with `G = twoCycleQuartic cfg` on `B`!
  let S : Set Vec3 := Set.range fun p : ℝ × ℝ => twoCycleVel cfg p.1 p.2
  have hGS : VanishesOnSet (twoCycleQuartic cfg) S :=
    (twoCycleQuartic_ideal_gen cfg (twoCycleQuartic cfg)).mpr dvd_rfl
  have hD1 : 1 ≤ (twoCycleQuartic cfg).totalDegree := by
    rw [twoCycleQuartic_totalDegree cfg]; omega
  obtain ⟨L_G, hpoly, _, _, hadj, hind⟩ :=
    thm3_part1_annihilator lamMin lamMax V S (twoCycleQuartic cfg) B
      hlamMin hlam hV (twoCycleQuartic_ne_zero cfg) hD1 hGS hBopen hBne hBsub
  obtain ⟨χs, hχs, hlin⟩ := hind 1
  let χ := χs 0
  have hχ_sm : ContDiff ℝ (⊤ : ℕ∞) χ := (hχs 0).1
  have hχ_cs : HasCompactSupport χ := (hχs 0).2.1
  have hχ_sub : tsupport χ ⊆ B := (hχs 0).2.2
  let τ : (Fin 4 → ℝ) → ℝ := L_G.formalAdjoint χ
  have hτ_ne : τ ≠ 0 := hlin.ne_zero (0 : Fin 1)
  have hLsm : ∀ α ∈ multiIndices (2 * (twoCycleQuartic cfg).totalDegree),
      ContDiff ℝ (⊤ : ℕ∞) (L_G.coeff α) := by
    intro α hα
    obtain ⟨p, hp⟩ := hpoly α hα
    rw [show L_G.coeff α = fun x => MvPolynomial.eval x p from funext hp]
    exact contDiff_mvPoly_eval p
  have hτ_cont : Continuous τ :=
    (ContDiff.sum fun α hα => contDiff_const.mul (contDiff_partialDeriv ((hLsm α hα).mul hχ_sm))).continuous
  have hτ_out : ∀ x, x ∉ B → τ x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport χ := fun h => hx (hχ_sub h)
    have hzero : χ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    unfold τ LinearPDO.formalAdjoint
    refine Finset.sum_eq_zero fun α _ => ?_
    have hmul0 : (fun y => L_G.coeff α y * χ y) =ᶠ[nhds x] 0 := by
      filter_upwards [hzero] with y hy; simp [hy]
    rw [partialDeriv_congr_eventuallyEq hmul0]
    have hz : partialDeriv α (0 : (Fin 4 → ℝ) → ℝ) x = 0 := by
      have : ∀ (k : Fin 4) (m : ℕ), coordIterDeriv k m (0 : (Fin 4 → ℝ) → ℝ) = 0 := fun k m => by
        funext y; simp [coordIterDeriv]
      simp [partialDeriv, this]
    rw [hz, mul_zero]
  have hτ_supp : HasCompactSupport τ :=
    hχ_cs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
      by_contra hnot
      have hzero : χ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      apply hx
      unfold τ LinearPDO.formalAdjoint
      refine Finset.sum_eq_zero fun α _ => ?_
      have hmul0 : (fun y => L_G.coeff α y * χ y) =ᶠ[nhds x] 0 := by
        filter_upwards [hzero] with y hy; simp [hy]
      rw [partialDeriv_congr_eventuallyEq hmul0]
      have hz : partialDeriv α (0 : (Fin 4 → ℝ) → ℝ) x = 0 := by
        have : ∀ (k : Fin 4) (m : ℕ), coordIterDeriv k m (0 : (Fin 4 → ℝ) → ℝ) = 0 := fun k m => by
          funext y; simp [coordIterDeriv]
        simp [partialDeriv, this]
      rw [hz, mul_zero]) (isClosed_tsupport _))
  obtain ⟨M0, hM0⟩ := hτ_supp.exists_bound_of_continuousOn hτ_cont.continuousOn
  -- Build uniform velocity probability measure `π` on `U_v = (-V/3, V/3)^3`
  let Uv_pi : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Set.Ioo (-(V / 3)) (V / 3)
  have hUv_open : IsOpen Uv_pi := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hUv_vol : volume Uv_pi = ENNReal.ofReal ((2 * V / 3) ^ 3) := by
    rw [show (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi]
    simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show V / 3 - -(V / 3) = 2 * V / 3 by ring, ← ENNReal.ofReal_pow (by positivity)]
  let cV : ℝ := ((2 * V / 3) ^ 3)⁻¹
  have hcV_pos : 0 < cV := by positivity
  let toVec3 : (Fin 3 → ℝ) → Vec3 := WithLp.toLp 2
  have htoVec3_meas : Measurable toVec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable
  let π : Measure Vec3 := (ENNReal.ofReal cV • volume.restrict Uv_pi).map toVec3
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    rw [Measure.map_apply htoVec3_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hUv_vol,
      ← ENNReal.ofReal_mul hcV_pos.le, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]⟩
  have hπ_supp : π (Metric.closedBall (0 : Vec3) V)ᶜ = 0 := by
    rw [Measure.map_apply htoVec3_meas Metric.isClosed_closedBall.measurableSet.compl,
      Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (htoVec3_meas Metric.isClosed_closedBall.measurableSet.compl)]
    have hemp : toVec3 ⁻¹' (Metric.closedBall (0 : Vec3) V)ᶜ ∩ Uv_pi = ∅ := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        Metric.mem_closedBall, dist_zero_right, Set.mem_empty_iff_false, iff_false, not_and]
      intro hnot hw
      apply hnot
      have hsq : ‖toVec3 w‖ ^ 2 ≤ V ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [toVec3, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have h0 : w 0 ^ 2 < (V / 3) ^ 2 := by nlinarith [(hw 0 (Set.mem_univ _)).1, (hw 0 (Set.mem_univ _)).2]
        have h1 : w 1 ^ 2 < (V / 3) ^ 2 := by nlinarith [(hw 1 (Set.mem_univ _)).1, (hw 1 (Set.mem_univ _)).2]
        have h2 : w 2 ^ 2 < (V / 3) ^ 2 := by nlinarith [(hw 2 (Set.mem_univ _)).1, (hw 2 (Set.mem_univ _)).2]
        nlinarith
      nlinarith [norm_nonneg (toVec3 w)]
    rw [hemp, measure_empty, mul_zero]
  -- Decompose `M = M_rem + M_le` where `M_le = ENNReal.ofReal ε • volume.restrict (Ioo u v)`!
  let M_le : Measure ℝ := ENNReal.ofReal ε • volume.restrict (Set.Ioo u v)
  have hMle_fin : IsFiniteMeasure M_le := ⟨by
    simp only [M_le, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  let M_rem : Measure ℝ := M - M_le
  have hM_split : M_rem + M_le = M := Measure.sub_add_cancel_of_le hleM
  have hMrem_fin : IsFiniteMeasure M_rem := ⟨lt_of_le_of_lt (Measure.sub_le Set.univ) (measure_lt_top M _)⟩
  -- Scale `τ` so `c₀ + t * τ ≥ 0` everywhere on `B`, where `c₀ := ε * cV > 0`!
  let c₀ : ℝ := ε * cV
  have hc₀_pos : 0 < c₀ := mul_pos hε hcV_pos
  let t_sc : ℝ := c₀ / (max M0 1)
  have ht_pos : 0 < t_sc := div_pos hc₀_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have htτ_le : ∀ x, |t_sc * τ x| ≤ c₀ := by
    intro x
    rw [abs_mul, abs_of_pos ht_pos]
    by_cases hx : x ∈ tsupport τ
    · have h1 : |τ x| ≤ max M0 1 := (hM0 x hx).trans (le_max_left _ _)
      calc t_sc * |τ x| ≤ t_sc * max M0 1 := mul_le_mul_of_nonneg_left h1 ht_pos.le
        _ = c₀ := div_mul_cancel₀ c₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, mul_zero]; exact hc₀_pos.le
  -- Define `f₁ = c₀ * 1_B` and `f₂ = (c₀ + t_sc * τ) * 1_B` on `Fin 4 → ℝ`
  let f₁ : (Fin 4 → ℝ) → ℝ := fun x => if x ∈ B then c₀ else 0
  let f₂ : (Fin 4 → ℝ) → ℝ := fun x => if x ∈ B then c₀ + t_sc * τ x else 0
  have hf1_nn : ∀ x, 0 ≤ f₁ x := fun x => by dsimp only [f₁]; split_ifs <;> linarith
  have hf2_nn : ∀ x, 0 ≤ f₂ x := fun x => by
    dsimp only [f₂]; split_ifs
    · linarith [(abs_le.mp (htτ_le x)).1]
    · exact le_rfl
  have hf1_meas : Measurable f₁ := Measurable.ite hBopen.measurableSet measurable_const measurable_const
  have hf2_meas : Measurable f₂ :=
    Measurable.ite hBopen.measurableSet (measurable_const.add (measurable_const.mul hτ_cont.measurable))
      measurable_const
  have hB_eq_pi : B = Set.univ.pi (fun i : Fin 4 =>
      if i = 0 then Set.Ioo u v else Set.Ioo (-(V / 3)) (V / 3)) := by
    ext x
    simp only [B, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, abs_lt]
    constructor
    · intro hx i; fin_cases i
      · exact ⟨hx.1, hx.2.1⟩
      · exact hx.2.2.1
      · exact hx.2.2.2.1
      · exact hx.2.2.2.2
    · intro h
      exact ⟨(h 0).1, (h 0).2, h 1, h 2, h 3⟩
  have hB_fin : volume B < ⊤ := by
    rw [hB_eq_pi, show (volume : Measure (Fin 4 → ℝ)) = Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi]
    exact ENNReal.prod_lt_top fun i _ => by split_ifs <;> simp [Real.volume_Ioo]
  have hf1_int : Integrable f₁ volume := by
    have hf1_eq : f₁ = B.indicator (fun _ => c₀) := by funext x; by_cases hx : x ∈ B <;> simp [f₁, hx]
    rw [hf1_eq]
    exact (integrableOn_const (C := c₀) (hs := hB_fin.ne)).integrable_indicator hBopen.measurableSet
  have hf2_int : Integrable f₂ volume := by
    have hsum : f₂ = fun x => f₁ x + t_sc * τ x := by
      funext x; dsimp only [f₁, f₂]
      by_cases hx : x ∈ B <;> simp [hx, hτ_out]
    rw [hsum]
    exact hf1_int.add ((hτ_cont.integrable_of_hasCompactSupport hτ_supp).const_mul t_sc)
  have hfrom_meas : Measurable fromFin4 :=
    (measurable_pi_apply 0).prodMk
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun i => by fin_cases i <;> exact measurable_pi_apply _))
  let μ₁ : Measure (Fin 4 → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (f₁ x))
  let μ₂ : Measure (Fin 4 → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (f₂ x))
  have : IsFiniteMeasure μ₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf1_nn)).mp hf1_int.hasFiniteIntegral⟩
  have : IsFiniteMeasure μ₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf2_nn)).mp hf2_int.hasFiniteIntegral⟩
  -- Key identity: `μ₁.map fromFin4 = M_le.prod π`!
  have hμ1_eq_prod : μ₁.map fromFin4 = M_le.prod π := by
    let e0 : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
    have hmp0 : MeasurePreserving e0 volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
    have hfrom_eq : fromFin4 = (Prod.map id toVec3) ∘ e0 := by
      funext x
      apply Prod.ext
      · rfl
      · ext i; fin_cases i <;> rfl
    have hμ1_eq : μ₁ = ENNReal.ofReal c₀ • volume.restrict B := by
      ext s hs
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
        withDensity_apply _ hs]
      have hrew : (fun x => ENNReal.ofReal (f₁ x)) = B.indicator (fun _ => ENNReal.ofReal c₀) := by
        funext x; by_cases hx : x ∈ B <;> simp [f₁, hx]
      rw [hrew, lintegral_indicator hBopen.measurableSet, Measure.restrict_restrict hBopen.measurableSet,
        Set.inter_comm, setLIntegral_const]
    have he0_B : e0 ⁻¹' (Set.Ioo u v ×ˢ Uv_pi) = B := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, Uv_pi, Set.mem_pi, Set.mem_univ,
        forall_true_left, B, Set.mem_ofPred_eq, abs_lt]
      constructor
      · intro ⟨h0, hrest⟩
        exact ⟨h0.1, h0.2, hrest 0, hrest 1, hrest 2⟩
      · intro hx
        refine ⟨⟨hx.1, hx.2.1⟩, fun i => ?_⟩
        fin_cases i
        · exact hx.2.2.1
        · exact hx.2.2.2.1
        · exact hx.2.2.2.2
    have hmap_e0 : (volume.restrict B).map e0 = (volume.restrict (Set.Ioo u v)).prod (volume.restrict Uv_pi) := by
      rw [← he0_B, (hmp0.restrict_preimage_emb e0.measurableEmbedding (Set.Ioo u v ×ˢ Uv_pi)).map_eq,
        Measure.prod_restrict]
    rw [hfrom_eq, ← Measure.map_map (measurable_id.prodMap htoVec3_meas) e0.measurable,
      hμ1_eq, Measure.map_smul, hmap_e0, Measure.map_smul,
      ← Measure.map_prod_map _ _ measurable_id htoVec3_meas, Measure.map_id]
    · simp only [M_le, π, c₀, ENNReal.ofReal_mul hε.le, Measure.prod_smul_left]
      rw [Measure.map_smul, Measure.prod_smul_right, smul_smul]
      exact htoVec3_meas.aemeasurable
    · exact (measurable_id.prodMap htoVec3_meas).aemeasurable
    · exact e0.measurable.aemeasurable
  -- Define `ρ₁ = M_rem.prod π + μ₁.map fromFin4 = M.prod π` and `ρ₂ = M_rem.prod π + μ₂.map fromFin4`!
  let ρ₁ : Measure (ℝ × Vec3) := M_rem.prod π + μ₁.map fromFin4
  let ρ₂ : Measure (ℝ × Vec3) := M_rem.prod π + μ₂.map fromFin4
  have hρ1_eq : ρ₁ = M.prod π := by
    dsimp only [ρ₁]
    rw [hμ1_eq_prod, ← Measure.add_prod, hM_split]
  have hρ1_marg : ρ₁.map Prod.fst = M := by
    rw [hρ1_eq, Measure.map_fst_prod, measure_univ, one_smul]
  have hcomp_μ : ∀ (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ] (f : (Fin 4 → ℝ) → ℝ),
      Measurable f → μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) →
      (∀ x, x ∉ B → f x = 0) →
      (μ.map fromFin4) (Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V)ᶜ = 0 := by
    intro μ _ f hf_meas hμ hf0
    have hKmeas : MeasurableSet (Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V)ᶜ :=
      (isCompact_Icc.prod (isCompact_closedBall 0 V)).isClosed.measurableSet.compl
    rw [Measure.map_apply hfrom_meas hKmeas, hμ, withDensity_apply _ (hfrom_meas hKmeas)]
    refine (setLIntegral_eq_zero_iff (hfrom_meas hKmeas) hf_meas.ennreal_ofReal).mpr ?_
    filter_upwards with x hx
    by_cases hxB : x ∈ B
    · exfalso; apply hx
      have h := hBsub x hxB
      exact ⟨⟨h.1.le, h.2.1.le⟩, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using h.2.2.le)⟩
    · simp [hf0 x hxB]
  have hMrem_supp : (M_rem.prod π) (Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V)ᶜ = 0 := by
    have hsub : (Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V)ᶜ ⊆
        ((Set.Icc lamMin lamMax)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.closedBall (0 : Vec3) V)ᶜ) := by
      intro p hp
      by_cases h1 : p.1 ∈ Set.Icc lamMin lamMax
      · exact Or.inr ⟨trivial, fun h2 => hp ⟨h1, h2⟩⟩
      · exact Or.inl ⟨h1, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod]
      have h0 : M_rem (Set.Icc lamMin lamMax)ᶜ = 0 :=
        le_antisymm ((Measure.sub_le _).trans (le_of_eq hMsupp)) zero_le
      rw [h0, zero_mul]
    · rw [Measure.prod_prod, hπ_supp, mul_zero]
  have hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁ := by
    refine ⟨inferInstance, ?_⟩
    rw [Measure.add_apply, hMrem_supp, hcomp_μ μ₁ f₁ hf1_meas rfl (fun x hx => by simp [f₁, hx]), zero_add]
  have hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂ := by
    refine ⟨inferInstance, ?_⟩
    rw [Measure.add_apply, hMrem_supp, hcomp_μ μ₂ f₂ hf2_meas rfl (fun x hx => by simp [f₂, hx]), zero_add]
  -- Zero background is `AdditivePeriodicBg Mclock 0 U`
  have hB0 : AdditivePeriodicBg Mclock 0 U (fun _ _ _ => 0) :=
    ⟨⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
      fun _ _ _ => by ring, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      integrableOn_zero, integrableOn_zero, integrableOn_zero, integrableOn_zero⟩⟩
  -- Equal spectra a.e. on `baseObsMeasure 0 U`!
  have hspec_eq : ∀ᵐ p ∂(baseObsMeasure 0 U),
      recoilSpectrumPhase (fun _ _ _ => 0) ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
      recoilSpectrumPhase (fun _ _ _ => 0) ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2 := by
    have hEpos_ae : ∀ᵐ p ∂(baseObsMeasure 0 U), 0 < p.1 := by
      have h0 : (volume.restrict (Set.Icc (0 : ℝ) U)) {0} = 0 := by
        rw [Measure.restrict_apply (MeasurableSet.singleton (0 : ℝ))]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      have hle : ∀ᵐ E ∂(volume.restrict (Set.Icc (0 : ℝ) U)), 0 < E := by
        have hmem := ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := U))
        have hne0 : ∀ᵐ E ∂(volume.restrict (Set.Icc (0 : ℝ) U)), E ≠ 0 := by
          rw [ae_iff]; simp [h0]
        filter_upwards [hmem, hne0] with E hE hne
        exact lt_of_le_of_ne hE.1 hne.symm
      exact Measure.quasiMeasurePreserving_fst.ae hle
    filter_upwards [hEpos_ae] with p hE
    simp only [recoilSpectrumPhase, zero_add]
    let c := twoCycleVel cfg p.2.1 p.2.2
    have hKmeas : Measurable (fun q : ℝ × Vec3 => recoilKernel p.1 (q.1 * ‖q.2 - c‖ ^ 2)) := by
      unfold recoilKernel
      have hq : Measurable (fun q : ℝ × Vec3 => q.1 * ‖q.2 - c‖ ^ 2) :=
        measurable_fst.mul ((measurable_snd.sub measurable_const).norm.pow_const 2)
      have hset : MeasurableSet {q : ℝ × Vec3 | 0 < q.1 * ‖q.2 - c‖ ^ 2 ∧ 0 < p.1 ∧ p.1 ≤ q.1 * ‖q.2 - c‖ ^ 2} := by
        have heq : {q : ℝ × Vec3 | 0 < q.1 * ‖q.2 - c‖ ^ 2 ∧ 0 < p.1 ∧ p.1 ≤ q.1 * ‖q.2 - c‖ ^ 2} =
            {q : ℝ × Vec3 | 0 < q.1 * ‖q.2 - c‖ ^ 2} ∩
              ({q : ℝ × Vec3 | 0 < p.1} ∩ {q : ℝ × Vec3 | p.1 ≤ q.1 * ‖q.2 - c‖ ^ 2}) := rfl
        rw [heq]
        exact (measurableSet_lt measurable_const hq).inter
          ((measurableSet_lt measurable_const measurable_const).inter
            (measurableSet_le measurable_const hq))
      exact Measurable.ite hset (hq.sqrt.inv) measurable_const
    have hK_bdd : ∀ q : ℝ × Vec3, ‖recoilKernel p.1 (q.1 * ‖q.2 - c‖ ^ 2)‖ ≤ (Real.sqrt p.1)⁻¹ := by
      intro q; unfold recoilKernel
      split_ifs with hcond
      · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_anti₀ (Real.sqrt_pos.mpr hE) (Real.sqrt_le_sqrt hcond.2.2)
      · simp [inv_nonneg, Real.sqrt_nonneg]
    have hK_int : ∀ (ν : Measure (ℝ × Vec3)), [IsFiniteMeasure ν] →
        Integrable (fun q : ℝ × Vec3 => recoilKernel p.1 (q.1 * ‖q.2 - c‖ ^ 2)) ν := fun ν _ =>
      Integrable.mono' (integrable_const _) hKmeas.aestronglyMeasurable (ae_of_all _ hK_bdd)
    have : IsFiniteMeasure (μ₁.map fromFin4) := Measure.isFiniteMeasure_map μ₁ fromFin4
    have : IsFiniteMeasure (μ₂.map fromFin4) := Measure.isFiniteMeasure_map μ₂ fromFin4
    rw [integral_add_measure (hK_int (M_rem.prod π)) (hK_int (μ₁.map fromFin4)),
      integral_add_measure (hK_int (M_rem.prod π)) (hK_int (μ₂.map fromFin4))]
    congr 1
    rw [integral_map hfrom_meas.aemeasurable hKmeas.aestronglyMeasurable,
      integral_map hfrom_meas.aemeasurable hKmeas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hf1_meas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hf2_meas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have h1 : ∫ x, (ENNReal.ofReal (f₁ x)).toReal • recoilKernel p.1 ((fromFin4 x).1 * ‖(fromFin4 x).2 - c‖ ^ 2) =
        ∫ x, recoilKernel p.1 (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * f₁ x :=
      integral_congr_ae (ae_of_all _ fun x => by
        dsimp only; rw [ENNReal.toReal_ofReal (hf1_nn x), smul_eq_mul, mul_comm]; rfl)
    have h2 : ∫ x, (ENNReal.ofReal (f₂ x)).toReal • recoilKernel p.1 ((fromFin4 x).1 * ‖(fromFin4 x).2 - c‖ ^ 2) =
        ∫ x, recoilKernel p.1 (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * f₂ x :=
      integral_congr_ae (ae_of_all _ fun x => by
        dsimp only; rw [ENNReal.toReal_ofReal (hf2_nn x), smul_eq_mul, mul_comm]; rfl)
    rw [h1, h2]
    have hInt1 : Integrable (fun x => recoilKernel p.1 (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * f₁ x) volume :=
      Integrable.mono' (hf1_int.const_mul (Real.sqrt p.1)⁻¹)
        ((hKmeas.comp hfrom_meas).aestronglyMeasurable.mul hf1_int.aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [norm_mul, Real.norm_of_nonneg (hf1_nn x)]
          exact mul_le_mul_of_nonneg_right (hK_bdd (fromFin4 x)) (hf1_nn x))
    have hInt2 : Integrable (fun x => recoilKernel p.1 (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * (t_sc * τ x)) volume :=
      Integrable.mono' (((hτ_cont.integrable_of_hasCompactSupport hτ_supp).const_mul t_sc).norm.const_mul (Real.sqrt p.1)⁻¹)
        ((hKmeas.comp hfrom_meas).aestronglyMeasurable.mul (continuous_const.mul hτ_cont).aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hK_bdd (fromFin4 x)) (norm_nonneg _))
    have hrew : (fun x => recoilKernel p.1 (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * f₂ x) =
        fun x => recoilKernel p.1 (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * f₁ x +
          recoilKernel p.1 (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * (t_sc * τ x) := by
      funext x; by_cases hx : x ∈ B <;> simp [f₁, f₂, hx, hτ_out, mul_add]
    have hzero_τ : ∫ x, recoilKernel p.1 (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * (t_sc * τ x) = 0 := by
      have hpull : (fun x => recoilKernel p.1 (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * (t_sc * τ x)) =
          fun x => t_sc * (recoilKernel p.1 (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * τ x) := by
        funext x; ring
      rw [hpull, integral_const_mul,
        (hadj χ hχ_sm hχ_cs hχ_sub).2 c ⟨(p.2.1, p.2.2), rfl⟩ p.1 hE, mul_zero]
    rw [hrew, integral_add hInt1 hInt2, hzero_τ, add_zero]
  -- Automatic marginal equality `ρ₂.map Prod.fst = M` via Theorem 2(1)!
  have hρ2_marg : ρ₂.map Prod.fst = M := by
    have h1 := thm2_part1 cfg Mclock lamMin lamMax V U ρ₁ ρ₂ (fun _ _ _ => 0) (fun _ _ _ => 0)
      hlamMin hlam hV hU hMclock hρ₁ hρ₂ hB0 hB0 hspec_eq
    rw [← h1, hρ1_marg]
  -- Apply injectivity on the fiber `M` to get `ρ₁ = ρ₂`, hence `μ₁.map fromFin4 = μ₂.map fromFin4`!
  have hρ_eq : ρ₁ = ρ₂ := hinj ρ₁ ρ₂ (fun _ _ _ => 0) (fun _ _ _ => 0)
    hρ₁ hρ₂ hρ1_marg hρ2_marg hB0 hB0 hspec_eq
  -- Contradict `ρ₁ = ρ₂` on an open subset `U₀ ⊆ B` where `τ` has strict sign!
  have hex : ∃ x₀, τ x₀ ≠ 0 := by by_contra hall; push Not at hall; exact hτ_ne (funext hall)
  obtain ⟨x₀, hτx₀⟩ := hex
  have hx₀B : x₀ ∈ B := by by_contra hnot; exact hτx₀ (hτ_out x₀ hnot)
  have hU_ex : ∃ U₀ : Set (Fin 4 → ℝ), IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ B ∧
      ((∀ y ∈ U₀, 0 < τ y) ∨ (∀ y ∈ U₀, τ y < 0)) := by
    rcases lt_or_gt_of_ne hτx₀ with hneg | hpos
    · exact ⟨B ∩ τ ⁻¹' Set.Iio 0, hBopen.inter (isOpen_Iio.preimage hτ_cont), ⟨hx₀B, hneg⟩,
        Set.inter_subset_left, Or.inr fun y hy => hy.2⟩
    · exact ⟨B ∩ τ ⁻¹' Set.Ioi 0, hBopen.inter (isOpen_Ioi.preimage hτ_cont), ⟨hx₀B, hpos⟩,
        Set.inter_subset_left, Or.inl fun y hy => hy.2⟩
  obtain ⟨U₀, hUopen, hx₀U, hUB, hsign⟩ := hU_ex
  have hto_from : ∀ x : Fin 4 → ℝ, toFin4 (fromFin4 x) = x := by
    intro x; ext i; fin_cases i <;> rfl
  have hto_meas : Measurable toFin4 :=
    Measurable.of_eval fun i => by
      fin_cases i
      · exact measurable_fst
      · exact ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_snd).measurable
      · exact ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_snd).measurable
      · exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_snd).measurable
  have hμ_eq_U : μ₁ U₀ = μ₂ U₀ := by
    have hmap_add : (M_rem.prod π).map toFin4 U₀ + μ₁ U₀ = (M_rem.prod π).map toFin4 U₀ + μ₂ U₀ := by
      have h1 := congr_arg (fun m : Measure (ℝ × Vec3) => m.map toFin4 U₀) hρ_eq
      have hside : ∀ (μ : Measure (Fin 4 → ℝ)),
          (M_rem.prod π + μ.map fromFin4).map toFin4 U₀ = (M_rem.prod π).map toFin4 U₀ + μ U₀ := by
        intro μ
        rw [Measure.map_add _ _ hto_meas, Measure.add_apply, Measure.map_map hto_meas hfrom_meas]
        have hid : toFin4 ∘ fromFin4 = id := funext hto_from
        rw [hid, Measure.map_id]
      rwa [hside μ₁, hside μ₂] at h1
    have : IsFiniteMeasure ((M_rem.prod π).map toFin4) := Measure.isFiniteMeasure_map _ _
    exact (ENNReal.add_right_inj (measure_ne_top ((M_rem.prod π).map toFin4) U₀)).mp hmap_add
  have hμU := congr_arg ENNReal.toReal hμ_eq_U
  have htoReal : ∀ (μ : Measure (Fin 4 → ℝ)) (f : (Fin 4 → ℝ) → ℝ),
      μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) →
      (∀ x, 0 ≤ f x) → Integrable f volume →
      (μ U₀).toReal = ∫ x in U₀, f x := by
    intro μ f hμ hfnn hfint
    rw [hμ, withDensity_apply _ hUopen.measurableSet,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hfnn) hfint.aestronglyMeasurable.restrict]
  rw [htoReal μ₁ f₁ rfl hf1_nn hf1_int, htoReal μ₂ f₂ rfl hf2_nn hf2_int] at hμU
  have hτU_zero : ∫ x in U₀, τ x = 0 := by
    have hrew : ∀ x ∈ U₀, f₂ x = f₁ x + t_sc * τ x := fun x hx => by simp [f₁, f₂, hUB hx]
    have h1 : ∫ x in U₀, f₂ x = ∫ x in U₀, (f₁ x + t_sc * τ x) :=
      setIntegral_congr_fun hUopen.measurableSet hrew
    rw [h1, integral_add hf1_int.integrableOn
      ((hτ_cont.integrable_of_hasCompactSupport hτ_supp).const_mul t_sc).integrableOn,
      integral_const_mul] at hμU
    have hmul0 : t_sc * ∫ x in U₀, τ x = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left ht_pos.ne'
  have hUpos : 0 < volume U₀ := hUopen.measure_pos volume ⟨x₀, hx₀U⟩
  rcases hsign with hpos | hneg
  · have hpos_int : 0 < ∫ x in U₀, τ x :=
      (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hUopen.measurableSet fun y hy => (hpos y hy).le)
        (hτ_cont.integrable_of_hasCompactSupport hτ_supp).integrableOn).mpr (by
          have : Function.support τ ∩ U₀ = U₀ :=
            Set.inter_eq_right.mpr fun y hy => (hpos y hy).ne'
          rw [this]; exact hUpos)
    linarith
  · have hpos_int : 0 < ∫ x in U₀, (- τ) x :=
      (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hUopen.measurableSet fun y hy => by
          change 0 ≤ -τ y; linarith [hneg y hy])
        (hτ_cont.integrable_of_hasCompactSupport hτ_supp).neg.integrableOn).mpr (by
          have : Function.support (-τ) ∩ U₀ = U₀ :=
            Set.inter_eq_right.mpr fun y hy => by simp [(hneg y hy).ne]
          rw [this]; exact hUpos)
    change 0 < ∫ x in U₀, (- τ x) at hpos_int
    rw [integral_neg] at hpos_int
    linarith

/-- Proposition 1 (Fixed-Marginal Fiber Dichotomy and Universal Background Recovery, Eqs. (7)--(9)). -/
theorem prop1_fixed_marginal_fiber_dichotomy :
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V U : ℝ)
        (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V →
      lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock →
      IsCompactJointMeasure lamMin lamMax V ρ₁ →
      IsCompactJointMeasure lamMin lamMax V ρ₂ →
      AdditivePeriodicBg Mclock 0 U B₁ →
      AdditivePeriodicBg Mclock 0 U B₂ →
      (∀ᵐ p ∂(baseObsMeasure 0 U),
        recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      ρ₁.map Prod.fst = ρ₂.map Prod.fst ∧
      (∀ᵐ p ∂(baseObsMeasure 0 U), B₁ p.1 p.2.1 p.2.2 = B₂ p.1 p.2.1 p.2.2)) ∧
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V U : ℝ) (M : Measure ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V →
      lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock →
      IsFiniteMeasure M → M (Set.Icc lamMin lamMax)ᶜ = 0 →
      ((∀ (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
          IsCompactJointMeasure lamMin lamMax V ρ₁ →
          IsCompactJointMeasure lamMin lamMax V ρ₂ →
          ρ₁.map Prod.fst = M → ρ₂.map Prod.fst = M →
          AdditivePeriodicBg Mclock 0 U B₁ →
          AdditivePeriodicBg Mclock 0 U B₂ →
          (∀ᵐ p ∂(baseObsMeasure 0 U),
            recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
            recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
          ρ₁ = ρ₂) ↔
       ¬ ∃ (u v ε : ℝ), lamMin ≤ u ∧ u < v ∧ v ≤ lamMax ∧ 0 < ε ∧
          ENNReal.ofReal ε • volume.restrict (Set.Ioo u v) ≤ M)) :=
  ⟨prop1_part1_bg_recovery,
   fun cfg Mclock lamMin lamMax V U M hlamMin hlam hV hU hMclock hMfin hMsupp =>
     ⟨prop1_part2_converse cfg Mclock lamMin lamMax V U M hlamMin hlam hV hU hMclock hMfin hMsupp,
      prop1_part2_forward cfg Mclock lamMin lamMax V U M hlamMin hlam hV hU hMclock hMfin⟩⟩

end DarkMatterRotation
