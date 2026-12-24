/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DarkMatterRotation.ModelAndMoments
public import DarkMatterRotation.TwoCycleIdentifiability

/-!
# Theorem 3: algebraic surfaces and local annihilators

Proves `thm3_algebraic_surface_dichotomy`: the equivalence, the operator `L_G` of Eq. (5) with its
action Eq. (6) and its adjoint, the ideal of the two-cycle surface and the bound `8 ≤ N`.
-/

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators Classical
open MeasureTheory

/-! ## 1. Polynomial Nonvanishing on Open Sets and Part (3b) -/

/-- A univariate real polynomial vanishing on a nonempty open interval is zero. -/
lemma poly_eq_zero_of_vanishes_on_Ioo {a b : ℝ} (hab : a < b) (p : Polynomial ℝ)
    (hp : ∀ x ∈ Set.Ioo a b, p.eval x = 0) : p = 0 := by
  by_contra hne
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  have hsub : Set.Ioo a b ⊆ (p.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hp x hx
  exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)

/-- A multivariate real polynomial in `n` variables vanishing on an open product box is zero. -/
lemma mvPoly_eq_zero_of_vanishes_on_box :
    ∀ {n : ℕ} (a b : Fin n → ℝ), (∀ i, a i < b i) → ∀ (p : MvPolynomial (Fin n) ℝ),
      (∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Ioo (a i) (b i)) → MvPolynomial.eval x p = 0) →
      p = 0
  | 0, _, _, _, p, hp => by
    have h0 := hp Fin.elim0 (fun i => Fin.elim0 i)
    have hconst : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
      have heq := MvPolynomial.eq_C_of_isEmpty p
      rw [heq, MvPolynomial.eval_C]
    rw [hconst, h0, map_zero]
  | n + 1, a, b, hab, p, hp => by
    let e := MvPolynomial.finSuccEquiv ℝ n
    have hcoeff : ∀ k : ℕ, (e p).coeff k = 0 := by
      intro k
      apply mvPoly_eq_zero_of_vanishes_on_box (fun i : Fin n => a i.succ)
        (fun i : Fin n => b i.succ) (fun i => hab i.succ)
      intro y hy
      let q : Polynomial ℝ := (e p).map (MvPolynomial.eval y)
      have hq0 : q = 0 := by
        apply poly_eq_zero_of_vanishes_on_Ioo (hab 0)
        intro t ht
        have hx : ∀ i : Fin (n + 1), Fin.cons (α := fun _ => ℝ) t y i ∈ Set.Ioo (a i) (b i) :=
          Fin.cases (motive := fun i => Fin.cons (α := fun _ => ℝ) t y i ∈ Set.Ioo (a i) (b i)) ht hy
        have hval := hp (Fin.cons (α := fun _ => ℝ) t y) hx
        have heval : q.eval t = MvPolynomial.eval (Fin.cons (α := fun _ => ℝ) t y) p := by
          simp [q, e, MvPolynomial.eval_eq_eval_mv_eval']
        rw [heval, hval]
      have hck : q.coeff k = 0 := by rw [hq0, Polynomial.coeff_zero]
      simpa [q, Polynomial.coeff_map] using hck
    have hep : e p = 0 := Polynomial.ext hcoeff
    exact e.injective (by simpa using hep)

/-- A multivariate real polynomial vanishing on a nonempty open subset of `Fin n → ℝ` is zero. -/
lemma mvPoly_eq_zero_of_vanishes_on_open {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ x ∈ U, MvPolynomial.eval x p = 0) : p = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  apply mvPoly_eq_zero_of_vanishes_on_box (fun i => x₀ i - ε / 2) (fun i => x₀ i + ε / 2)
    (fun i => by linarith)
  intro x hx
  apply hp x
  apply hball
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_lt]
  have hi := hx i
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- Two real multivariate polynomials with identical evaluations everywhere are equal. -/
lemma mvPoly_ext_eval {n : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (h : ∀ x : Fin n → ℝ, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  apply sub_eq_zero.mp
  exact mvPoly_eq_zero_of_vanishes_on_open isOpen_univ ⟨0, trivial⟩ (p - q) fun x _ => by
    simp [h x]

/-- A 3-variable real polynomial vanishing on a nonempty open subset of `Vec3` is zero. -/
lemma mvPoly_eq_zero_of_vanishes_on_open_vec3 {U : Set Vec3} (hU : IsOpen U) (hne : U.Nonempty)
    (G : MvPolynomial (Fin 3) ℝ) (hG : VanishesOnSet G U) : G = 0 := by
  let V : Set (Fin 3 → ℝ) := (WithLp.toLp 2) ⁻¹' U
  have hVopen : IsOpen V := hU.preimage (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
  obtain ⟨c₀, hc₀⟩ := hne
  have hVne : V.Nonempty := ⟨c₀.ofLp, by simpa [V] using hc₀⟩
  exact mvPoly_eq_zero_of_vanishes_on_open hVopen hVne G fun x hx => hG (WithLp.toLp 2 x) hx

/-- Part (3b) of Theorem 3: any `C¹` map `φ : ℝ³ → ℝ³` with invertible derivative at one point
avoids every proper real algebraic surface. -/
lemma thm3_part3_three_cycle (φ : (Fin 3 → ℝ) → Vec3) (t0 : Fin 3 → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hinv : (fderiv ℝ φ t0).IsInvertible)
    (G : MvPolynomial (Fin 3) ℝ) (hG : VanishesOnSet G (Set.range φ)) : G = 0 := by
  have hstrict : HasStrictFDerivAt φ (fderiv ℝ φ t0) t0 :=
    hφ.contDiffAt.hasStrictFDerivAt (by norm_num)
  obtain ⟨e, he⟩ := hinv
  have hstrict' : HasStrictFDerivAt φ (e : (Fin 3 → ℝ) →L[ℝ] Vec3) t0 := by
    rwa [← he] at hstrict
  let f := hstrict'.toOpenPartialHomeomorph φ
  have hopen : IsOpen f.target := f.open_target
  have hmem : φ t0 ∈ f.target := hstrict'.image_mem_toOpenPartialHomeomorph_target
  have hsub : f.target ⊆ Set.range φ := by
    intro y hy
    refine ⟨f.symm y, ?_⟩
    have := f.right_inv hy
    simpa [f, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using this
  exact mvPoly_eq_zero_of_vanishes_on_open_vec3 hopen ⟨φ t0, hmem⟩ G fun c hc => hG c (hsub hc)

/-! ## 2. 3D Polynomial Harmonic Decomposition & Weyl Commutator Identities -/

/-- The 3D Euclidean quadratic form `Q = X₀² + X₁² + X₂²`. -/
noncomputable def Q3 : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2

/-- Coordinate partial derivative on `MvPolynomial (Fin 3) ℝ` as an `ℝ`-linear endomorphism. -/
noncomputable def pderiv3 (i : Fin 3) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.pderiv i).toLinearMap

lemma pderiv3_comm (i j : Fin 3) (f : MvPolynomial (Fin 3) ℝ) :
    pderiv3 i (pderiv3 j f) = pderiv3 j (pderiv3 i f) := by
  change MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
    MvPolynomial.pderiv j (MvPolynomial.pderiv i f)
  ext s
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 : (s + Finsupp.single i 1 : Fin 3 →₀ ℕ) j = s j := by
      simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
    have h2 : (s + Finsupp.single j 1 : Fin 3 →₀ ℕ) i = s i := by
      simp [Finsupp.single_eq_of_ne hij]
    rw [h1, h2, add_right_comm]
    ring

/-- Polynomial Laplacian `Δ = ∂₀² + ∂₁² + ∂₂²` on `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def laplacian3Poly :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, (pderiv3 i).comp (pderiv3 i)

lemma laplacian3Poly_apply (f : MvPolynomial (Fin 3) ℝ) :
    laplacian3Poly f = ∑ i : Fin 3, pderiv3 i (pderiv3 i f) := by
  simp [laplacian3Poly]

lemma laplacian3Poly_comm_pderiv3 (i : Fin 3) (f : MvPolynomial (Fin 3) ℝ) :
    laplacian3Poly (pderiv3 i f) = pderiv3 i (laplacian3Poly f) := by
  simp only [laplacian3Poly_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv3_comm j i, pderiv3_comm j i]

/-- Multi-index partial derivative `∂^α` on `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def pderiv3Multi (α : Fin 3 →₀ ℕ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  ((pderiv3 0) ^ (α 0)).comp (((pderiv3 1) ^ (α 1)).comp ((pderiv3 2) ^ (α 2)))

lemma pderiv3_pow_comm (i j : Fin 3) (m n : ℕ) (f : MvPolynomial (Fin 3) ℝ) :
    ((pderiv3 i) ^ m) (((pderiv3 j) ^ n) f) = ((pderiv3 j) ^ n) (((pderiv3 i) ^ m) f) := by
  induction m generalizing n f with
  | zero => simp
  | succ m hm =>
    rw [pow_succ', Module.End.mul_apply, hm]
    induction n generalizing f with
    | zero => simp
    | succ n hn =>
      rw [pow_succ', Module.End.mul_apply, pderiv3_comm, hn]
      simp [Module.End.mul_apply]

lemma pderiv3Multi_add (α β : Fin 3 →₀ ℕ) (f : MvPolynomial (Fin 3) ℝ) :
    pderiv3Multi (α + β) f = pderiv3Multi α (pderiv3Multi β f) := by
  simp only [pderiv3Multi, Finsupp.add_apply, pow_add, LinearMap.comp_apply, Module.End.mul_apply]
  have h1 := pderiv3_pow_comm 0 1 (β 0) (α 1)
    (((pderiv3 1) ^ β 1) (((pderiv3 2) ^ α 2) (((pderiv3 2) ^ β 2) f)))
  have h2 := pderiv3_pow_comm 1 2 (β 1) (α 2) (((pderiv3 2) ^ β 2) f)
  have h3 := pderiv3_pow_comm 0 2 (β 0) (α 2)
    (((pderiv3 1) ^ β 1) (((pderiv3 2) ^ β 2) f))
  rw [h1, h2, h3]

lemma pderiv3Multi_zero : pderiv3Multi 0 = LinearMap.id := by
  ext f; simp [pderiv3Multi]

lemma pderiv3Multi_single (i : Fin 3) : pderiv3Multi (Finsupp.single i 1) = pderiv3 i := by
  fin_cases i <;> ext f <;> simp [pderiv3Multi]

/-- Constant-coefficient differential operator `P(∂)` acting on `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def diffOp3 (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  ∑ α ∈ P.support, P.coeff α • pderiv3Multi α

lemma diffOp3_eq_sum {P : MvPolynomial (Fin 3) ℝ} {s : Finset (Fin 3 →₀ ℕ)} (hs : P.support ⊆ s) :
    diffOp3 P = ∑ α ∈ s, P.coeff α • pderiv3Multi α := by
  unfold diffOp3
  refine Finset.sum_subset hs fun α _ hα => ?_
  simp [MvPolynomial.notMem_support_iff.mp hα]

lemma diffOp3_add (P R : MvPolynomial (Fin 3) ℝ) :
    diffOp3 (P + R) = diffOp3 P + diffOp3 R := by
  let s := P.support ∪ R.support
  rw [diffOp3_eq_sum (MvPolynomial.support_add.trans (Finset.Subset.refl s)),
    diffOp3_eq_sum Finset.subset_union_left, diffOp3_eq_sum Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]

lemma diffOp3_smul (a : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    diffOp3 (a • P) = a • diffOp3 P := by
  rw [diffOp3_eq_sum MvPolynomial.support_smul, diffOp3, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

lemma diffOp3_C (a : ℝ) : diffOp3 (MvPolynomial.C a) = a • LinearMap.id := by
  by_cases ha : a = 0
  · subst ha; simp [diffOp3]
  · rw [diffOp3_eq_sum (s := {0}) (by simp [MvPolynomial.support_C, ha])]
    simp [pderiv3Multi_zero]

lemma diffOp3_monomial (α : Fin 3 →₀ ℕ) (a : ℝ) :
    diffOp3 (MvPolynomial.monomial α a) = a • pderiv3Multi α := by
  by_cases ha : a = 0
  · subst ha; simp [diffOp3]
  · rw [diffOp3_eq_sum (s := {α}) (by simp [MvPolynomial.support_monomial, ha])]
    simp

lemma diffOp3_X (i : Fin 3) : diffOp3 (MvPolynomial.X i) = pderiv3 i := by
  rw [MvPolynomial.X, diffOp3_monomial, one_smul, pderiv3Multi_single]

lemma diffOp3_mul (P R : MvPolynomial (Fin 3) ℝ) :
    diffOp3 (P * R) = (diffOp3 P).comp (diffOp3 R) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, diffOp3_add, diffOp3_add, LinearMap.add_comp, hp, hq]
  | monomial α a =>
    induction R using MvPolynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, diffOp3_add, diffOp3_add, LinearMap.comp_add, hp, hq]
    | monomial β b =>
      rw [MvPolynomial.monomial_mul_monomial, diffOp3_monomial, diffOp3_monomial, diffOp3_monomial]
      ext f
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, pderiv3Multi_add, smul_smul,
        mul_comm]

lemma diffOp3_Q3 : diffOp3 Q3 = laplacian3Poly := by
  simp only [Q3, diffOp3_add, sq, diffOp3_mul, diffOp3_X, laplacian3Poly, Fin.sum_univ_three]

/-- Action of `(pderiv3 i)^m` on a monomial. -/
lemma pderiv3_pow_monomial (i : Fin 3) (m : ℕ) (β : Fin 3 →₀ ℕ) (b : ℝ) :
    ((pderiv3 i) ^ m) (MvPolynomial.monomial β b) =
      if m ≤ β i then
        MvPolynomial.monomial (β - Finsupp.single i m) (b * ((β i).descFactorial m : ℝ))
      else 0 := by
  induction m generalizing β b with
  | zero => simp
  | succ m hm =>
    rw [pow_succ', Module.End.mul_apply, hm]
    split_ifs with h1 h2
    · change MvPolynomial.pderiv i _ = _
      rw [MvPolynomial.pderiv_monomial]
      have hsub : (β - Finsupp.single i m : Fin 3 →₀ ℕ) i = β i - m := by simp
      rw [hsub]
      refine congr_arg₂ (fun (u : Fin 3 →₀ ℕ) (v : ℝ) => MvPolynomial.monomial u v) ?_ ?_
      · ext k
        by_cases hk : k = i
        · subst hk; simp; omega
        · simp [Finsupp.single_eq_of_ne hk]
      · rw [Nat.descFactorial_succ]
        push_cast
        ring
    · change MvPolynomial.pderiv i _ = _
      rw [MvPolynomial.pderiv_monomial]
      have hsub : (β - Finsupp.single i m : Fin 3 →₀ ℕ) i = 0 := by simp; omega
      rw [hsub]
      simp
    · exfalso; omega
    · simp

lemma constantCoeff_pderiv3Multi_monomial (α β : Fin 3 →₀ ℕ) (b : ℝ) :
    MvPolynomial.constantCoeff (pderiv3Multi α (MvPolynomial.monomial β b)) =
      if α = β then b * ∏ i : Fin 3, ((α i).factorial : ℝ) else 0 := by
  simp only [pderiv3Multi, LinearMap.comp_apply]
  rw [pderiv3_pow_monomial]
  by_cases h2 : α 2 ≤ β 2
  · rw [ite_eq_left h2, pderiv3_pow_monomial]
    have h1eq : (β - Finsupp.single (2 : Fin 3) (α 2) : Fin 3 →₀ ℕ) 1 = β 1 := by simp
    by_cases h1 : α 1 ≤ β 1
    · rw [ite_eq_left (by omega), pderiv3_pow_monomial]
      have h0eq : (β - Finsupp.single (2 : Fin 3) (α 2) - Finsupp.single (1 : Fin 3) (α 1) :
          Fin 3 →₀ ℕ) 0 = β 0 := by simp
      by_cases h0 : α 0 ≤ β 0
      · rw [ite_eq_left (by omega), h0eq, h1eq, MvPolynomial.constantCoeff_monomial]
        have hiff : β - Finsupp.single (2 : Fin 3) (α 2) - Finsupp.single (1 : Fin 3) (α 1) -
            Finsupp.single (0 : Fin 3) (α 0) = 0 ↔ α = β := by
          constructor
          · intro h
            ext i
            have hi := Finsupp.ext_iff.mp h i
            fin_cases i <;> simp at hi ⊢ <;> omega
          · rintro rfl
            ext i
            fin_cases i <;> simp
        by_cases heq : α = β
        · subst heq
          rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl]
          simp only [Fin.prod_univ_three, Nat.descFactorial_self]
          ring
        · rw [ite_eq_right (fun h => heq (hiff.mp h)), ite_eq_right heq]
      · rw [ite_eq_right (by omega), map_zero (f := MvPolynomial.constantCoeff), ite_eq_right]
        intro heq; subst heq; omega
    · rw [ite_eq_right (by omega), map_zero, map_zero (f := MvPolynomial.constantCoeff), ite_eq_right]
      intro heq; subst heq; omega
  · rw [ite_eq_right h2]
    change MvPolynomial.constantCoeff (((pderiv3 0) ^ α 0) (((pderiv3 1) ^ α 1) 0)) = _
    rw [LinearMap.map_zero, LinearMap.map_zero, map_zero, ite_eq_right]
    intro heq; subst heq; omega

/-- The Fischer inner product `⟨P, R⟩_F = (P(∂) R)(0)` on `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def fischerInner3 (P R : MvPolynomial (Fin 3) ℝ) : ℝ :=
  MvPolynomial.constantCoeff (diffOp3 P R)

lemma fischerInner3_eq_sum (P R : MvPolynomial (Fin 3) ℝ) :
    fischerInner3 P R =
      ∑ α ∈ P.support, P.coeff α * R.coeff α * ∏ i : Fin 3, ((α i).factorial : ℝ) := by
  unfold fischerInner3 diffOp3
  simp only [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [LinearMap.smul_apply, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
    MvPolynomial.constantCoeff_C]
  have hR : R = ∑ β ∈ R.support, MvPolynomial.monomial β (R.coeff β) := (MvPolynomial.as_sum R)
  conv_lhs => rw [hR]
  rw [map_sum, map_sum]
  simp_rw [constantCoeff_pderiv3Multi_monomial]
  by_cases hmem : α ∈ R.support
  · rw [Finset.sum_eq_single α]
    · simp [mul_assoc]
    · intro β _ hβα; rw [ite_eq_right (Ne.symm hβα)]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · simp [MvPolynomial.notMem_support_iff.mp hmem]
    · intro β hβ
      rw [ite_eq_right]
      rintro rfl
      exact hmem hβ

lemma fischerInner3_self_pos {P : MvPolynomial (Fin 3) ℝ} (hP : P ≠ 0) :
    0 < fischerInner3 P P := by
  rw [fischerInner3_eq_sum]
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  refine Finset.sum_pos (fun α hα => ?_) hne
  have hc : P.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  have hfac : 0 < ∏ i : Fin 3, ((α i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsq : 0 < P.coeff α * P.coeff α := mul_self_pos.mpr hc
  exact mul_pos hsq hfac

lemma fischerInner3_mul_Q3 (P R : MvPolynomial (Fin 3) ℝ) :
    fischerInner3 (Q3 * P) R = fischerInner3 P (laplacian3Poly R) := by
  unfold fischerInner3
  rw [mul_comm Q3 P, diffOp3_mul, LinearMap.comp_apply, diffOp3_Q3]

/-- `Q3` is homogeneous of degree 2. -/
lemma isHomogeneous_Q3 : Q3.IsHomogeneous 2 := by
  unfold Q3
  refine ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).pow 2).add ?_ |>.add ?_
  · exact (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).pow 2
  · exact (MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)).pow 2

lemma Q3_ne_zero : Q3 ≠ 0 := by
  intro h
  have := congr_arg (MvPolynomial.eval ![1, 0, 0]) h
  simp [Q3] at this

lemma isHomogeneous_zero_eq_C {P : MvPolynomial (Fin 3) ℝ} (hP : P.IsHomogeneous 0) :
    P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
  rw [MvPolynomial.constantCoeff_eq, ← MvPolynomial.totalDegree_eq_zero_iff_eq_C]
  exact Nat.eq_zero_of_le_zero hP.totalDegree_le

lemma isHomogeneous_pderiv3 {m : ℕ} (i : Fin 3) {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous (m + 1)) : (pderiv3 i P).IsHomogeneous m := by
  intro s hs
  rw [show pderiv3 i P = MvPolynomial.pderiv i P from rfl, MvPolynomial.coeff_pderiv] at hs
  have hc : P.coeff (s + Finsupp.single i 1) ≠ 0 := by
    intro h0; simp [h0] at hs
  have hdeg := hP hc
  rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (by intros; ring)] at hdeg
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum_single_index] at hdeg ⊢
  omega

lemma isHomogeneous_laplacian3Poly {m : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous (m + 2)) : (laplacian3Poly P).IsHomogeneous m := by
  rw [laplacian3Poly_apply]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
    isHomogeneous_pderiv3 i (isHomogeneous_pderiv3 i hP)

/-- Helper: `MvPolynomial.homogeneousSubmodule (Fin 3) ℝ k` is finite-dimensional over `ℝ`. -/
lemma finiteDimensional_homogeneousSubmodule3 (k : ℕ) :
    FiniteDimensional ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ k) := by
  let s : Finset (Fin 3 →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin 3 => Finset.range (k + 1)).image
      (fun f : Fin 3 → ℕ => Finsupp.equivFunOnFinite.symm f)
  have hle : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ k ≤
      Submodule.span ℝ ((fun d => MvPolynomial.monomial d (1 : ℝ)) '' (s : Set _)) := by
    intro f hf
    rw [MvPolynomial.as_sum f]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hmem : d ∈ s := by
      simp only [s, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
      have hdeg := hf (MvPolynomial.mem_support_iff.mp hd)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
      refine ⟨fun i => d i, fun i => ?_, by ext i; rfl⟩
      have hle_i : d i ≤ ∑ j : Fin 3, d j :=
        Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp only; omega
    rw [show MvPolynomial.monomial d (f.coeff d) =
        f.coeff d • MvPolynomial.monomial d (1 : ℝ) by simp [MvPolynomial.smul_monomial]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hmem, rfl⟩)
  have hfin : ((fun d : Fin 3 →₀ ℕ => MvPolynomial.monomial d (1 : ℝ)) '' (s : Set (Fin 3 →₀ ℕ))).Finite :=
    s.finite_toSet.image _
  have : FiniteDimensional ℝ
      (Submodule.span ℝ ((fun d : Fin 3 →₀ ℕ => MvPolynomial.monomial d (1 : ℝ)) '' (s : Set (Fin 3 →₀ ℕ)))) :=
    FiniteDimensional.span_of_finite ℝ hfin
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Every homogeneous polynomial `P` of degree `m` in `ℝ[x₀, x₁, x₂]` decomposes into
`∑_{2j ≤ m} Q3^j * H_j` with each `H_j` homogeneous of degree `m - 2j` and harmonic. -/
lemma exists_harmonic_decomp_homogeneous :
    ∀ (m : ℕ) (P : MvPolynomial (Fin 3) ℝ), P.IsHomogeneous m →
      ∃ H : ℕ → MvPolynomial (Fin 3) ℝ,
        (∀ j, (H j).IsHomogeneous (m - 2 * j)) ∧
        (∀ j, laplacian3Poly (H j) = 0) ∧
        P = ∑ j ∈ Finset.range (m / 2 + 1), Q3 ^ j * H j := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro P hP
    by_cases hm : m < 2
    · refine ⟨fun j => if j = 0 then P else 0, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = 0
        · subst hj; simpa using hP
        · simpa [hj] using MvPolynomial.isHomogeneous_zero (Fin 3) ℝ (m - 2 * j)
      · intro j
        by_cases hj : j = 0
        · subst hj
          simp only [↓reduceIte, laplacian3Poly_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          ext s
          rw [show pderiv3 i (pderiv3 i P) = MvPolynomial.pderiv i (MvPolynomial.pderiv i P) from rfl,
            MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
          have h0 : P.coeff (s + Finsupp.single i 1 + Finsupp.single i 1) = 0 := by
            by_contra hne
            have hdeg := hP hne
            simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
            set s' : Fin 3 →₀ ℕ := s + Finsupp.single i 1 + Finsupp.single i 1
            have hge : 2 ≤ s' i := by simp [s']
            have hle : s' i ≤ ∑ k : Fin 3, s' k :=
              Finset.single_le_sum (f := fun k => s' k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          simp [h0]
        · simp [hj]
      · have hdiv : m / 2 = 0 := by omega
        simp [hdiv]
    · push Not at hm
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      let V := MvPolynomial.homogeneousSubmodule (Fin 3) ℝ (n + 2)
      let W := MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n
      have : FiniteDimensional ℝ V := finiteDimensional_homogeneousSubmodule3 (n + 2)
      have : FiniteDimensional ℝ W := finiteDimensional_homogeneousSubmodule3 n
      let mulQ : W →ₗ[ℝ] V :=
        { toFun := fun w => ⟨Q3 * w.1, by
            rw [MvPolynomial.mem_homogeneousSubmodule]
            have := isHomogeneous_Q3.mul ((MvPolynomial.mem_homogeneousSubmodule n w.1).mp w.2)
            simpa [add_comm] using this⟩
          map_add' := fun x y => by ext; simp [mul_add]
          map_smul' := fun r x => by ext; simp }
      let lap : V →ₗ[ℝ] W :=
        { toFun := fun v => ⟨laplacian3Poly v.1,
            (MvPolynomial.mem_homogeneousSubmodule n _).mpr
              (isHomogeneous_laplacian3Poly ((MvPolynomial.mem_homogeneousSubmodule (n + 2) v.1).mp v.2))⟩
          map_add' := fun x y => by ext; simp
          map_smul' := fun r x => by ext; simp }
      have hmulQ_inj : Function.Injective mulQ := by
        intro x y hxy
        exact Subtype.ext (mul_left_cancel₀ Q3_ne_zero (congr_arg Subtype.val hxy))
      have hdisj : Disjoint (LinearMap.range mulQ) (LinearMap.ker lap) := by
        rw [Submodule.disjoint_def]
        intro v h1 h2
        obtain ⟨w, rfl⟩ := h1
        have hlap0 : laplacian3Poly (Q3 * w.1) = 0 := congr_arg Subtype.val h2
        by_contra hne
        have hval_ne : Q3 * w.1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
        have hpos := fischerInner3_self_pos hval_ne
        rw [fischerInner3_mul_Q3, hlap0] at hpos
        simp [fischerInner3] at hpos
      have htop : LinearMap.range mulQ ⊔ LinearMap.ker lap = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range mulQ) (LinearMap.ker lap)
        rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
        have hr1 : Module.finrank ℝ (LinearMap.range mulQ) = Module.finrank ℝ W :=
          LinearMap.finrank_range_of_inj hmulQ_inj
        have hr2 := LinearMap.finrank_range_add_finrank_ker lap
        have hr3 : Module.finrank ℝ (LinearMap.range lap) ≤ Module.finrank ℝ W :=
          Submodule.finrank_le _
        have hle : Module.finrank ℝ (LinearMap.range mulQ ⊔ LinearMap.ker lap : Submodule ℝ V) ≤
            Module.finrank ℝ V := Submodule.finrank_le _
        omega
      have hmem : (⟨P, (MvPolynomial.mem_homogeneousSubmodule (n + 2) P).mpr hP⟩ : V) ∈
          LinearMap.range mulQ ⊔ LinearMap.ker lap := by
        rw [htop]; trivial
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨w, rfl⟩ := hv1
      have hPeq : P = Q3 * w.1 + v2.1 := (congr_arg Subtype.val hv12).symm
      have hv2_harm : laplacian3Poly v2.1 = 0 := congr_arg Subtype.val hv2
      have hv2_hom : v2.1.IsHomogeneous (n + 2) :=
        (MvPolynomial.mem_homogeneousSubmodule (n + 2) v2.1).mp v2.2
      have hw_hom : w.1.IsHomogeneous n :=
        (MvPolynomial.mem_homogeneousSubmodule n w.1).mp w.2
      obtain ⟨Hw, hHw_hom, hHw_harm, hHw_eq⟩ := ih n (by omega) w.1 hw_hom
      refine ⟨fun j => match j with | 0 => v2.1 | j + 1 => Hw j, ?_, ?_, ?_⟩
      · intro j
        cases j with
        | zero => simpa using hv2_hom
        | succ j =>
          have hsub : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
          rw [hsub]; exact hHw_hom j
      · intro j
        cases j with
        | zero => exact hv2_harm
        | succ j => exact hHw_harm j
      · have hdiv : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
        rw [hdiv]
        let Hfun : ℕ → MvPolynomial (Fin 3) ℝ := fun j => match j with | 0 => v2.1 | j + 1 => Hw j
        change P = ∑ j ∈ Finset.range ((n / 2 + 1) + 1), Q3 ^ j * Hfun j
        have hstep : ∑ j ∈ Finset.range ((n / 2 + 1) + 1), Q3 ^ j * Hfun j =
            (∑ j ∈ Finset.range (n / 2 + 1), Q3 ^ (j + 1) * Hfun (j + 1)) + Q3 ^ 0 * Hfun 0 :=
          Finset.sum_range_succ' (fun j => Q3 ^ j * Hfun j) (n / 2 + 1)
        rw [hstep]
        simp only [Hfun, pow_zero, one_mul, hPeq, hHw_eq, Finset.mul_sum]
        have hsum_eq : ∑ j ∈ Finset.range (n / 2 + 1), Q3 * (Q3 ^ j * Hw j) =
            ∑ j ∈ Finset.range (n / 2 + 1), Q3 ^ (j + 1) * Hw j :=
          Finset.sum_congr rfl fun j _ => by rw [pow_succ', mul_assoc]
        rw [hsum_eq]

/-- Euler's homogeneous function identity on `MvPolynomial (Fin 3) ℝ`. -/
lemma euler_identity_homogeneous {m : ℕ} {P : MvPolynomial (Fin 3) ℝ} (hP : P.IsHomogeneous m) :
    ∑ i : Fin 3, MvPolynomial.X i * pderiv3 i P = (m : ℝ) • P := by
  ext s
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  have hterm : ∀ i : Fin 3,
      (MvPolynomial.X i * pderiv3 i P).coeff s = (s i : ℝ) * P.coeff s := by
    intro i
    change (MvPolynomial.X i * MvPolynomial.pderiv i P).coeff s = _
    rw [MvPolynomial.coeff_X_mul']
    by_cases hsi : s i = 0
    · have hnm : i ∉ s.support := by simp [hsi]
      rw [ite_eq_right hnm]; simp [hsi]
    · have hm : i ∈ s.support := Finsupp.mem_support_iff.mpr hsi
      rw [ite_eq_left hm, MvPolynomial.coeff_pderiv]
      have hadd : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
        ext k
        by_cases hk : k = i
        · subst hk; simp; omega
        · simp [Finsupp.single_eq_of_ne hk]
      have hsub : ((s - Finsupp.single i 1 : Fin 3 →₀ ℕ) i : ℝ) + 1 = (s i : ℝ) := by
        have hnat : (s - Finsupp.single i 1 : Fin 3 →₀ ℕ) i + 1 = s i := by simp; omega
        exact_mod_cast hnat
      rw [hadd, hsub, mul_comm]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hc : P.coeff s = 0
  · simp [hc]
  · have hdeg := hP hc
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
    norm_cast
    rw [hdeg]

/-- The 6-line Weyl commutator identity:
`Y(∂)(Q · f) = Q · Y(∂)f + 2 ∑ᵢ Xᵢ (∂ᵢY)(∂)f + (ΔY)(∂)f`. -/
lemma diffOp3_mul_Q3 (Y f : MvPolynomial (Fin 3) ℝ) :
    diffOp3 Y (Q3 * f) =
      Q3 * diffOp3 Y f +
      2 • ∑ i : Fin 3, MvPolynomial.X i * diffOp3 (pderiv3 i Y) f +
      diffOp3 (laplacian3Poly Y) f := by
  induction Y using MvPolynomial.induction_on with
  | C a =>
    have hlapC : laplacian3Poly (MvPolynomial.C a) = 0 := by simp [laplacian3Poly_apply, pderiv3]
    have hpdC : ∀ i : Fin 3, pderiv3 i (MvPolynomial.C a) = 0 := fun i => by simp [pderiv3]
    have hd0 : diffOp3 0 = 0 := by simp [diffOp3]
    simp [diffOp3_C, hlapC, hpdC, hd0]
  | add p q hp hq =>
    simp only [diffOp3_add, LinearMap.add_apply, map_add, hp, hq, mul_add, smul_add,
      Finset.sum_add_distrib]
    ring
  | mul_X p k ih =>
    rw [mul_comm p (MvPolynomial.X k), diffOp3_mul, LinearMap.comp_apply, diffOp3_X, ih]
    have hQk : pderiv3 k Q3 = 2 • MvPolynomial.X k := by
      change MvPolynomial.pderiv k (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) = _
      fin_cases k <;> simp [MvPolynomial.pderiv_X, two_smul]
    have hXk : ∀ i : Fin 3, pderiv3 k (MvPolynomial.X i) = if i = k then 1 else 0 := by
      intro i
      change MvPolynomial.pderiv k (MvPolynomial.X i) = _
      rw [MvPolynomial.pderiv_X, Pi.single_apply]
    have hprod : ∀ (a b : MvPolynomial (Fin 3) ℝ),
        pderiv3 k (a * b) = a * pderiv3 k b + b * pderiv3 k a := fun a b =>
      Derivation.leibniz (MvPolynomial.pderiv k) a b
    have hderiv_mulX : ∀ (q : MvPolynomial (Fin 3) ℝ) (i : Fin 3),
        pderiv3 i (MvPolynomial.X k * q) =
          MvPolynomial.X k * pderiv3 i q + (if k = i then 1 else 0) * q := by
      intro q i
      change MvPolynomial.pderiv i (MvPolynomial.X k * q) =
        MvPolynomial.X k * MvPolynomial.pderiv i q + (if k = i then 1 else 0) * q
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul]
      by_cases h : k = i
      · subst h; simp only [↓reduceIte, one_mul, mul_one]
      · simp only [ite_eq_right h, zero_mul, mul_zero]
    have hlap_mulX : laplacian3Poly (MvPolynomial.X k * p) =
        2 • pderiv3 k p + MvPolynomial.X k * laplacian3Poly p := by
      rw [laplacian3Poly_apply, laplacian3Poly_apply, Finset.mul_sum]
      have hterm : ∀ i : Fin 3,
          pderiv3 i (pderiv3 i (MvPolynomial.X k * p)) =
            MvPolynomial.X k * pderiv3 i (pderiv3 i p) +
              (if k = i then 2 • pderiv3 k p else 0) := by
        intro i
        rw [hderiv_mulX p i, map_add, hderiv_mulX (pderiv3 i p) i]
        by_cases h : k = i
        · subst h; simp only [↓reduceIte, one_mul, two_smul]; ring
        · simp [h]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsumk : ∑ i : Fin 3, (if k = i then 2 • pderiv3 k p else 0) = 2 • pderiv3 k p := by
        rw [Finset.sum_eq_single k (fun i _ hik => by simp [Ne.symm hik]) (fun h => absurd (Finset.mem_univ k) h)]
        simp
      rw [hsumk, add_comm]
    have hL : pderiv3 k (Q3 * diffOp3 p f +
        2 • ∑ i : Fin 3, MvPolynomial.X i * diffOp3 (pderiv3 i p) f +
        diffOp3 (laplacian3Poly p) f) =
        Q3 * pderiv3 k (diffOp3 p f) + 2 • MvPolynomial.X k * diffOp3 p f +
        2 • (∑ i : Fin 3, MvPolynomial.X i * pderiv3 k (diffOp3 (pderiv3 i p) f) +
          diffOp3 (pderiv3 k p) f) +
        diffOp3 (MvPolynomial.X k * laplacian3Poly p) f := by
      have h2s : ∀ a : MvPolynomial (Fin 3) ℝ, (2 : ℕ) • a = a + a := fun a => two_smul ℕ a
      rw [map_add, map_add, hprod, hQk, h2s (∑ i : Fin 3, _), map_add, map_sum, ← h2s]
      have h1 : ∑ i : Fin 3, pderiv3 k (MvPolynomial.X i * diffOp3 (pderiv3 i p) f) =
          (∑ i : Fin 3, MvPolynomial.X i * pderiv3 k (diffOp3 (pderiv3 i p) f)) +
          diffOp3 (pderiv3 k p) f := by
        have ht : ∀ i : Fin 3, pderiv3 k (MvPolynomial.X i * diffOp3 (pderiv3 i p) f) =
            MvPolynomial.X i * pderiv3 k (diffOp3 (pderiv3 i p) f) +
              if i = k then diffOp3 (pderiv3 i p) f else 0 := by
          intro i; rw [hprod, hXk i]; by_cases h : i = k <;> simp [h]
        simp_rw [ht, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single k (fun i _ hik => by simp [hik]) (fun h => absurd (Finset.mem_univ k) h)]
        simp
      have h2 : pderiv3 k (diffOp3 (laplacian3Poly p) f) =
          diffOp3 (MvPolynomial.X k * laplacian3Poly p) f := by
        rw [diffOp3_mul, LinearMap.comp_apply, diffOp3_X]
      rw [h1, h2]; simp only [two_smul]; ring
    have hR : Q3 * (pderiv3 k ∘ₗ diffOp3 p) f +
        2 • ∑ i : Fin 3, MvPolynomial.X i * diffOp3 (pderiv3 i (MvPolynomial.X k * p)) f +
        diffOp3 (laplacian3Poly (MvPolynomial.X k * p)) f =
        Q3 * pderiv3 k (diffOp3 p f) +
        2 • ((∑ i : Fin 3, MvPolynomial.X i * pderiv3 k (diffOp3 (pderiv3 i p) f)) +
          MvPolynomial.X k * diffOp3 p f) +
        (2 • diffOp3 (pderiv3 k p) f + diffOp3 (MvPolynomial.X k * laplacian3Poly p) f) := by
      rw [hlap_mulX, diffOp3_add, LinearMap.add_apply, diffOp3_mul, LinearMap.comp_apply, diffOp3_X]
      have h2sm : diffOp3 (2 • pderiv3 k p) f = 2 • diffOp3 (pderiv3 k p) f := by
        rw [two_smul ℕ, diffOp3_add, LinearMap.add_apply, ← two_smul ℕ]
      rw [h2sm]
      have hsum_eq : ∑ i : Fin 3, MvPolynomial.X i * diffOp3 (pderiv3 i (MvPolynomial.X k * p)) f =
          (∑ i : Fin 3, MvPolynomial.X i * pderiv3 k (diffOp3 (pderiv3 i p) f)) +
          MvPolynomial.X k * diffOp3 p f := by
        have ht : ∀ i : Fin 3, MvPolynomial.X i * diffOp3 (pderiv3 i (MvPolynomial.X k * p)) f =
            MvPolynomial.X i * pderiv3 k (diffOp3 (pderiv3 i p) f) +
              if k = i then MvPolynomial.X i * diffOp3 p f else 0 := by
          intro i
          rw [hderiv_mulX p i, diffOp3_add, LinearMap.add_apply, diffOp3_mul, LinearMap.comp_apply,
            diffOp3_X, mul_add]
          by_cases h : k = i
          · simp [h]
          · simp [h, diffOp3]
        simp_rw [ht, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single k (fun i _ hik => by simp [Ne.symm hik]) (fun h => absurd (Finset.mem_univ k) h)]
        simp
      rw [hsum_eq, LinearMap.comp_apply]
    rw [hL, hR]
    simp only [two_smul]
    ring

/-- Action of a homogeneous harmonic differential operator `Y(∂)` on `Q^t`:
`Y(∂)(Q^t) = 2^ℓ (t)_ℓ Q^{t-ℓ} Y` (and `0` when `t < ℓ`). -/
lemma diffOp3_harmonic_Q3_pow :
    ∀ (t ℓ : ℕ) (Y : MvPolynomial (Fin 3) ℝ),
      Y.IsHomogeneous ℓ → laplacian3Poly Y = 0 →
      diffOp3 Y (Q3 ^ t) =
        if ℓ ≤ t then ((2 : ℝ) ^ ℓ * (t.descFactorial ℓ : ℝ)) • (Q3 ^ (t - ℓ) * Y) else 0 := by
  intro t
  induction t with
  | zero =>
    intro ℓ Y hY _
    cases ℓ with
    | zero =>
      rw [ite_eq_left (Nat.le_refl 0), isHomogeneous_zero_eq_C hY, diffOp3_C]
      simp [MvPolynomial.C_eq_smul_one]
    | succ ℓ =>
      rw [ite_eq_right (by omega)]
      simp only [pow_zero]
      unfold diffOp3
      rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun α hα => ?_
      rw [LinearMap.smul_apply]
      have hdeg := hY (MvPolynomial.mem_support_iff.mp hα)
      have hne0 : α ≠ 0 := by
        intro h0; subst h0; simp [Finsupp.weight_apply] at hdeg
      have hzero : pderiv3Multi α (1 : MvPolynomial (Fin 3) ℝ) = 0 := by
        rw [show (1 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.monomial 0 1 by simp]
        simp only [pderiv3Multi, LinearMap.comp_apply]
        by_cases h2 : α 2 = 0
        · by_cases h1 : α 1 = 0
          · have h0 : 1 ≤ α 0 := by
              by_contra hle
              apply hne0; ext i; fin_cases i <;> simp_all
            rw [h2, h1, pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply,
              pderiv3_pow_monomial, ite_eq_right (show ¬(α 0 ≤ (0 : Fin 3 →₀ ℕ) 0) by simp; omega)]
          · rw [h2, pow_zero, Module.End.one_apply, pderiv3_pow_monomial,
              ite_eq_right (show ¬(α 1 ≤ (0 : Fin 3 →₀ ℕ) 1) by simp; omega), map_zero]
        · rw [pderiv3_pow_monomial,
            ite_eq_right (show ¬(α 2 ≤ (0 : Fin 3 →₀ ℕ) 2) by simp; omega)]
          change ((pderiv3 0) ^ α 0) (((pderiv3 1) ^ α 1) 0) = 0
          rw [LinearMap.map_zero, LinearMap.map_zero]
      rw [hzero, smul_zero]
  | succ t ih =>
    intro ℓ Y hY hharm
    rw [pow_succ', diffOp3_mul_Q3, hharm, show diffOp3 0 = 0 from by simp [diffOp3],
      LinearMap.zero_apply, add_zero]
    cases ℓ with
    | zero =>
      have hC := isHomogeneous_zero_eq_C hY
      have hp0 : ∀ i : Fin 3, pderiv3 i Y = 0 := by
        intro i; rw [hC]; change MvPolynomial.pderiv i (MvPolynomial.C _) = 0; simp
      simp only [hp0, show diffOp3 0 = 0 from by simp [diffOp3], LinearMap.zero_apply,
        mul_zero, Finset.sum_const_zero, smul_zero, add_zero]
      rw [ih 0 Y hY hharm]
      simp [pow_succ', mul_assoc]
    | succ ℓ =>
      have hdi_hom : ∀ i : Fin 3, (pderiv3 i Y).IsHomogeneous ℓ := fun i =>
        isHomogeneous_pderiv3 i hY
      have hdi_harm : ∀ i : Fin 3, laplacian3Poly (pderiv3 i Y) = 0 := fun i => by
        rw [laplacian3Poly_comm_pderiv3, hharm, map_zero]
      rw [ih (ℓ + 1) Y hY hharm]
      simp_rw [fun i => ih ℓ (pderiv3 i Y) (hdi_hom i) (hdi_harm i)]
      by_cases hlt : t < ℓ
      · rw [ite_eq_right (show ¬(ℓ + 1 ≤ t) by omega),
          ite_eq_right (show ¬(ℓ + 1 ≤ t + 1) by omega)]
        simp [show ¬(ℓ ≤ t) by omega]
      · push Not at hlt
        simp_rw [ite_eq_left hlt]
        rw [ite_eq_left (show ℓ + 1 ≤ t + 1 by omega)]
        have heuler := euler_identity_homogeneous hY
        by_cases heq : t = ℓ
        · subst heq
          rw [ite_eq_right (show ¬(t + 1 ≤ t) by omega)]
          simp only [mul_zero, zero_add, Nat.sub_self, pow_zero, one_mul, mul_smul_comm,
            ← Finset.smul_sum, heuler, smul_smul, Nat.descFactorial_self]
          rw [two_smul, ← add_smul]
          congr 1
          rw [pow_succ, Nat.factorial_succ]
          push_cast; ring
        · have hlt' : ℓ + 1 ≤ t := by omega
          rw [ite_eq_left hlt']
          have hsub1 : t + 1 - (ℓ + 1) = t - ℓ := by omega
          have hsub2 : t - ℓ = (t - (ℓ + 1)) + 1 := by omega
          rw [hsub1]
          have hsum : ∑ i : Fin 3, MvPolynomial.X i *
              (((2 : ℝ) ^ ℓ * (t.descFactorial ℓ : ℝ)) • (Q3 ^ (t - ℓ) * pderiv3 i Y)) =
              ((2 : ℝ) ^ ℓ * (t.descFactorial ℓ : ℝ)) •
                (Q3 ^ (t - ℓ) * (((ℓ + 1 : ℕ) : ℝ) • Y)) := by
            rw [← heuler, Finset.mul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_smul_comm]; congr 1; ring
          rw [hsum]
          have hterm2 : 2 • ((2 : ℝ) ^ ℓ * (t.descFactorial ℓ : ℝ)) •
              (Q3 ^ (t - ℓ) * (((ℓ + 1 : ℕ) : ℝ) • Y)) =
              ((2 : ℝ) * ((2 : ℝ) ^ ℓ * (t.descFactorial ℓ : ℝ)) * ((ℓ + 1 : ℕ) : ℝ)) •
                (Q3 ^ (t - ℓ) * Y) := by
            rw [mul_smul_comm, smul_smul, two_smul ℕ, ← add_smul]
            congr 1; ring
          rw [hterm2]
          have hterm1 : Q3 * (((2 : ℝ) ^ (ℓ + 1) * (t.descFactorial (ℓ + 1) : ℝ)) •
              (Q3 ^ (t - (ℓ + 1)) * Y)) =
              ((2 : ℝ) ^ (ℓ + 1) * (t.descFactorial (ℓ + 1) : ℝ)) • (Q3 ^ (t - ℓ) * Y) := by
            rw [mul_smul_comm, ← mul_assoc, ← pow_succ', ← hsub2]
          rw [hterm1, ← add_smul]
          congr 1
          have hdesc : (t + 1).descFactorial (ℓ + 1) =
              t.descFactorial (ℓ + 1) + (ℓ + 1) * t.descFactorial ℓ := by
            rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
            have h1 : t - ℓ + (ℓ + 1) = t + 1 := by omega
            have h2 := Nat.add_mul (t - ℓ) (ℓ + 1) (t.descFactorial ℓ)
            rw [h1] at h2
            linarith
          rw [hdesc, pow_succ]
          push_cast; ring

/-- Action of `Δ` on `Q^t`: `Δ(Q^t) = 2t(2t+1) Q^{t-1}` (and `0` for `t = 0`). -/
lemma laplacian3Poly_Q3_pow (t : ℕ) :
    laplacian3Poly (Q3 ^ t) =
      if t = 0 then 0 else ((2 * t * (2 * t + 1) : ℕ) : ℝ) • Q3 ^ (t - 1) := by
  cases t with
  | zero => simp [laplacian3Poly_apply, pderiv3]
  | succ t =>
    rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel]
    have h1 : ∀ i : Fin 3, pderiv3 i (Q3 ^ (t + 1)) =
        ((2 * (t + 1) : ℕ) : ℝ) • (MvPolynomial.X i * Q3 ^ t) := by
      intro i
      change MvPolynomial.pderiv i (Q3 ^ (t + 1)) = _
      rw [MvPolynomial.pderiv_pow]
      have hQi : MvPolynomial.pderiv i Q3 = 2 • MvPolynomial.X i := by
        fin_cases i <;> simp [Q3, MvPolynomial.pderiv_X, two_smul]
      rw [hQi, Nat.add_sub_cancel, two_smul]
      simp only [Algebra.smul_def, map_natCast]
      push_cast; ring
    rw [laplacian3Poly_apply]
    simp_rw [h1, map_smul]
    have h2 : ∀ i : Fin 3, pderiv3 i (MvPolynomial.X i * Q3 ^ t) =
        Q3 ^ t + ((2 * t : ℕ) : ℝ) • (MvPolynomial.X i ^ 2 * Q3 ^ (t - 1)) := by
      intro i
      change MvPolynomial.pderiv i (MvPolynomial.X i * Q3 ^ t) = _
      rw [Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]
      cases t with
      | zero => simp
      | succ s =>
        rw [MvPolynomial.pderiv_pow]
        have hQi : MvPolynomial.pderiv i Q3 = 2 • MvPolynomial.X i := by
          fin_cases i <;> simp [Q3, MvPolynomial.pderiv_X, two_smul]
        rw [hQi, Nat.add_sub_cancel, two_smul]
        simp only [Algebra.smul_def, map_natCast]
        push_cast; ring
    simp_rw [h2, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_mul]
    have hsumX : ∑ i : Fin 3, MvPolynomial.X i ^ 2 = Q3 := by
      simp [Q3, Fin.sum_univ_three]
    rw [hsumX, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    cases t with
    | zero =>
      simp only [pow_zero, Nat.mul_zero, Nat.cast_zero, Algebra.smul_def, map_natCast]
      norm_num
    | succ s =>
      rw [Nat.add_sub_cancel, ← pow_succ']
      simp only [Algebra.smul_def, map_natCast, map_ofNat]
      push_cast; ring

/-- Iterated Laplacian `Δ^p (Q^t)` for `p ≤ t` and `p > t`. -/
lemma laplacian3Poly_iter_Q3_pow (p t : ℕ) :
    (laplacian3Poly ^ p) (Q3 ^ t) =
      if p ≤ t then
        (∏ r ∈ Finset.range p, ((2 * (t - r) * (2 * (t - r) + 1) : ℕ) : ℝ)) • Q3 ^ (t - p)
      else 0 := by
  induction p generalizing t with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    split_ifs with h1 h2
    · rw [map_smul, laplacian3Poly_Q3_pow, ite_eq_right (show t - p ≠ 0 by omega), smul_smul,
        show t - p - 1 = t - (p + 1) by omega, Finset.prod_range_succ, mul_comm]
    · have htp : t - p = 0 := by omega
      rw [map_smul, laplacian3Poly_Q3_pow, ite_eq_left htp, smul_zero]
    · exfalso; omega
    · simp

/-- Exact action of `Y(∂) Δ^p` on `Q^t` for homogeneous harmonic `Y` of degree `ℓ`. -/
lemma diffOp3_harmonic_laplacian_Q3_pow (p t ℓ : ℕ) (Y : MvPolynomial (Fin 3) ℝ)
    (hY : Y.IsHomogeneous ℓ) (hharm : laplacian3Poly Y = 0) :
    diffOp3 Y ((laplacian3Poly ^ p) (Q3 ^ t)) =
      if p + ℓ ≤ t then
        ((∏ r ∈ Finset.range p, ((2 * (t - r) * (2 * (t - r) + 1) : ℕ) : ℝ)) *
          ((2 : ℝ) ^ ℓ * ((t - p).descFactorial ℓ : ℝ))) • (Q3 ^ (t - p - ℓ) * Y)
      else 0 := by
  rw [laplacian3Poly_iter_Q3_pow]
  split_ifs with h1 h2
  · rw [map_smul, diffOp3_harmonic_Q3_pow (t - p) ℓ Y hY hharm, ite_eq_left (by omega), smul_smul]
  · rw [map_smul, diffOp3_harmonic_Q3_pow (t - p) ℓ Y hY hharm, ite_eq_right (by omega), smul_zero]
  · exfalso; omega
  · simp

/-! ## 3. Reflection/Shift Algebra Homomorphism and Sufficiency of Part (0) -/

/-- The reflection-shift homomorphism `φ_v(P)(c) = P(v - c)` on `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def reflectShift (v : Vec3) :
    MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval fun i : Fin 3 => MvPolynomial.C (v i) - MvPolynomial.X i

lemma eval_reflectShift (v c : Vec3) (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.eval (fun i : Fin 3 => c i) (reflectShift v P) =
      MvPolynomial.eval (fun i : Fin 3 => (v - c) i) P := by
  unfold reflectShift
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i ih => rw [map_mul, map_mul, map_mul, ih]; simp

lemma constantCoeff_reflectShift (v : Vec3) (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.constantCoeff (reflectShift v P) =
      MvPolynomial.eval (fun i : Fin 3 => v i) P := by
  have h := eval_reflectShift v 0 P
  simpa [MvPolynomial.eval_zero] using h

lemma eval_Q3 (u : Vec3) : MvPolynomial.eval (fun i : Fin 3 => u i) Q3 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Q3, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma pderiv3_reflectShift (v : Vec3) (i : Fin 3) (P : MvPolynomial (Fin 3) ℝ) :
    pderiv3 i (reflectShift v P) = -(reflectShift v (pderiv3 i P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [reflectShift, pderiv3]
  | add p q hp hq => simp [hp, hq, add_comm]
  | mul_X p j ih =>
    change MvPolynomial.pderiv i (reflectShift v (p * MvPolynomial.X j)) =
      -(reflectShift v (MvPolynomial.pderiv i (p * MvPolynomial.X j)))
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul]
    have hXref : reflectShift v (MvPolynomial.X j) = MvPolynomial.C (v j) - MvPolynomial.X j := by
      simp [reflectShift]
    have hXi : MvPolynomial.pderiv i (MvPolynomial.C (v j) - MvPolynomial.X j) =
        -(if j = i then (1 : MvPolynomial (Fin 3) ℝ) else 0) := by
      rw [map_sub, MvPolynomial.pderiv_C, zero_sub, MvPolynomial.pderiv_X, Pi.single_apply]
    have hXi2 : MvPolynomial.pderiv i (MvPolynomial.X j) =
        if j = i then (1 : MvPolynomial (Fin 3) ℝ) else 0 := by
      rw [MvPolynomial.pderiv_X, Pi.single_apply]
    have hih : MvPolynomial.pderiv i (reflectShift v p) = -reflectShift v (MvPolynomial.pderiv i p) := ih
    rw [hXref, hXi, hXi2, hih]
    by_cases h : j = i
    · simp [h]; ring
    · simp [h]

lemma laplacian3Poly_reflectShift (v : Vec3) (P : MvPolynomial (Fin 3) ℝ) :
    laplacian3Poly (reflectShift v P) = reflectShift v (laplacian3Poly P) := by
  simp only [laplacian3Poly_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv3_reflectShift, map_neg, pderiv3_reflectShift, neg_neg]

lemma laplacian3Poly_iter_reflectShift (v : Vec3) (p : ℕ) (P : MvPolynomial (Fin 3) ℝ) :
    (laplacian3Poly ^ p) (reflectShift v P) = reflectShift v ((laplacian3Poly ^ p) P) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, ih, laplacian3Poly_reflectShift,
      ← Module.End.mul_apply, ← pow_succ']

lemma diffOp3_reflectShift_homogeneous {ℓ : ℕ} {Y : MvPolynomial (Fin 3) ℝ}
    (hY : Y.IsHomogeneous ℓ) (v : Vec3) (P : MvPolynomial (Fin 3) ℝ) :
    diffOp3 Y (reflectShift v P) = (-1 : ℝ) ^ ℓ • reflectShift v (diffOp3 Y P) := by
  have hmono : ∀ (α : Fin 3 →₀ ℕ),
      pderiv3Multi α (reflectShift v P) =
        (-1 : ℝ) ^ (∑ i : Fin 3, α i) • reflectShift v (pderiv3Multi α P) := by
    intro α
    have hpow : ∀ (i : Fin 3) (m : ℕ) (R : MvPolynomial (Fin 3) ℝ),
        ((pderiv3 i) ^ m) (reflectShift v R) =
          (-1 : ℝ) ^ m • reflectShift v (((pderiv3 i) ^ m) R) := by
      intro i m
      induction m with
      | zero => intro R; simp
      | succ m hm =>
        intro R
        rw [pow_succ', Module.End.mul_apply, hm, map_smul, pderiv3_reflectShift,
          smul_neg, ← neg_smul, pow_succ, mul_neg_one]
        rfl
    simp only [pderiv3Multi, LinearMap.comp_apply, hpow, map_smul, smul_smul, Fin.sum_univ_three]
    rw [← pow_add, ← pow_add]
    congr 1; congr 1; ring
  unfold diffOp3
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hmono α]
  have hdeg := hY (MvPolynomial.mem_support_iff.mp hα)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
  rw [hdeg, smul_smul, smul_smul, mul_comm]

/-- Sufficiency direction of Theorem 3 Part (0): if no nonzero real polynomial vanishes on `S`,
then full-energy (`T = 0`) recoil spectra on `S` with stationary background uniquely determine `ρ`. -/
lemma thm3_part0_sufficiency (lamMin lamMax V : ℝ) (S : Set Vec3)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hS : ∀ G : MvPolynomial (Fin 3) ℝ, VanishesOnSet G S → G = 0)
    (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ)
    (hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁)
    (hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂)
    (hB₁ : ∀ k : ℕ, 1 ≤ k → IntegrableOn (fun E => E ^ ((k : ℝ) - 1 / 2) * B₁ E) (Set.Ioi 0) volume)
    (hB₂ : ∀ k : ℕ, 1 ≤ k → IntegrableOn (fun E => E ^ ((k : ℝ) - 1 / 2) * B₂ E) (Set.Ioi 0) volume)
    (hEq : ∀ c ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioi 0)),
      recoilSpectrum B₁ ρ₁ E c = recoilSpectrum B₂ ρ₂ E c) :
    ρ₁ = ρ₂ := by
  have : IsFiniteMeasure ρ₁ := hρ₁.isFinite
  have : IsFiniteMeasure ρ₂ := hρ₂.isFinite
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : (1 : MvPolynomial (Fin 3) ℝ) = 0 := hS 1 fun c hc => by simp [hemp] at hc
    exact one_ne_zero h1
  -- Step 1: For every k ≥ 1, the moment difference `c ↦ ∫ (λ ‖v - c‖²)^k d(ρ₁ - ρ₂)` is constant on S
  have hconst_on_S : ∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, ∀ c ∈ S,
      (∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₁) - (∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₂) = Ck := by
    intro k hk
    refine ⟨((k : ℝ) + 1 / 2) *
        ((∫ E in Set.Ioi (0 : ℝ), E ^ ((k : ℝ) - 1 / 2) * B₂ E) -
          (∫ E in Set.Ioi (0 : ℝ), E ^ ((k : ℝ) - 1 / 2) * B₁ E)), fun c hc => ?_⟩
    set U : ℝ := max 1 (lamMax * (V + ‖c‖) ^ 2)
    have hUpos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hUcov : lamMax * (V + ‖c‖) ^ 2 ≤ U := le_max_right _ _
    have hsig_zero : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        ∀ E : ℝ, U < E → ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ = 0 := by
      intro ρ hρ E hE
      have := hρ.isFinite
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_iff.mpr hρ.support_subset] with p hp
      have hq : p.1 * ‖p.2 - c‖ ^ 2 ≤ U := (endpoint_le_cover hlamMin hUcov hp).2
      change recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) = 0
      unfold recoilKernel
      rw [ite_eq_right (show ¬(0 < p.1 * ‖p.2 - c‖ ^ 2 ∧ 0 < E ∧ E ≤ p.1 * ‖p.2 - c‖ ^ 2) by
        rintro ⟨_, _, hle⟩; linarith)]
    have hsig_int : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        IntegrableOn (fun E => E ^ ((k : ℝ) - 1 / 2) *
          ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ) (Set.Ioi 0) volume ∧
        ∫ E in Set.Ioi (0 : ℝ), E ^ ((k : ℝ) - 1 / 2) *
          ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ =
          ((k : ℝ) + 1 / 2)⁻¹ * ∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ := by
      intro ρ hρ
      have := hρ.isFinite
      let g : ℝ → ℝ := fun E => E ^ ((k : ℝ) - 1 / 2) * ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ
      have hg_zero : ∀ E ∈ Set.Ioi U, g E = 0 := fun E hE => by
        simp [g, hsig_zero ρ hρ E hE]
      have hmom := recoilMoment_eq lamMin lamMax V U ρ (fun _ => 0) c k hlamMin hlam hV hk hUcov hρ
        integrableOn_zero
      simp only [recoilMoment, recoilSpectrum, zero_add, mul_zero, intervalIntegral.integral_zero] at hmom
      have hkp : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
      have hg_int_Ioc : IntegrableOn g (Set.Ioc 0 U) volume := by
        have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 U)) := by
          have hKmeas : Measurable (fun q : ℝ × (ℝ × Vec3) =>
              recoilKernel q.1 (q.2.1 * ‖q.2.2 - c‖ ^ 2)) := by
            unfold recoilKernel
            have hq : Measurable (fun q : ℝ × (ℝ × Vec3) => q.2.1 * ‖q.2.2 - c‖ ^ 2) :=
              (measurable_fst.comp measurable_snd).mul
                (((measurable_snd.comp measurable_snd).sub measurable_const).norm.pow_const 2)
            exact Measurable.ite ((measurableSet_lt measurable_const hq).inter
              ((measurableSet_lt measurable_const measurable_fst).inter
                (measurableSet_le measurable_fst hq)))
              (hq.sqrt.inv) measurable_const
          exact (measurable_id.pow_const _).aestronglyMeasurable.mul
            (hKmeas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
        have hdom : IntegrableOn (fun E : ℝ => E ^ ((k : ℝ) - 1) * (ρ Set.univ).toReal)
            (Set.Ioc 0 U) volume := by
          refine Integrable.mul_const ?_ _
          have hcont : ContinuousOn (fun E : ℝ => E ^ ((k : ℝ) - 1)) (Set.Icc 0 U) := by
            have hnn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              linarith
            intro E _
            exact (Real.continuousAt_rpow_const E _ (Or.inr hnn)).continuousWithinAt
          exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
        have hbound : ∀ᵐ E ∂(volume.restrict (Set.Ioc 0 U)),
            ‖g E‖ ≤ E ^ ((k : ℝ) - 1) * (ρ Set.univ).toReal := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
          have hEpos : 0 < E := hE.1
          have h1 : 0 ≤ E ^ ((k : ℝ) - 1 / 2) := Real.rpow_nonneg hEpos.le _
          have h2 : ‖∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ‖ ≤
              (Real.sqrt E)⁻¹ * (ρ Set.univ).toReal := by
            calc ‖∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ‖
                ≤ ∫ p, ‖recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2)‖ ∂ρ :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _, (Real.sqrt E)⁻¹ ∂ρ := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                    (integrable_const _) (ae_of_all _ fun p => ?_)
                  change ‖if 0 < p.1 * ‖p.2 - c‖ ^ 2 ∧ 0 < E ∧ E ≤ p.1 * ‖p.2 - c‖ ^ 2 then
                    (Real.sqrt (p.1 * ‖p.2 - c‖ ^ 2))⁻¹ else 0‖ ≤ (Real.sqrt E)⁻¹
                  split_ifs with hcond
                  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
                    exact inv_anti₀ (Real.sqrt_pos.mpr hEpos) (Real.sqrt_le_sqrt hcond.2.2)
                  · simp [inv_nonneg, Real.sqrt_nonneg]
              _ = (Real.sqrt E)⁻¹ * (ρ Set.univ).toReal := by
                  simp [mul_comm, Measure.real]
          calc ‖g E‖ = E ^ ((k : ℝ) - 1 / 2) * ‖∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ‖ := by
                rw [norm_mul, Real.norm_of_nonneg h1]
            _ ≤ E ^ ((k : ℝ) - 1 / 2) * ((Real.sqrt E)⁻¹ * (ρ Set.univ).toReal) :=
                mul_le_mul_of_nonneg_left h2 h1
            _ = E ^ ((k : ℝ) - 1) * (ρ Set.univ).toReal := by
                rw [← mul_assoc]
                congr 1
                rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hEpos.le, ← Real.rpow_add hEpos]
                congr 1; ring
        exact hdom.mono' hmeas hbound
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 U ∪ Set.Ioi U := by
        ext E; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro h; by_cases hle : E ≤ U; exact Or.inl ⟨h, hle⟩; exact Or.inr (lt_of_not_ge hle)
        · rintro (⟨h, _⟩ | h); exact h; linarith
      have hg_int_IoiU : IntegrableOn g (Set.Ioi U) volume :=
        integrableOn_zero.congr_fun (fun E hE => (hg_zero E hE).symm) measurableSet_Ioi
      have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
        rw [hsplit]; exact hg_int_Ioc.union hg_int_IoiU
      refine ⟨hg_int, ?_⟩
      change ∫ E in Set.Ioi (0 : ℝ), g E = _
      rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi hg_int_Ioc hg_int_IoiU]
      have hzero_int : ∫ E in Set.Ioi U, g E = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero hg_zero
      rw [hzero_int, add_zero, ← intervalIntegral.integral_of_le hUpos.le]
      have hmom' : ((k : ℝ) + 1 / 2) * ∫ E in (0 : ℝ)..U, g E = ∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ := by
        simpa [g] using hmom
      field_simp [hkp]
      linarith
    obtain ⟨hInt1, hVal1⟩ := hsig_int ρ₁ hρ₁
    obtain ⟨hInt2, hVal2⟩ := hsig_int ρ₂ hρ₂
    have hsum_eq :
        ∫ E in Set.Ioi (0 : ℝ), E ^ ((k : ℝ) - 1 / 2) * recoilSpectrum B₁ ρ₁ E c =
        ∫ E in Set.Ioi (0 : ℝ), E ^ ((k : ℝ) - 1 / 2) * recoilSpectrum B₂ ρ₂ E c := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (hEq c hc)] with E hEc hE
      rw [hEc hE]
    have h1 : ∫ E in Set.Ioi (0 : ℝ), E ^ ((k : ℝ) - 1 / 2) * recoilSpectrum B₁ ρ₁ E c =
        (∫ E in Set.Ioi (0 : ℝ), E ^ ((k : ℝ) - 1 / 2) * B₁ E) +
        ((k : ℝ) + 1 / 2)⁻¹ * ∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₁ := by
      have : (fun E => E ^ ((k : ℝ) - 1 / 2) * recoilSpectrum B₁ ρ₁ E c) =
          fun E => E ^ ((k : ℝ) - 1 / 2) * B₁ E +
            E ^ ((k : ℝ) - 1 / 2) * ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ₁ := by
        funext E; simp [recoilSpectrum, mul_add]
      rw [this, integral_add (hB₁ k hk) hInt1, hVal1]
    have h2 : ∫ E in Set.Ioi (0 : ℝ), E ^ ((k : ℝ) - 1 / 2) * recoilSpectrum B₂ ρ₂ E c =
        (∫ E in Set.Ioi (0 : ℝ), E ^ ((k : ℝ) - 1 / 2) * B₂ E) +
        ((k : ℝ) + 1 / 2)⁻¹ * ∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₂ := by
      have : (fun E => E ^ ((k : ℝ) - 1 / 2) * recoilSpectrum B₂ ρ₂ E c) =
          fun E => E ^ ((k : ℝ) - 1 / 2) * B₂ E +
            E ^ ((k : ℝ) - 1 / 2) * ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ₂ := by
        funext E; simp [recoilSpectrum, mul_add]
      rw [this, integral_add (hB₂ k hk) hInt2, hVal2]
    rw [h1, h2] at hsum_eq
    have hkp : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hdiff : ((k : ℝ) + 1 / 2)⁻¹ *
        ((∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₁) - (∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₂)) =
        (∫ E in Set.Ioi (0 : ℝ), E ^ ((k : ℝ) - 1 / 2) * B₂ E) -
        (∫ E in Set.Ioi (0 : ℝ), E ^ ((k : ℝ) - 1 / 2) * B₁ E) := by linarith
    have hmul := congr_arg (fun t => ((k : ℝ) + 1 / 2) * t) hdiff
    have hcancel : ((k : ℝ) + 1 / 2) * (((k : ℝ) + 1 / 2)⁻¹ *
        ((∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₁) - (∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₂))) =
        (∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₁) - (∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₂) := by
      rw [← mul_assoc, mul_inv_cancel₀ hkp, one_mul]
    rw [hcancel] at hmul
    exact hmul
  -- Step 2: For every homogeneous harmonic Y of degree ℓ, j : ℕ, and k > ℓ + j,
  -- `∫ λ^k ‖v‖^(2j) Y(v) dρ₁ = ∫ λ^k ‖v‖^(2j) Y(v) dρ₂`
  have hharm_mom : ∀ (ℓ j k : ℕ) (Y : MvPolynomial (Fin 3) ℝ),
      Y.IsHomogeneous ℓ → laplacian3Poly Y = 0 → ℓ + j < k →
      ∫ p, p.1 ^ k * (‖p.2‖ ^ 2) ^ j * MvPolynomial.eval (fun i => p.2 i) Y ∂ρ₁ =
      ∫ p, p.1 ^ k * (‖p.2‖ ^ 2) ^ j * MvPolynomial.eval (fun i => p.2 i) Y ∂ρ₂ := by
    intro ℓ j k Y hY hharm hlt
    have hk1 : 1 ≤ k := by omega
    obtain ⟨Ck, hCk⟩ := hconst_on_S k hk1
    let degBox : Finset (Fin 3 →₀ ℕ) :=
      ((Fintype.piFinset fun _ : Fin 3 => Finset.range (2 * k + 1)).image
        (fun f : Fin 3 → ℕ => Finsupp.equivFunOnFinite.symm f))
    have hsupp_sub : ∀ v : Vec3, (reflectShift v (Q3 ^ k)).support ⊆ degBox := by
      intro v s hs
      have hdeg : (reflectShift v (Q3 ^ k)).totalDegree ≤ 2 * k := by
        rw [map_pow]
        calc ((reflectShift v Q3) ^ k).totalDegree
            ≤ k * (reflectShift v Q3).totalDegree := MvPolynomial.totalDegree_pow _ _
          _ ≤ k * 2 := by
            apply Nat.mul_le_mul_left
            have hsq : ∀ i : Fin 3, ((MvPolynomial.C (v i) - MvPolynomial.X i) ^ 2).totalDegree ≤ 2 := by
              intro i
              calc ((MvPolynomial.C (v i) - MvPolynomial.X i) ^ 2).totalDegree
                  ≤ 2 * (MvPolynomial.C (v i) - MvPolynomial.X i).totalDegree :=
                    MvPolynomial.totalDegree_pow _ _
                _ ≤ 2 * 1 := by
                  apply Nat.mul_le_mul_left
                  rw [sub_eq_add_neg]
                  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
                    (by rw [MvPolynomial.totalDegree_neg]; exact (MvPolynomial.totalDegree_X _).le))
                _ = 2 := by norm_num
            simp only [Q3, map_add, map_pow, reflectShift, MvPolynomial.aeval_X]
            exact (MvPolynomial.totalDegree_add _ _).trans
              (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (hsq 0) (hsq 1))) (hsq 2))
          _ = 2 * k := by ring
      have hsle : ∑ i : Fin 3, s i ≤ 2 * k := by
        have h1 : s.sum (fun _ n => n) ≤ (reflectShift v (Q3 ^ k)).totalDegree :=
          Finset.le_sup (f := fun s => s.sum fun _ n => n) hs
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
        omega
      simp only [degBox, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun i => s i, fun i => ?_, by ext i; rfl⟩
      have hsi : s i ≤ ∑ r : Fin 3, s r :=
        Finset.single_le_sum (f := fun r => s r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp only; omega
    have hcoeff_cont : ∀ (s : Fin 3 →₀ ℕ),
        Continuous (fun v : Vec3 => (reflectShift v (Q3 ^ k)).coeff s) := by
      have hgen : ∀ (P : MvPolynomial (Fin 3) ℝ) (s : Fin 3 →₀ ℕ),
          Continuous (fun v : Vec3 => (reflectShift v P).coeff s) := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a =>
          intro s
          have hC : ∀ v : Vec3, reflectShift v (MvPolynomial.C a) = MvPolynomial.C a := fun v => by
            simp [reflectShift]
          simp_rw [hC]
          exact continuous_const
        | add p q hp hq =>
          intro s
          simp only [map_add, AddMonoidAlgebra.coeff_add]
          exact (hp s).add (hq s)
        | mul_X p i ih =>
          intro s
          have hrew_sub : ∀ v : Vec3,
              (reflectShift v (p * MvPolynomial.X i)).coeff s =
                v i * (reflectShift v p).coeff s - (MvPolynomial.X i * reflectShift v p).coeff s := by
            intro v
            rw [map_mul, show reflectShift v (MvPolynomial.X i) = MvPolynomial.C (v i) - MvPolynomial.X i from by
              simp [reflectShift], mul_sub, MvPolynomial.coeff_sub, mul_comm (reflectShift v p) (MvPolynomial.C (v i)),
              MvPolynomial.coeff_C_mul, mul_comm (reflectShift v p) (MvPolynomial.X i)]
          simp_rw [hrew_sub]
          have h1 : Continuous (fun v : Vec3 => v i * (reflectShift v p).coeff s) :=
            ((EuclideanSpace.proj i).continuous).mul (ih s)
          have h2 : Continuous (fun v : Vec3 => (MvPolynomial.X i * reflectShift v p).coeff s) := by
            have heq : (fun v : Vec3 => (MvPolynomial.X i * reflectShift v p).coeff s) =
                if i ∈ s.support then
                  fun v => (reflectShift v p).coeff (s - Finsupp.single i 1)
                else fun _ => 0 := by
              funext v
              rw [MvPolynomial.coeff_X_mul']
              split_ifs <;> rfl
            rw [heq]
            split_ifs
            · exact ih _
            · exact continuous_const
          exact h1.sub h2
      exact hgen (Q3 ^ k)
    have hcoeff_int : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        ∀ s : Fin 3 →₀ ℕ,
          Integrable (fun p : ℝ × Vec3 => p.1 ^ k * (reflectShift p.2 (Q3 ^ k)).coeff s) ρ := by
      intro ρ hρ s
      have := hρ.isFinite
      have hcont : Continuous (fun p : ℝ × Vec3 =>
          p.1 ^ k * (reflectShift p.2 (Q3 ^ k)).coeff s) :=
        (continuous_fst.pow k).mul ((hcoeff_cont s).comp continuous_snd)
      have hKcomp : IsCompact (Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V) :=
        isCompact_Icc.prod (isCompact_closedBall 0 V)
      obtain ⟨M, hM⟩ := hKcomp.exists_bound_of_continuousOn hcont.continuousOn
      refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hρ.support_subset] with p hp
      exact hM p hp
    let Pk : MvPolynomial (Fin 3) ℝ :=
      ∑ s ∈ degBox, MvPolynomial.monomial s
        ((∫ p, p.1 ^ k * (reflectShift p.2 (Q3 ^ k)).coeff s ∂ρ₁) -
         (∫ p, p.1 ^ k * (reflectShift p.2 (Q3 ^ k)).coeff s ∂ρ₂))
    have hPk_eval : ∀ c : Vec3, MvPolynomial.eval (fun i => c i) Pk =
        (∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₁) - (∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ₂) := by
      intro c
      have heval_each : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
          ∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ =
            ∑ s ∈ degBox, (∫ p, p.1 ^ k * (reflectShift p.2 (Q3 ^ k)).coeff s ∂ρ) *
              ∏ i : Fin 3, (c i) ^ (s i) := by
        intro ρ hρ
        have hrew : ∀ p : ℝ × Vec3, (p.1 * ‖p.2 - c‖ ^ 2) ^ k =
            ∑ s ∈ degBox, (p.1 ^ k * (reflectShift p.2 (Q3 ^ k)).coeff s) *
              ∏ i : Fin 3, (c i) ^ (s i) := by
          intro p
          rw [mul_pow, ← eval_Q3 (p.2 - c), ← map_pow, ← eval_reflectShift p.2 c (Q3 ^ k)]
          rw [MvPolynomial.eval_eq', Finset.mul_sum]
          rw [Finset.sum_subset (hsupp_sub p.2) (fun s _ hs => by
            rw [MvPolynomial.notMem_support_iff.mp hs]; simp)]
          refine Finset.sum_congr rfl fun s _ => ?_
          ring
        simp_rw [hrew]
        rw [integral_finsetSum _ fun s _ => (hcoeff_int ρ hρ s).mul_const _]
        refine Finset.sum_congr rfl fun s _ => integral_mul_const _ _
      rw [heval_each ρ₁ hρ₁, heval_each ρ₂ hρ₂]
      simp only [Pk, map_sum, MvPolynomial.eval_monomial, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      ring
    have hPk_const : Pk = MvPolynomial.C Ck := by
      have hvan : VanishesOnSet (Pk - MvPolynomial.C Ck) S := by
        intro c hc
        simp [hPk_eval c, hCk c hc]
      exact sub_eq_zero.mp (hS (Pk - MvPolynomial.C Ck) hvan)
    set p : ℕ := k - ℓ - j
    have hkill_const : MvPolynomial.constantCoeff (diffOp3 Y ((laplacian3Poly ^ p) Pk)) = 0 := by
      rw [hPk_const]
      obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      rw [hp', pow_succ, Module.End.mul_apply]
      have hlapC : laplacian3Poly (MvPolynomial.C Ck) = 0 := by
        simp [laplacian3Poly_apply, pderiv3]
      rw [hlapC, map_zero, map_zero, map_zero]
    let constLin : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ :=
      { toFun := MvPolynomial.constantCoeff
        map_add' := fun a b => map_add _ a b
        map_smul' := fun r a => by
          rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
            MvPolynomial.constantCoeff_C]; rfl }
    let L : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ :=
      constLin.comp ((diffOp3 Y).comp (laplacian3Poly ^ p))
    have hLPk : L Pk =
        (∫ p', p'.1 ^ k * L (reflectShift p'.2 (Q3 ^ k)) ∂ρ₁) -
        (∫ p', p'.1 ^ k * L (reflectShift p'.2 (Q3 ^ k)) ∂ρ₂) := by
      have hLin_each : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
          ∫ p', p'.1 ^ k * L (reflectShift p'.2 (Q3 ^ k)) ∂ρ =
            ∑ s ∈ degBox, (∫ p', p'.1 ^ k * (reflectShift p'.2 (Q3 ^ k)).coeff s ∂ρ) *
              L (MvPolynomial.monomial s 1) := by
        intro ρ hρ
        have hrew : ∀ p' : ℝ × Vec3, p'.1 ^ k * L (reflectShift p'.2 (Q3 ^ k)) =
            ∑ s ∈ degBox, (p'.1 ^ k * (reflectShift p'.2 (Q3 ^ k)).coeff s) *
              L (MvPolynomial.monomial s 1) := by
          intro p'
          have hsum : reflectShift p'.2 (Q3 ^ k) =
              ∑ s ∈ degBox, (reflectShift p'.2 (Q3 ^ k)).coeff s •
                MvPolynomial.monomial s (1 : ℝ) := by
            conv_lhs => rw [MvPolynomial.as_sum (reflectShift p'.2 (Q3 ^ k))]
            rw [Finset.sum_subset (hsupp_sub p'.2) (fun s _ hs => by
              rw [MvPolynomial.notMem_support_iff.mp hs]; simp)]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp [MvPolynomial.smul_monomial]
          conv_lhs => rw [hsum]
          simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        simp_rw [hrew]
        rw [integral_finsetSum _ fun s _ => (hcoeff_int ρ hρ s).mul_const _]
        refine Finset.sum_congr rfl fun s _ => integral_mul_const _ _
      rw [hLin_each ρ₁ hρ₁, hLin_each ρ₂ hρ₂]
      simp only [Pk, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : MvPolynomial.monomial s ((∫ p', p'.1 ^ k * (reflectShift p'.2 (Q3 ^ k)).coeff s ∂ρ₁) -
          (∫ p', p'.1 ^ k * (reflectShift p'.2 (Q3 ^ k)).coeff s ∂ρ₂)) =
          ((∫ p', p'.1 ^ k * (reflectShift p'.2 (Q3 ^ k)).coeff s ∂ρ₁) -
          (∫ p', p'.1 ^ k * (reflectShift p'.2 (Q3 ^ k)).coeff s ∂ρ₂)) •
          MvPolynomial.monomial s (1 : ℝ) := by simp [MvPolynomial.smul_monomial]
      rw [this, map_smul, smul_eq_mul]
      ring
    set pref : ℝ := (-1 : ℝ) ^ ℓ *
      ((∏ r ∈ Finset.range p, ((2 * (k - r) * (2 * (k - r) + 1) : ℕ) : ℝ)) *
        ((2 : ℝ) ^ ℓ * ((k - p).descFactorial ℓ : ℝ)))
    have hLval : ∀ v : Vec3, L (reflectShift v (Q3 ^ k)) =
        pref * ((‖v‖ ^ 2) ^ j * MvPolynomial.eval (fun i => v i) Y) := by
      intro v
      change MvPolynomial.constantCoeff (diffOp3 Y ((laplacian3Poly ^ p) (reflectShift v (Q3 ^ k)))) = _
      rw [laplacian3Poly_iter_reflectShift, diffOp3_reflectShift_homogeneous hY,
        diffOp3_harmonic_laplacian_Q3_pow p k ℓ Y hY hharm, ite_eq_left (by omega)]
      simp only [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
        MvPolynomial.constantCoeff_C, map_pow, constantCoeff_reflectShift, eval_Q3,
        MvPolynomial.eval_C, show k - p - ℓ = j by omega, pref]
      ring
    have hpref_ne : pref ≠ 0 := by
      apply mul_ne_zero
      · exact pow_ne_zero _ (by norm_num)
      apply mul_ne_zero
      · rw [Finset.prod_ne_zero_iff]
        intro r hr
        have hkr : 0 < k - r := by
          have := Finset.mem_range.mp hr; omega
        positivity
      · apply mul_ne_zero (by positivity)
        exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
    have h0 : L Pk = 0 := hkill_const
    rw [hLPk] at h0
    simp_rw [hLval, show ∀ (a b c : ℝ), a * (pref * (b * c)) = pref * (a * b * c) by intros; ring,
      integral_const_mul, ← mul_sub] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hpref_ne)
  -- Step 3: Upgrade from `k > ℓ + j` to all continuous `g(λ)` and all polynomials `P(v)`
  have hcont_poly : ∀ (g : ℝ → ℝ) (P : MvPolynomial (Fin 3) ℝ), Continuous g →
      ∫ p, g p.1 * MvPolynomial.eval (fun i => p.2 i) P ∂ρ₁ =
      ∫ p, g p.1 * MvPolynomial.eval (fun i => p.2 i) P ∂ρ₂ := by
    have hsingle : ∀ (g : ℝ → ℝ) (ℓ j : ℕ) (Y : MvPolynomial (Fin 3) ℝ),
        Continuous g → Y.IsHomogeneous ℓ → laplacian3Poly Y = 0 →
        ∫ p, g p.1 * ((‖p.2‖ ^ 2) ^ j * MvPolynomial.eval (fun i => p.2 i) Y) ∂ρ₁ =
        ∫ p, g p.1 * ((‖p.2‖ ^ 2) ^ j * MvPolynomial.eval (fun i => p.2 i) Y) ∂ρ₂ := by
      intro g ℓ j Y hg hY hharm
      set m0 : ℕ := ℓ + j + 1
      let Fv : Vec3 → ℝ := fun v => (‖v‖ ^ 2) ^ j * MvPolynomial.eval (fun i => v i) Y
      have hFv_cont : Continuous Fv := by
        refine (continuous_norm.pow 2 |>.pow j).mul ?_
        have hcoord : Continuous (fun v : Vec3 => fun i : Fin 3 => v i) :=
          continuous_pi fun i => (EuclideanSpace.proj i).continuous
        exact (MvPolynomial.continuous_eval (p := Y)).comp hcoord
      have hpoly_eq : ∀ q : Polynomial ℝ,
          ∫ p, (p.1 ^ m0 * q.eval p.1) * Fv p.2 ∂ρ₁ =
          ∫ p, (p.1 ^ m0 * q.eval p.1) * Fv p.2 ∂ρ₂ := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ hq₁ hq₂ =>
          have hInt : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
              ∀ r : Polynomial ℝ,
                Integrable (fun p : ℝ × Vec3 => (p.1 ^ m0 * r.eval p.1) * Fv p.2) ρ := by
            intro ρ hρ r
            have := hρ.isFinite
            have hc : Continuous (fun p : ℝ × Vec3 => (p.1 ^ m0 * r.eval p.1) * Fv p.2) :=
              ((continuous_fst.pow m0).mul (r.continuous.comp continuous_fst)).mul
                (hFv_cont.comp continuous_snd)
            obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
              hc.continuousOn
            refine Integrable.mono' (integrable_const M) hc.aestronglyMeasurable ?_
            filter_upwards [ae_iff.mpr hρ.support_subset] with p hp
            exact hM p hp
          have hrew : (fun p : ℝ × Vec3 => (p.1 ^ m0 * (q₁ + q₂).eval p.1) * Fv p.2) =
              fun p => (p.1 ^ m0 * q₁.eval p.1) * Fv p.2 + (p.1 ^ m0 * q₂.eval p.1) * Fv p.2 := by
            funext p; simp [Polynomial.eval_add]; ring
          rw [hrew, integral_add (hInt ρ₁ hρ₁ q₁) (hInt ρ₁ hρ₁ q₂),
            integral_add (hInt ρ₂ hρ₂ q₁) (hInt ρ₂ hρ₂ q₂), hq₁, hq₂]
        | monomial n a =>
          have hrew : (fun p : ℝ × Vec3 => (p.1 ^ m0 * (Polynomial.monomial n a).eval p.1) * Fv p.2) =
              fun p => a * (p.1 ^ (m0 + n) * (‖p.2‖ ^ 2) ^ j * MvPolynomial.eval (fun i => p.2 i) Y) := by
            funext p; simp only [Polynomial.eval_monomial, Fv, pow_add]; ring
          rw [hrew, integral_const_mul, integral_const_mul,
            hharm_mom ℓ j (m0 + n) Y hY hharm (by omega)]
      let Iset := Set.Icc lamMin lamMax
      let hdiv : C(Iset, ℝ) :=
        ⟨fun x => g x.1 / x.1 ^ m0,
          (hg.comp continuous_subtype_val).div (continuous_subtype_val.pow m0)
            (fun x => pow_ne_zero _ (lt_of_lt_of_le hlamMin x.2.1).ne')⟩
      obtain ⟨M_F, hM_F⟩ := (isCompact_closedBall (0 : Vec3) V).exists_bound_of_continuousOn
        hFv_cont.continuousOn
      have hM_F_nn : 0 ≤ M_F := (norm_nonneg (Fv 0)).trans (hM_F 0 (Metric.mem_closedBall_self hV.le))
      have hdiff_le : ∀ ε : ℝ, 0 < ε →
          |(∫ p, g p.1 * Fv p.2 ∂ρ₁) - (∫ p, g p.1 * Fv p.2 ∂ρ₂)| ≤ ε := by
        intro ε hε
        set Ctot : ℝ := (lamMax ^ m0) * (M_F + 1) * ((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal + 1)
        have hCtot : 0 < Ctot := by
          have : 0 < lamMax := hlamMin.trans hlam
          positivity
        obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap lamMin lamMax hdiv
          (ε / Ctot) (div_pos hε hCtot)
        have herr : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
            |(∫ p, g p.1 * Fv p.2 ∂ρ) - (∫ p, (p.1 ^ m0 * q.eval p.1) * Fv p.2 ∂ρ)| ≤
              (ε / Ctot) * lamMax ^ m0 * (M_F + 1) * (ρ Set.univ).toReal := by
          intro ρ hρ
          have := hρ.isFinite
          have hIntg : Integrable (fun p : ℝ × Vec3 => g p.1 * Fv p.2) ρ := by
            have hc : Continuous (fun p : ℝ × Vec3 => g p.1 * Fv p.2) :=
              (hg.comp continuous_fst).mul (hFv_cont.comp continuous_snd)
            obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
              hc.continuousOn
            refine Integrable.mono' (integrable_const M) hc.aestronglyMeasurable ?_
            filter_upwards [ae_iff.mpr hρ.support_subset] with p hp; exact hM p hp
          have hIntq : Integrable (fun p : ℝ × Vec3 => (p.1 ^ m0 * q.eval p.1) * Fv p.2) ρ := by
            have hc : Continuous (fun p : ℝ × Vec3 => (p.1 ^ m0 * q.eval p.1) * Fv p.2) :=
              ((continuous_fst.pow m0).mul (q.continuous.comp continuous_fst)).mul
                (hFv_cont.comp continuous_snd)
            obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
              hc.continuousOn
            refine Integrable.mono' (integrable_const M) hc.aestronglyMeasurable ?_
            filter_upwards [ae_iff.mpr hρ.support_subset] with p hp; exact hM p hp
          rw [← integral_sub hIntg hIntq, ← Real.norm_eq_abs]
          calc ‖∫ p, (g p.1 * Fv p.2 - (p.1 ^ m0 * q.eval p.1) * Fv p.2) ∂ρ‖
              ≤ ∫ p, ‖g p.1 * Fv p.2 - (p.1 ^ m0 * q.eval p.1) * Fv p.2‖ ∂ρ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _, (ε / Ctot) * lamMax ^ m0 * (M_F + 1) ∂ρ := by
                refine integral_mono_ae (hIntg.sub hIntq).norm (integrable_const _) ?_
                filter_upwards [ae_iff.mpr hρ.support_subset] with p hp
                have hxpos : 0 < p.1 := lt_of_lt_of_le hlamMin hp.1.1
                have hqbound : ‖q.eval p.1 - g p.1 / p.1 ^ m0‖ < ε / Ctot := by
                  have := ContinuousMap.norm_coe_le_norm (q.toContinuousMapOn Iset - hdiv) ⟨p.1, hp.1⟩
                  exact lt_of_le_of_lt this hq
                have hrew : g p.1 * Fv p.2 - (p.1 ^ m0 * q.eval p.1) * Fv p.2 =
                    -(p.1 ^ m0 * (q.eval p.1 - g p.1 / p.1 ^ m0) * Fv p.2) := by
                  have hne : p.1 ^ m0 ≠ 0 := pow_ne_zero _ hxpos.ne'
                  field_simp [hne]; ring
                rw [hrew, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hxpos.le _)]
                have h1 : p.1 ^ m0 ≤ lamMax ^ m0 := pow_le_pow_left₀ hxpos.le hp.1.2 _
                have h2 : ‖Fv p.2‖ ≤ M_F + 1 := (hM_F p.2 hp.2).trans (by linarith)
                have h3 : 0 ≤ ε / Ctot := div_nonneg hε.le hCtot.le
                have h4 : 0 ≤ M_F + 1 := by linarith
                calc p.1 ^ m0 * ‖q.eval p.1 - g p.1 / p.1 ^ m0‖ * ‖Fv p.2‖
                    ≤ lamMax ^ m0 * (ε / Ctot) * (M_F + 1) := by
                      have := mul_le_mul h1 hqbound.le (norm_nonneg _) (pow_nonneg (hlamMin.trans hlam).le _)
                      exact mul_le_mul this h2 (norm_nonneg _) (mul_nonneg (pow_nonneg (hlamMin.trans hlam).le _) h3)
                  _ = (ε / Ctot) * lamMax ^ m0 * (M_F + 1) := by ring
            _ = (ε / Ctot) * lamMax ^ m0 * (M_F + 1) * (ρ Set.univ).toReal := by
                rw [integral_const, smul_eq_mul, mul_comm]; rfl
        have h1 := herr ρ₁ hρ₁
        have h2 := herr ρ₂ hρ₂
        have htri : |(∫ p, g p.1 * Fv p.2 ∂ρ₁) - (∫ p, g p.1 * Fv p.2 ∂ρ₂)| ≤
            |(∫ p, g p.1 * Fv p.2 ∂ρ₁) - (∫ p, (p.1 ^ m0 * q.eval p.1) * Fv p.2 ∂ρ₁)| +
            |(∫ p, g p.1 * Fv p.2 ∂ρ₂) - (∫ p, (p.1 ^ m0 * q.eval p.1) * Fv p.2 ∂ρ₂)| := by
          rw [hpoly_eq q]
          have := abs_sub_le (∫ p, g p.1 * Fv p.2 ∂ρ₁)
            (∫ p, (p.1 ^ m0 * q.eval p.1) * Fv p.2 ∂ρ₂) (∫ p, g p.1 * Fv p.2 ∂ρ₂)
          rwa [abs_sub_comm (∫ p, (p.1 ^ m0 * q.eval p.1) * Fv p.2 ∂ρ₂)] at this
        have hbound : (ε / Ctot) * lamMax ^ m0 * (M_F + 1) * (ρ₁ Set.univ).toReal +
            (ε / Ctot) * lamMax ^ m0 * (M_F + 1) * (ρ₂ Set.univ).toReal ≤ ε := by
          have hfact : (ε / Ctot) * lamMax ^ m0 * (M_F + 1) * (ρ₁ Set.univ).toReal +
              (ε / Ctot) * lamMax ^ m0 * (M_F + 1) * (ρ₂ Set.univ).toReal =
              ε * ((lamMax ^ m0 * (M_F + 1) * ((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal)) / Ctot) := by
            ring
          rw [hfact]
          have hle1 : lamMax ^ m0 * (M_F + 1) * ((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal) ≤ Ctot := by
            dsimp only [Ctot]
            have : 0 ≤ lamMax ^ m0 * (M_F + 1) := by
              have : 0 < lamMax := hlamMin.trans hlam; positivity
            nlinarith
          have hdiv1 : (lamMax ^ m0 * (M_F + 1) * ((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal)) / Ctot ≤ 1 :=
            (div_le_one hCtot).mpr hle1
          nlinarith
        linarith
      have hzero : |(∫ p, g p.1 * Fv p.2 ∂ρ₁) - (∫ p, g p.1 * Fv p.2 ∂ρ₂)| = 0 := by
        by_contra hne
        have hpos : 0 < |(∫ p, g p.1 * Fv p.2 ∂ρ₁) - (∫ p, g p.1 * Fv p.2 ∂ρ₂)| :=
          lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        have := hdiff_le (|(∫ p, g p.1 * Fv p.2 ∂ρ₁) - (∫ p, g p.1 * Fv p.2 ∂ρ₂)| / 2) (by linarith)
        linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
    intro g P hg
    have hIntP : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        ∀ R : MvPolynomial (Fin 3) ℝ,
          Integrable (fun p : ℝ × Vec3 => g p.1 * MvPolynomial.eval (fun i => p.2 i) R) ρ := by
      intro ρ hρ R
      have := hρ.isFinite
      have hc : Continuous (fun p : ℝ × Vec3 => g p.1 * MvPolynomial.eval (fun i => p.2 i) R) :=
        (hg.comp continuous_fst).mul
          ((MvPolynomial.continuous_eval (p := R)).comp
            ((continuous_pi fun i => (EuclideanSpace.proj i).continuous).comp continuous_snd))
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)).exists_bound_of_continuousOn
        hc.continuousOn
      refine Integrable.mono' (integrable_const M) hc.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hρ.support_subset] with p hp; exact hM p hp
    have hhom : ∀ (m : ℕ) (R : MvPolynomial (Fin 3) ℝ), R.IsHomogeneous m →
        ∫ p, g p.1 * MvPolynomial.eval (fun i => p.2 i) R ∂ρ₁ =
        ∫ p, g p.1 * MvPolynomial.eval (fun i => p.2 i) R ∂ρ₂ := by
      intro m R hR
      obtain ⟨H, hH_hom, hH_harm, hR_eq⟩ := exists_harmonic_decomp_homogeneous m R hR
      rw [hR_eq]
      have hrew : ∀ p : ℝ × Vec3,
          g p.1 * MvPolynomial.eval (fun i => p.2 i) (∑ j ∈ Finset.range (m / 2 + 1), Q3 ^ j * H j) =
          ∑ j ∈ Finset.range (m / 2 + 1),
            g p.1 * ((‖p.2‖ ^ 2) ^ j * MvPolynomial.eval (fun i => p.2 i) (H j)) := by
        intro p
        simp only [map_sum, map_mul, map_pow, eval_Q3, Finset.mul_sum]
      simp_rw [hrew]
      rw [integral_finsetSum _ fun j _ => ?_, integral_finsetSum _ fun j _ => ?_]
      · exact Finset.sum_congr rfl fun j _ => hsingle g (m - 2 * j) j (H j) hg (hH_hom j) (hH_harm j)
      · simpa only [map_mul, map_pow, eval_Q3] using hIntP ρ₂ hρ₂ (Q3 ^ j * H j)
      · simpa only [map_mul, map_pow, eval_Q3] using hIntP ρ₁ hρ₁ (Q3 ^ j * H j)
    rw [← MvPolynomial.sum_homogeneousComponent P]
    have hrew : ∀ p : ℝ × Vec3,
        g p.1 * MvPolynomial.eval (fun i => p.2 i)
          (∑ m ∈ Finset.range (P.totalDegree + 1), MvPolynomial.homogeneousComponent m P) =
        ∑ m ∈ Finset.range (P.totalDegree + 1),
          g p.1 * MvPolynomial.eval (fun i => p.2 i) (MvPolynomial.homogeneousComponent m P) := by
      intro p; simp only [map_sum, Finset.mul_sum]
    simp_rw [hrew]
    rw [integral_finsetSum _ fun m _ => hIntP ρ₁ hρ₁ _,
      integral_finsetSum _ fun m _ => hIntP ρ₂ hρ₂ _]
    exact Finset.sum_congr rfl fun m _ =>
      hhom m _ (MvPolynomial.homogeneousComponent_isHomogeneous m P)
  -- Step 4: Stone-Weierstrass on K = [lamMin, lamMax] × closedBall 0 V gives ρ₁ = ρ₂!
  let K : Set (ℝ × Vec3) := Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) V)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine measure_eq_of_integral_eq_continuous hK hρ₁.support_subset hρ₂.support_subset fun f => ?_
  let fLam : C(K, ℝ) := ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
  let fV0 : C(K, ℝ) :=
    ⟨fun p => p.1.2 0, (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  let fV1 : C(K, ℝ) :=
    ⟨fun p => p.1.2 1, (EuclideanSpace.proj (1 : Fin 3)).continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  let fV2 : C(K, ℝ) :=
    ⟨fun p => p.1.2 2, (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ {fLam, fV0, fV1, fV2}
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
  have hA_eq : ∀ u ∈ A,
      ∫ x, (if h : x ∈ K then u ⟨x, h⟩ else 0) ∂ρ₁ =
      ∫ x, (if h : x ∈ K then u ⟨x, h⟩ else 0) ∂ρ₂ := by
    let B : Subalgebra ℝ C(K, ℝ) :=
      { carrier := { u : C(K, ℝ) | ∃ (n : ℕ) (gs : Fin n → Polynomial ℝ) (Ps : Fin n → MvPolynomial (Fin 3) ℝ),
          ∀ x : K, u x = ∑ i : Fin n, (gs i).eval x.1.1 * MvPolynomial.eval (fun j => x.1.2 j) (Ps i) }
        mul_mem' := by
          rintro u v ⟨n, g1, P1, hu⟩ ⟨m, g2, P2, hv⟩
          refine ⟨n * m, fun k => g1 (finProdFinEquiv.symm k).1 * g2 (finProdFinEquiv.symm k).2,
            fun k => P1 (finProdFinEquiv.symm k).1 * P2 (finProdFinEquiv.symm k).2, fun x => ?_⟩
          rw [ContinuousMap.mul_apply, hu x, hv x, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Equiv.symm_apply_apply, Polynomial.eval_mul, map_mul]
          ring
        one_mem' := ⟨1, fun _ => 1, fun _ => 1, fun x => by simp⟩
        add_mem' := by
          rintro u v ⟨n, g1, P1, hu⟩ ⟨m, g2, P2, hv⟩
          refine ⟨n + m, Fin.append g1 g2, Fin.append P1 P2, fun x => ?_⟩
          simp only [ContinuousMap.add_apply, hu x, hv x, Fin.sum_univ_add,
            Fin.append_left, Fin.append_right]
        zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun x => by simp⟩
        algebraMap_mem' := fun r => ⟨1, fun _ => Polynomial.C r, fun _ => 1, fun x => by simp⟩ }
    have hAB : A ≤ B := by
      refine Algebra.adjoin_le ?_
      rintro u (rfl | rfl | rfl | rfl)
      · exact ⟨1, fun _ => Polynomial.X, fun _ => 1, fun x => by simp [fLam]⟩
      · exact ⟨1, fun _ => 1, fun _ => MvPolynomial.X 0, fun x => by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Polynomial.eval_one, one_mul, MvPolynomial.eval_X]; rfl⟩
      · exact ⟨1, fun _ => 1, fun _ => MvPolynomial.X 1, fun x => by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Polynomial.eval_one, one_mul, MvPolynomial.eval_X]; rfl⟩
      · exact ⟨1, fun _ => 1, fun _ => MvPolynomial.X 2, fun x => by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Polynomial.eval_one, one_mul, MvPolynomial.eval_X]; rfl⟩
    intro u hu
    obtain ⟨n, gs, Ps, hu_eq⟩ := hAB hu
    have hInt : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        ∀ i : Fin n, Integrable (fun p : ℝ × Vec3 =>
          (gs i).eval p.1 * MvPolynomial.eval (fun j => p.2 j) (Ps i)) ρ := by
      intro ρ hρ i
      have := hρ.isFinite
      have hc : Continuous (fun p : ℝ × Vec3 =>
          (gs i).eval p.1 * MvPolynomial.eval (fun j => p.2 j) (Ps i)) :=
        ((gs i).continuous.comp continuous_fst).mul
          ((MvPolynomial.continuous_eval (p := Ps i)).comp
            ((continuous_pi fun j => (EuclideanSpace.proj j).continuous).comp continuous_snd))
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
      refine Integrable.mono' (integrable_const M) hc.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hρ.support_subset] with p hp; exact hM p hp
    have hrew : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        ∫ x, (if h : x ∈ K then u ⟨x, h⟩ else 0) ∂ρ =
          ∑ i : Fin n, ∫ p, (gs i).eval p.1 * MvPolynomial.eval (fun j => p.2 j) (Ps i) ∂ρ := by
      intro ρ hρ
      rw [← integral_finsetSum _ fun i _ => hInt ρ hρ i]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hρ.support_subset] with p hp
      rw [dite_eq_left hp, hu_eq ⟨p, hp⟩]
    rw [hrew ρ₁ hρ₁, hrew ρ₂ hρ₂]
    exact Finset.sum_congr rfl fun i _ => hcont_poly _ (Ps i) (gs i).continuous
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hdiff_le : ∀ ε : ℝ, 0 < ε →
      |(∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₁) -
       (∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₂)| ≤ ε := by
    intro ε hε
    set Ctot : ℝ := (ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal + 1
    have hCtot : 0 < Ctot := by positivity
    have hmem : f ∈ A.topologicalClosure := by rw [hdense]; trivial
    obtain ⟨u, huA, hfu⟩ := Metric.mem_closure_iff.mp hmem (ε / Ctot) (div_pos hε hCtot)
    have herr : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure lamMin lamMax V ρ →
        |(∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ) -
         (∫ x, (if h : x ∈ K then u ⟨x, h⟩ else 0) ∂ρ)| ≤ (ε / Ctot) * (ρ Set.univ).toReal := by
      intro ρ hρ
      have := hρ.isFinite
      have hInt : ∀ g : C(K, ℝ), Integrable (fun x => if h : x ∈ K then g ⟨x, h⟩ else 0) ρ := by
        intro g
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
        refine Integrable.mono' (integrable_const (max M 0)) ?_ ?_
        · have hm : Measurable (fun x : ℝ × Vec3 => if h : x ∈ K then g ⟨x, h⟩ else 0) :=
            Measurable.dite g.continuous.measurable measurable_const hK.isClosed.measurableSet
          exact hm.aestronglyMeasurable
        · filter_upwards with x
          split_ifs with hx
          · exact (hM ⟨x, hx⟩ (Set.mem_univ _)).trans (le_max_left _ _)
          · simp
      rw [← integral_sub (hInt f) (hInt u), ← Real.norm_eq_abs]
      calc ‖∫ x, ((if h : x ∈ K then f ⟨x, h⟩ else 0) - (if h : x ∈ K then u ⟨x, h⟩ else 0)) ∂ρ‖
          ≤ ∫ x, ‖(if h : x ∈ K then f ⟨x, h⟩ else 0) - (if h : x ∈ K then u ⟨x, h⟩ else 0)‖ ∂ρ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, (ε / Ctot) ∂ρ := by
            refine integral_mono_ae ((hInt f).sub (hInt u)).norm (integrable_const _) ?_
            filter_upwards with x
            split_ifs with hx
            · have := ContinuousMap.dist_apply_le_dist (f := f) (g := u) (⟨x, hx⟩ : K)
              rw [Real.dist_eq] at this
              exact this.trans hfu.le
            · simp [div_nonneg hε.le hCtot.le]
        _ = (ε / Ctot) * (ρ Set.univ).toReal := by
            rw [integral_const, smul_eq_mul, mul_comm]; rfl
    have h1 := herr ρ₁ hρ₁
    have h2 := herr ρ₂ hρ₂
    have htri : |(∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₁) -
        (∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₂)| ≤
        |(∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₁) -
         (∫ x, (if h : x ∈ K then u ⟨x, h⟩ else 0) ∂ρ₁)| +
        |(∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₂) -
         (∫ x, (if h : x ∈ K then u ⟨x, h⟩ else 0) ∂ρ₂)| := by
      rw [hA_eq u huA]
      have := abs_sub_le (∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₁)
        (∫ x, (if h : x ∈ K then u ⟨x, h⟩ else 0) ∂ρ₂)
        (∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₂)
      rwa [abs_sub_comm (∫ x, (if h : x ∈ K then u ⟨x, h⟩ else 0) ∂ρ₂)] at this
    have hbound : (ε / Ctot) * (ρ₁ Set.univ).toReal + (ε / Ctot) * (ρ₂ Set.univ).toReal ≤ ε := by
      have : (ε / Ctot) * (ρ₁ Set.univ).toReal + (ε / Ctot) * (ρ₂ Set.univ).toReal =
          ε * (((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal) / Ctot) := by ring
      rw [this]
      have hdiv : ((ρ₁ Set.univ).toReal + (ρ₂ Set.univ).toReal) / Ctot ≤ 1 :=
        (div_le_one hCtot).mpr (by dsimp only [Ctot]; linarith)
      nlinarith
    linarith
  set d := |(∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₁) -
      (∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₂)|
  have hzero : d = 0 := by
    by_contra hne
    have hpos : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have := hdiff_le (d / 2) (by linarith)
    linarith
  have hzero' : |(∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₁) -
      (∫ x, (if h : x ∈ K then f ⟨x, h⟩ else 0) ∂ρ₂)| = 0 := by
    convert hzero
  convert sub_eq_zero.mp (abs_eq_zero.mp hzero')

/-! ## 4. Two-Cycle Quartic Ideal Generation, Primality of `Q3`, and Kelvin Inversion -/

/-- Evaluation of `obliqueCoordPoly cfg k` at `c : Vec3` equals `(obliqueEquiv cfg).symm c k`. -/
lemma eval_obliqueCoordPoly (cfg : TwoCycleConfig) (c : Vec3) (k : Fin 3) :
    MvPolynomial.eval (fun i => c i) (obliqueCoordPoly cfg k) = (obliqueEquiv cfg).symm c k := by
  have heq : (obliqueEquiv cfg) ((obliqueEquiv cfg).symm c) = c := (obliqueEquiv cfg).apply_symm_apply c
  have hfwd : ∀ p : Fin 3 → ℝ, obliqueEquiv cfg p = p 0 • cfg.e1 + p 1 • cfg.e2 + p 2 • cfg.e3 := by
    intro p; rfl
  have hinner : ∀ u : Vec3, ∑ i : Fin 3, u i * c i = inner ℝ c u := by
    intro u
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, mul_comm]
  unfold obliqueCoordPoly
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  set p := (obliqueEquiv cfg).symm c
  have hc_eq : c = p 0 • cfg.e1 + p 1 • cfg.e2 + p 2 • cfg.e3 := heq.symm
  have hs : 1 - cfg.d ^ 2 ≠ 0 := by
    have hd := abs_lt.mp cfg.hd
    dsimp only [TwoCycleConfig.d]; nlinarith
  have he1 : inner ℝ cfg.e1 cfg.e1 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he1]; norm_num
  have he2 : inner ℝ cfg.e2 cfg.e2 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he2]; norm_num
  have he3 : inner ℝ cfg.e3 cfg.e3 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he3]; norm_num
  have h21 : inner ℝ cfg.e2 cfg.e1 = 0 := by rw [real_inner_comm]; exact cfg.h12
  have h31 : inner ℝ cfg.e3 cfg.e1 = 0 := by rw [real_inner_comm]; exact cfg.h13
  have h32 : inner ℝ cfg.e3 cfg.e2 = cfg.d := by rw [real_inner_comm]; rfl
  fin_cases k
  · simp only [hinner]
    rw [hc_eq, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp [h21, h31, cfg.he1, p]
  · simp only [hinner, inner_smul_right, inner_sub_right]
    rw [hc_eq, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, cfg.h12, cfg.h13, he2, he3, h32,
      show inner ℝ cfg.e2 cfg.e3 = cfg.d from rfl]
    change (1 - cfg.d ^ 2)⁻¹ * (p 0 * 0 + p 1 * 1 + p 2 * cfg.d - cfg.d * (p 0 * 0 + p 1 * cfg.d + p 2 * 1)) = p 1
    field_simp [hs]; ring
  · simp only [hinner, inner_smul_right, inner_sub_right]
    rw [hc_eq, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, cfg.h12, cfg.h13, he2, he3, h32,
      show inner ℝ cfg.e2 cfg.e3 = cfg.d from rfl]
    change (1 - cfg.d ^ 2)⁻¹ * (p 0 * 0 + p 1 * cfg.d + p 2 * 1 - cfg.d * (p 0 * 0 + p 1 * 1 + p 2 * cfg.d)) = p 2
    field_simp [hs]; ring

/-- Linear change-of-variables algebra equivalence on `MvPolynomial (Fin 3) ℝ` sending
standard oblique coordinates `(X₀, X₁, X₂)` to `(obliqueCoordPoly cfg 0, 1, 2)`. -/
noncomputable def obliquePolyEquiv (cfg : TwoCycleConfig) :
    MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (obliqueCoordPoly cfg))
    (MvPolynomial.aeval fun i : Fin 3 =>
      MvPolynomial.C (cfg.e1 i) * MvPolynomial.X 0 +
      MvPolynomial.C (cfg.e2 i) * MvPolynomial.X 1 +
      MvPolynomial.C (cfg.e3 i) * MvPolynomial.X 2)
    (by
      apply MvPolynomial.algHom_ext; intro i
      apply mvPoly_ext_eval
      intro x
      have heval : ∀ (P : MvPolynomial (Fin 3) ℝ),
          MvPolynomial.eval x (MvPolynomial.aeval (obliqueCoordPoly cfg) P) =
            MvPolynomial.eval ((obliqueEquiv cfg).symm (WithLp.toLp 2 x)) P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p k ih =>
          rw [map_mul, map_mul, map_mul, ih]
          simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X]
          rw [eval_obliqueCoordPoly cfg (WithLp.toLp 2 x) k]
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, heval, map_add,
        map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hback := (obliqueEquiv cfg).apply_symm_apply (WithLp.toLp 2 x)
      have hi : ((obliqueEquiv cfg) ((obliqueEquiv cfg).symm (WithLp.toLp 2 x))) i = x i :=
        congr_arg (fun v : Vec3 => v i) hback
      have hdef : ((obliqueEquiv cfg) ((obliqueEquiv cfg).symm (WithLp.toLp 2 x))) i =
          (obliqueEquiv cfg).symm (WithLp.toLp 2 x) 0 * cfg.e1 i +
          (obliqueEquiv cfg).symm (WithLp.toLp 2 x) 1 * cfg.e2 i +
          (obliqueEquiv cfg).symm (WithLp.toLp 2 x) 2 * cfg.e3 i := rfl
      rw [← hi, hdef]
      simp only [eval_obliqueCoordPoly cfg (WithLp.toLp 2 x)]
      ring)
    (by
      apply MvPolynomial.algHom_ext; intro k
      apply mvPoly_ext_eval
      intro p
      have heval_inv : ∀ (P : MvPolynomial (Fin 3) ℝ),
          MvPolynomial.eval p (MvPolynomial.aeval (fun i : Fin 3 =>
              MvPolynomial.C (cfg.e1 i) * MvPolynomial.X 0 +
              MvPolynomial.C (cfg.e2 i) * MvPolynomial.X 1 +
              MvPolynomial.C (cfg.e3 i) * MvPolynomial.X 2) P) =
            MvPolynomial.eval (fun i => (obliqueEquiv cfg p) i) P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X q i ih =>
          rw [map_mul, map_mul, map_mul, ih]
          simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X, map_add]
          have : (obliqueEquiv cfg p) i = cfg.e1 i * p 0 + cfg.e2 i * p 1 + cfg.e3 i * p 2 := by
            change (p 0 • cfg.e1 + p 1 • cfg.e2 + p 2 • cfg.e3) i = _
            simp [mul_comm]
          rw [this]
          simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, heval_inv]
      rw [eval_obliqueCoordPoly, (obliqueEquiv cfg).symm_apply_apply]
      simp)

lemma eval_obliquePolyEquiv (cfg : TwoCycleConfig) (c : Vec3) (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.eval (fun i => c i) (obliquePolyEquiv cfg P) =
      MvPolynomial.eval ((obliqueEquiv cfg).symm c) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    change MvPolynomial.eval (fun i => c i) (obliquePolyEquiv cfg (algebraMap ℝ _ a)) = _
    rw [AlgEquiv.commutes]
    simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k ih =>
    rw [map_mul, map_mul, map_mul, ih]
    simp only [MvPolynomial.eval_X]
    rw [show obliquePolyEquiv cfg (MvPolynomial.X k) = obliqueCoordPoly cfg k from by
      simp [obliquePolyEquiv], eval_obliqueCoordPoly]

lemma eval_obliquePolyEquiv_symm (cfg : TwoCycleConfig) (p : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.eval p ((obliquePolyEquiv cfg).symm P) =
      MvPolynomial.eval (fun i => (obliqueEquiv cfg p) i) P := by
  have h := eval_obliquePolyEquiv cfg (obliqueEquiv cfg p) ((obliquePolyEquiv cfg).symm P)
  simpa using h.symm

/-- Linear algebra equivalences preserve `totalDegree`. -/
lemma totalDegree_aeval_le_of_deg_le_one (f : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial (Fin 3) ℝ) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  calc (MvPolynomial.C (P.coeff s) * s.prod fun i e => f i ^ e).totalDegree
      ≤ (MvPolynomial.C (P.coeff s)).totalDegree + (s.prod fun i e => f i ^ e).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = (s.prod fun i e => f i ^ e).totalDegree := by simp
    _ = (∏ i : Fin 3, f i ^ s i).totalDegree := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    _ ≤ ∑ i : Fin 3, (f i ^ s i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i : Fin 3, s i := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc (f i ^ s i).totalDegree ≤ s i * (f i).totalDegree := MvPolynomial.totalDegree_pow _ _
          _ ≤ s i * 1 := Nat.mul_le_mul_left _ (hf i)
          _ = s i := mul_one _
    _ = s.sum fun _ e => e := (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
    _ ≤ P.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hs

lemma totalDegree_obliquePolyEquiv (cfg : TwoCycleConfig) (P : MvPolynomial (Fin 3) ℝ) :
    (obliquePolyEquiv cfg P).totalDegree = P.totalDegree := by
  have h1 : ∀ k : Fin 3, (obliqueCoordPoly cfg k).totalDegree ≤ 1 := by
    intro k
    unfold obliqueCoordPoly
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro i _
    calc (MvPolynomial.C _ * MvPolynomial.X i).totalDegree
        ≤ (MvPolynomial.C _).totalDegree + (MvPolynomial.X i).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_X]
      _ = 1 := by norm_num
  have h2 : ∀ i : Fin 3, (MvPolynomial.C (cfg.e1 i) * MvPolynomial.X 0 +
      MvPolynomial.C (cfg.e2 i) * MvPolynomial.X 1 +
      MvPolynomial.C (cfg.e3 i) * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    intro i
    have hterm : ∀ (a : ℝ) (j : Fin 3),
        (MvPolynomial.C a * MvPolynomial.X j : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
      intro a j
      calc (MvPolynomial.C a * MvPolynomial.X j).totalDegree
          ≤ (MvPolynomial.C a).totalDegree + (MvPolynomial.X j).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_X]
        _ = 1 := by norm_num
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (hterm _ 0) (hterm _ 1))) (hterm _ 2))
  apply le_antisymm
  · exact totalDegree_aeval_le_of_deg_le_one _ h1 P
  · have h := totalDegree_aeval_le_of_deg_le_one _ h2 (obliquePolyEquiv cfg P)
    have hinv : MvPolynomial.aeval (fun i : Fin 3 =>
        MvPolynomial.C (cfg.e1 i) * MvPolynomial.X 0 +
        MvPolynomial.C (cfg.e2 i) * MvPolynomial.X 1 +
        MvPolynomial.C (cfg.e3 i) * MvPolynomial.X 2) (obliquePolyEquiv cfg P) = P :=
      (obliquePolyEquiv cfg).symm_apply_apply P
    rwa [hinv] at h

/-- The standard oblique quartic `(X₀² - a² - b² + X₁² + X₂²)² - 4 (a² - X₁²)(b² - X₂²)`. -/
noncomputable def stdTwoCycleQuartic (a b : ℝ) : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (a ^ 2) - MvPolynomial.C (b ^ 2) +
    MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) ^ 2 -
    MvPolynomial.C 4 * (MvPolynomial.C (a ^ 2) - MvPolynomial.X 1 ^ 2) *
      (MvPolynomial.C (b ^ 2) - MvPolynomial.X 2 ^ 2)

lemma obliquePolyEquiv_stdTwoCycleQuartic (cfg : TwoCycleConfig) :
    obliquePolyEquiv cfg (stdTwoCycleQuartic cfg.a cfg.b) = twoCycleQuartic cfg := by
  simp [obliquePolyEquiv, stdTwoCycleQuartic, twoCycleQuartic]

lemma totalDegree_stdTwoCycleQuartic (a b : ℝ) :
    (stdTwoCycleQuartic a b).totalDegree = 4 := by
  have hle : (stdTwoCycleQuartic a b).totalDegree ≤ 4 := by
    unfold stdTwoCycleQuartic
    have hdegX : ∀ i : Fin 3, (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
      intro i
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    have hdegC : ∀ c : ℝ, (MvPolynomial.C c : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := fun c => by simp
    have h1 : (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (a ^ 2) - MvPolynomial.C (b ^ 2) +
        MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
      have ha2 : (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (a ^ 2) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
        rw [sub_eq_add_neg]; exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hdegX 0) (by rw [MvPolynomial.totalDegree_neg]; exact hdegC _))
      have hb2 : (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (a ^ 2) - MvPolynomial.C (b ^ 2) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
        rw [sub_eq_add_neg]; exact (MvPolynomial.totalDegree_add _ _).trans (max_le ha2 (by rw [MvPolynomial.totalDegree_neg]; exact hdegC _))
      have hc2 : (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (a ^ 2) - MvPolynomial.C (b ^ 2) + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le hb2 (hdegX 1))
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le hc2 (hdegX 2))
    have h2 : (MvPolynomial.C (a ^ 2) - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hdegC _) (by rw [MvPolynomial.totalDegree_neg]; exact hdegX 1))
    have h3 : (MvPolynomial.C (b ^ 2) - MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hdegC _) (by rw [MvPolynomial.totalDegree_neg]; exact hdegX 2))
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    · rw [MvPolynomial.totalDegree_neg]
      have hm1 : (MvPolynomial.C 4 * (MvPolynomial.C (a ^ 2) - MvPolynomial.X 1 ^ 2) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
        have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (4 : ℝ)) (MvPolynomial.C (a ^ 2) - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℝ)
        rw [MvPolynomial.totalDegree_C, zero_add] at hmul
        exact hmul.trans h2
      have hmul2 := MvPolynomial.totalDegree_mul
        (MvPolynomial.C (4 : ℝ) * (MvPolynomial.C (a ^ 2) - MvPolynomial.X 1 ^ 2))
        (MvPolynomial.C (b ^ 2) - MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℝ)
      omega
  have hge : 4 ≤ (stdTwoCycleQuartic a b).totalDegree := by
    have hcoeff : (stdTwoCycleQuartic a b).coeff (Finsupp.single (0 : Fin 3) 4) = 1 := by
      -- Evaluate at `(t, 0, 0)` to read off the `X₀⁴` coefficient via univariate polynomial!
      let q : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, 0, 0] (stdTwoCycleQuartic a b)
      have hq : q = (Polynomial.X ^ 2 - Polynomial.C (a ^ 2) - Polynomial.C (b ^ 2)) ^ 2 -
          Polynomial.C (4 * a ^ 2 * b ^ 2) := by
        simp only [q, stdTwoCycleQuartic, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat]
        ring
      have hq4 : q.coeff 4 = 1 := by
        rw [hq]
        have hexp : (Polynomial.X ^ 2 - Polynomial.C (a ^ 2) - Polynomial.C (b ^ 2)) ^ 2 -
            Polynomial.C (4 * a ^ 2 * b ^ 2) =
            Polynomial.X ^ 4 + Polynomial.C (-2 * (a ^ 2 + b ^ 2)) * Polynomial.X ^ 2 +
            Polynomial.C ((a ^ 2 - b ^ 2) ^ 2) := by
          simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat]
          ring
        rw [hexp]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C]
        norm_num
      have hq_eq : q.coeff 4 = (stdTwoCycleQuartic a b).coeff (Finsupp.single (0 : Fin 3) 4) := by
        dsimp only [q]
        conv_lhs => rw [MvPolynomial.as_sum (stdTwoCycleQuartic a b), map_sum, Polynomial.finsetSum_coeff]
        have hterm : ∀ s ∈ (stdTwoCycleQuartic a b).support,
            ((MvPolynomial.aeval ![Polynomial.X, 0, 0])
              (MvPolynomial.monomial s ((stdTwoCycleQuartic a b).coeff s))).coeff 4 =
            if s = Finsupp.single (0 : Fin 3) 4 then (stdTwoCycleQuartic a b).coeff s else 0 := by
          intro s _
          rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          by_cases h1 : s 1 = 0
          · by_cases h2 : s 2 = 0
            · simp only [h1, h2, pow_zero, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              by_cases h0 : s 0 = 4
              · have hs : s = Finsupp.single (0 : Fin 3) 4 := by
                  ext i; fin_cases i <;> simp [h0, h1, h2]
                simp [hs]
              · have hs : s ≠ Finsupp.single (0 : Fin 3) 4 := fun h => h0 (by simp [h])
                simp [hs, Ne.symm h0]
            · have hs : s ≠ Finsupp.single (0 : Fin 3) 4 := fun h => h2 (by simp [h])
              simp [zero_pow h2, hs]
          · have hs : s ≠ Finsupp.single (0 : Fin 3) 4 := fun h => h1 (by simp [h])
            simp [zero_pow h1, hs]
        rw [Finset.sum_congr rfl hterm]
        by_cases hmem : Finsupp.single (0 : Fin 3) 4 ∈ (stdTwoCycleQuartic a b).support
        · rw [Finset.sum_eq_single (Finsupp.single (0 : Fin 3) 4)]
          · simp
          · intro s _ hs; exact ite_eq_right hs
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero (fun s hs => ite_eq_right (by rintro rfl; exact hmem hs)),
            MvPolynomial.notMem_support_iff.mp hmem]
      rw [← hq_eq, hq4]
    have hmem : Finsupp.single (0 : Fin 3) 4 ∈ (stdTwoCycleQuartic a b).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]; norm_num
    have hsup : (Finsupp.single (0 : Fin 3) 4).sum (fun _ e => e) ≤ (stdTwoCycleQuartic a b).totalDegree :=
      Finset.le_sup (f := fun s => s.sum fun _ e => e) hmem
    rw [Finsupp.sum_single_index (by rfl)] at hsup
    exact hsup
  omega

lemma twoCycleQuartic_totalDegree (cfg : TwoCycleConfig) :
    (twoCycleQuartic cfg).totalDegree = 4 := by
  rw [← obliquePolyEquiv_stdTwoCycleQuartic, totalDegree_obliquePolyEquiv,
    totalDegree_stdTwoCycleQuartic]

lemma twoCycleQuartic_ne_zero (cfg : TwoCycleConfig) :
    twoCycleQuartic cfg ≠ 0 := by
  intro h0
  have := twoCycleQuartic_totalDegree cfg
  rw [h0, MvPolynomial.totalDegree_zero] at this
  omega

/-- Ideal generation: `P` vanishes on `range (twoCycleVel cfg)` iff `twoCycleQuartic cfg ∣ P`. -/
lemma twoCycleQuartic_ideal_gen (cfg : TwoCycleConfig) (P : MvPolynomial (Fin 3) ℝ) :
    VanishesOnSet P (Set.range fun p : ℝ × ℝ => twoCycleVel cfg p.1 p.2) ↔
      twoCycleQuartic cfg ∣ P := by
  have hvan_G : VanishesOnSet (twoCycleQuartic cfg)
      (Set.range fun p : ℝ × ℝ => twoCycleVel cfg p.1 p.2) := by
    rintro c ⟨⟨α, δ⟩, rfl⟩
    rw [← obliquePolyEquiv_stdTwoCycleQuartic, eval_obliquePolyEquiv]
    have hob : (obliqueEquiv cfg).symm (twoCycleVel cfg α δ) =
        ![cfg.a * Real.cos α + cfg.b * Real.cos δ, cfg.a * Real.sin α, cfg.b * Real.sin δ] := by
      apply (obliqueEquiv cfg).injective
      rw [(obliqueEquiv cfg).apply_symm_apply]
      change twoCycleVel cfg α δ =
        (cfg.a * Real.cos α + cfg.b * Real.cos δ) • cfg.e1 +
        (cfg.a * Real.sin α) • cfg.e2 + (cfg.b * Real.sin δ) • cfg.e3
      unfold twoCycleVel
      simp only [smul_add, add_smul, mul_smul]
      abel
    rw [hob]
    simp only [stdTwoCycleQuartic, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h1 : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    have h2 : Real.sin δ ^ 2 = 1 - Real.cos δ ^ 2 := by linarith [Real.sin_sq_add_cos_sq δ]
    have hrew : ((cfg.a * Real.cos α + cfg.b * Real.cos δ) ^ 2 - cfg.a ^ 2 - cfg.b ^ 2 +
        (cfg.a * Real.sin α) ^ 2 + (cfg.b * Real.sin δ) ^ 2) ^ 2 -
        4 * (cfg.a ^ 2 - (cfg.a * Real.sin α) ^ 2) * (cfg.b ^ 2 - (cfg.b * Real.sin δ) ^ 2) =
        ((cfg.a * Real.cos α + cfg.b * Real.cos δ) ^ 2 - cfg.a ^ 2 - cfg.b ^ 2 +
          cfg.a ^ 2 * Real.sin α ^ 2 + cfg.b ^ 2 * Real.sin δ ^ 2) ^ 2 -
        4 * (cfg.a ^ 2 - cfg.a ^ 2 * Real.sin α ^ 2) * (cfg.b ^ 2 - cfg.b ^ 2 * Real.sin δ ^ 2) := by
      ring
    rw [hrew, h1, h2]
    ring
  constructor
  · intro hP
    let Pstd := (obliquePolyEquiv cfg).symm P
    suffices hdiv : stdTwoCycleQuartic cfg.a cfg.b ∣ Pstd by
      obtain ⟨Q, hQ⟩ := hdiv
      refine ⟨obliquePolyEquiv cfg Q, ?_⟩
      have := congr_arg (obliquePolyEquiv cfg) hQ
      simpa [Pstd, obliquePolyEquiv_stdTwoCycleQuartic] using this
    let e := MvPolynomial.finSuccEquiv ℝ 2
    let Gpoly : Polynomial (MvPolynomial (Fin 2) ℝ) := e (stdTwoCycleQuartic cfg.a cfg.b)
    let Ppoly : Polynomial (MvPolynomial (Fin 2) ℝ) := e Pstd
    have heC : ∀ r : ℝ, e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := fun r => by
      change (MvPolynomial.finSuccEquiv ℝ 2) (algebraMap ℝ _ r) = _
      rw [AlgEquiv.commutes]
      rfl
    have heX0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have heX1 : e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
      change (MvPolynomial.finSuccEquiv ℝ 2) (MvPolynomial.X (Fin.succ 0)) = _
      exact MvPolynomial.finSuccEquiv_X_succ
    have heX2 : e (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := by
      change (MvPolynomial.finSuccEquiv ℝ 2) (MvPolynomial.X (Fin.succ 1)) = _
      exact MvPolynomial.finSuccEquiv_X_succ
    have hGpoly_eq : Gpoly =
        (Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
          MvPolynomial.C (cfg.a ^ 2) - MvPolynomial.C (cfg.b ^ 2))) ^ 2 -
        Polynomial.C (MvPolynomial.C 4 * (MvPolynomial.C (cfg.a ^ 2) - MvPolynomial.X 0 ^ 2) *
          (MvPolynomial.C (cfg.b ^ 2) - MvPolynomial.X 1 ^ 2)) := by
      simp only [Gpoly, stdTwoCycleQuartic, map_sub, map_add, map_mul, map_pow,
        heX0, heX1, heX2, heC]
      ring
    have hGmonic : Gpoly.Monic := by
      rw [hGpoly_eq]
      set c1 : MvPolynomial (Fin 2) ℝ :=
        MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (cfg.a ^ 2) - MvPolynomial.C (cfg.b ^ 2)
      set c2 : MvPolynomial (Fin 2) ℝ :=
        MvPolynomial.C 4 * (MvPolynomial.C (cfg.a ^ 2) - MvPolynomial.X 0 ^ 2) *
          (MvPolynomial.C (cfg.b ^ 2) - MvPolynomial.X 1 ^ 2)
      have hexp : (Polynomial.X ^ 2 + Polynomial.C c1) ^ 2 - Polynomial.C c2 =
          Polynomial.X ^ 4 + (Polynomial.C (2 * c1) * Polynomial.X ^ 2 + Polynomial.C (c1 ^ 2 - c2)) := by
        simp only [map_mul, map_sub, map_pow, map_ofNat]
        ring
      rw [hexp]
      refine (Polynomial.monic_X_pow 4).add_of_left ?_
      have hd1 : (Polynomial.C (2 * c1) * Polynomial.X ^ 2).degree < (Polynomial.X ^ 4 : Polynomial (MvPolynomial (Fin 2) ℝ)).degree := by
        rw [Polynomial.degree_X_pow]
        calc (Polynomial.C (2 * c1) * Polynomial.X ^ 2).degree
            ≤ (Polynomial.C (2 * c1)).degree + (Polynomial.X ^ 2).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact le_rfl)
          _ < 4 := by decide
      have hd2 : (Polynomial.C (c1 ^ 2 - c2)).degree < (Polynomial.X ^ 4 : Polynomial (MvPolynomial (Fin 2) ℝ)).degree := by
        rw [Polynomial.degree_X_pow]
        exact Polynomial.degree_C_le.trans_lt (by decide)
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hd1 hd2)
    have hGdeg : Gpoly.natDegree = 4 := by
      rw [hGpoly_eq]
      set c1 : MvPolynomial (Fin 2) ℝ :=
        MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (cfg.a ^ 2) - MvPolynomial.C (cfg.b ^ 2)
      set c2 : MvPolynomial (Fin 2) ℝ :=
        MvPolynomial.C 4 * (MvPolynomial.C (cfg.a ^ 2) - MvPolynomial.X 0 ^ 2) *
          (MvPolynomial.C (cfg.b ^ 2) - MvPolynomial.X 1 ^ 2)
      have hexp : (Polynomial.X ^ 2 + Polynomial.C c1) ^ 2 - Polynomial.C c2 =
          Polynomial.X ^ 4 + (Polynomial.C (2 * c1) * Polynomial.X ^ 2 + Polynomial.C (c1 ^ 2 - c2)) := by
        simp only [map_mul, map_sub, map_pow, map_ofNat]
        ring
      rw [hexp, Polynomial.natDegree_add_eq_left_of_degree_lt]
      · simp
      · rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ (Polynomial.degree_C_le.trans_lt (by decide)))
        calc (Polynomial.C (2 * c1) * Polynomial.X ^ 2).degree
            ≤ (Polynomial.C (2 * c1)).degree + (Polynomial.X ^ 2).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact le_rfl)
          _ < 4 := by decide
    let Rpoly := Ppoly %ₘ Gpoly
    have hdiv_eq := Polynomial.modByMonic_add_div Ppoly Gpoly
    have hRdeg : Rpoly.natDegree < 4 := by
      by_cases hR0 : Rpoly = 0
      · simp [hR0]
      · have hlt := Polynomial.degree_modByMonic_lt Ppoly hGmonic
        rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hGmonic.ne_zero, hGdeg] at hlt
        exact_mod_cast hlt
    -- Show Rpoly = 0 by showing every coefficient of Rpoly vanishes on a nonempty open set in ℝ²
    have hRzero : Rpoly = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_zero]
      -- Open set U = {(y, z') | 0 < y < a, 0 < z' < b, a^2 - y^2 ≠ b^2 - z'^2}
      let U : Set (Fin 2 → ℝ) :=
        { w | 0 < w 0 ∧ w 0 < cfg.a ∧ 0 < w 1 ∧ w 1 < cfg.b ∧
          cfg.a ^ 2 - (w 0) ^ 2 ≠ cfg.b ^ 2 - (w 1) ^ 2 }
      have hUopen : IsOpen U := by
        have hc0 : Continuous (fun w : Fin 2 → ℝ => w 0) := continuous_apply 0
        have hc1 : Continuous (fun w : Fin 2 → ℝ => w 1) := continuous_apply 1
        refine (isOpen_lt continuous_const hc0).inter ((isOpen_lt hc0 continuous_const).inter
          ((isOpen_lt continuous_const hc1).inter ((isOpen_lt hc1 continuous_const).inter
            (isOpen_ne_fun (continuous_const.sub (hc0.pow 2)) (continuous_const.sub (hc1.pow 2))))))
      have hUne : U.Nonempty := by
        have ha := cfg.ha
        have hb := cfg.hb
        by_cases heq : cfg.a ^ 2 - (cfg.a / 2) ^ 2 = cfg.b ^ 2 - (cfg.b / 2) ^ 2
        · refine ⟨![cfg.a / 2, cfg.b / 4], ?_⟩
          simp only [U, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
          refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
          intro hbad
          have : (cfg.b / 2) ^ 2 = (cfg.b / 4) ^ 2 := by linarith
          nlinarith
        · refine ⟨![cfg.a / 2, cfg.b / 2], ?_⟩
          simp only [U, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by linarith, by linarith, by linarith, by linarith, heq⟩
      apply mvPoly_eq_zero_of_vanishes_on_open hUopen hUne
      intro w hw
      let q : Polynomial ℝ := Rpoly.map (MvPolynomial.eval w)
      have hqdeg : q.natDegree ≤ 3 := by
        calc q.natDegree ≤ Rpoly.natDegree := Polynomial.natDegree_map_le
          _ ≤ 3 := by omega
      -- Construct 4 distinct real roots of q: ±u ± v where u = √(a² - w₀²), v = √(b² - w₁²)
      set u : ℝ := Real.sqrt (cfg.a ^ 2 - (w 0) ^ 2)
      set v : ℝ := Real.sqrt (cfg.b ^ 2 - (w 1) ^ 2)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (by nlinarith [hw.1, hw.2.1])
      have hv_pos : 0 < v := Real.sqrt_pos.mpr (by nlinarith [hw.2.2.1, hw.2.2.2.1])
      have huv_ne : u ≠ v := by
        intro heq
        have hsq := congr_arg (fun t => t ^ 2) heq
        rw [Real.sq_sqrt (by nlinarith [hw.1, hw.2.1]),
          Real.sq_sqrt (by nlinarith [hw.2.2.1, hw.2.2.2.1])] at hsq
        exact hw.2.2.2.2 hsq
      have hroot_of_signs : ∀ (s1 s2 : ℝ), s1 ^ 2 = 1 → s2 ^ 2 = 1 →
          q.eval (s1 * u + s2 * v) = 0 := by
        intro s1 s2 hs1 hs2
        -- Find α, δ with a sin α = w 0, a cos α = s1 * u, b sin δ = w 1, b cos δ = s2 * v
        have hα_ex : ∃ α : ℝ, Real.cos α = s1 * u / cfg.a ∧ Real.sin α = w 0 / cfg.a := by
          have hnorm : (s1 * u / cfg.a) ^ 2 + (w 0 / cfg.a) ^ 2 = 1 := by
            have ha0 : cfg.a ≠ 0 := cfg.ha.ne'
            have hu2 : u ^ 2 = cfg.a ^ 2 - (w 0) ^ 2 := Real.sq_sqrt (by nlinarith [hw.1, hw.2.1])
            field_simp [ha0]
            nlinarith
          have hle1 : s1 * u / cfg.a ∈ Set.Icc (-1 : ℝ) 1 := by
            constructor <;> nlinarith [sq_nonneg (w 0 / cfg.a)]
          refine ⟨Real.arccos (s1 * u / cfg.a), Real.cos_arccos hle1.1 hle1.2, ?_⟩
          rw [Real.sin_arccos]
          have hpos : 0 ≤ w 0 / cfg.a := div_nonneg hw.1.le cfg.ha.le
          have heq : 1 - (s1 * u / cfg.a) ^ 2 = (w 0 / cfg.a) ^ 2 := by linarith
          rw [heq, Real.sqrt_sq hpos]
        have hδ_ex : ∃ δ : ℝ, Real.cos δ = s2 * v / cfg.b ∧ Real.sin δ = w 1 / cfg.b := by
          have hnorm : (s2 * v / cfg.b) ^ 2 + (w 1 / cfg.b) ^ 2 = 1 := by
            have hb0 : cfg.b ≠ 0 := cfg.hb.ne'
            have hv2 : v ^ 2 = cfg.b ^ 2 - (w 1) ^ 2 := Real.sq_sqrt (by nlinarith [hw.2.2.1, hw.2.2.2.1])
            field_simp [hb0]
            nlinarith
          have hle1 : s2 * v / cfg.b ∈ Set.Icc (-1 : ℝ) 1 := by
            constructor <;> nlinarith [sq_nonneg (w 1 / cfg.b)]
          refine ⟨Real.arccos (s2 * v / cfg.b), Real.cos_arccos hle1.1 hle1.2, ?_⟩
          rw [Real.sin_arccos]
          have hpos : 0 ≤ w 1 / cfg.b := div_nonneg hw.2.2.1.le cfg.hb.le
          have heq : 1 - (s2 * v / cfg.b) ^ 2 = (w 1 / cfg.b) ^ 2 := by linarith
          rw [heq, Real.sqrt_sq hpos]
        obtain ⟨α, hαc, hαs⟩ := hα_ex
        obtain ⟨δ, hδc, hδs⟩ := hδ_ex
        set t : ℝ := s1 * u + s2 * v
        have ht : cfg.a * Real.cos α + cfg.b * Real.cos δ = t := by
          rw [hαc, hδc, mul_div_cancel₀ _ cfg.ha.ne', mul_div_cancel₀ _ cfg.hb.ne']
        have hw0 : cfg.a * Real.sin α = w 0 := by
          rw [hαs]; have ha0 := cfg.ha.ne'; field_simp [ha0]
        have hw1 : cfg.b * Real.sin δ = w 1 := by
          rw [hδs]; have hb0 := cfg.hb.ne'; field_simp [hb0]
        let tw : Fin 3 → ℝ := Fin.cons (α := fun _ => ℝ) t w
        have hob : obliqueEquiv cfg tw = twoCycleVel cfg α δ := by
          change (tw 0) • cfg.e1 + (tw 1) • cfg.e2 + (tw 2) • cfg.e3 = twoCycleVel cfg α δ
          have htw0 : tw 0 = t := rfl
          have htw1 : tw 1 = w 0 := rfl
          have htw2 : tw 2 = w 1 := rfl
          rw [htw0, htw1, htw2, ← ht, ← hw0, ← hw1]
          unfold twoCycleVel
          simp only [smul_add, add_smul, mul_smul]
          abel
        have hPval : (Ppoly.map (MvPolynomial.eval w)).eval t = 0 := by
          have hev : (Ppoly.map (MvPolynomial.eval w)).eval t = MvPolynomial.eval tw Pstd := by
            simp [Ppoly, e, tw, MvPolynomial.eval_eq_eval_mv_eval']
          rw [hev, eval_obliquePolyEquiv_symm, hob]
          exact hP (twoCycleVel cfg α δ) ⟨(α, δ), rfl⟩
        have hGval : (Gpoly.map (MvPolynomial.eval w)).eval t = 0 := by
          have hev : (Gpoly.map (MvPolynomial.eval w)).eval t =
              MvPolynomial.eval tw (stdTwoCycleQuartic cfg.a cfg.b) := by
            simp [Gpoly, e, tw, MvPolynomial.eval_eq_eval_mv_eval']
          rw [hev]
          have := hvan_G (twoCycleVel cfg α δ) ⟨(α, δ), rfl⟩
          rw [← obliquePolyEquiv_stdTwoCycleQuartic, eval_obliquePolyEquiv, ← hob,
            (obliqueEquiv cfg).symm_apply_apply] at this
          exact this
        have hmap := congr_arg (fun f => (f.map (MvPolynomial.eval w)).eval t) hdiv_eq
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
          Polynomial.eval_mul, hGval, zero_mul, add_zero, hPval] at hmap
        exact hmap
      have hq0 : q = 0 := by
        by_contra hqne
        let roots4 : Finset ℝ := {u + v, u - v, -u + v, -u - v}
        have hcard : roots4.card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp; intro h; linarith
          · simp; refine ⟨by intro h; exact huv_ne (by linarith), by intro h; linarith⟩
          · simp; refine ⟨by intro h; linarith, by intro h; linarith, by intro h; linarith⟩
        have hsub : roots4 ⊆ q.roots.toFinset := by
          intro r hr
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hqne, Polynomial.IsRoot.def]
          simp only [roots4, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · simpa using hroot_of_signs 1 1 (by norm_num) (by norm_num)
          · have := hroot_of_signs 1 (-1) (by norm_num) (by norm_num)
            simpa [sub_eq_add_neg] using this
          · have := hroot_of_signs (-1) 1 (by norm_num) (by norm_num)
            simpa using this
          · have := hroot_of_signs (-1) (-1) (by norm_num) (by norm_num)
            simpa [sub_eq_add_neg] using this
        have hle1 : 4 ≤ q.roots.card := by
          calc 4 = roots4.card := hcard.symm
            _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ q.roots.card := Multiset.toFinset_card_le _
        have hle2 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
        omega
      have hck : q.coeff k = 0 := by rw [hq0, Polynomial.coeff_zero]
      simpa [q, Polynomial.coeff_map] using hck
    rw [show Ppoly %ₘ Gpoly = 0 from hRzero, zero_add] at hdiv_eq
    refine ⟨e.symm (Ppoly /ₘ Gpoly), ?_⟩
    apply e.injective
    simpa [Ppoly, Gpoly] using hdiv_eq.symm
  · rintro ⟨Q, rfl⟩ c hc
    rw [map_mul, hvan_G c hc, zero_mul]

/-- Part (3a) of Theorem 3: any finite union of two-cycle surfaces lies in a proper real
algebraic surface. -/
lemma thm3_part3_finite_union (m : ℕ) (cfgs : Fin m → TwoCycleConfig) :
    ∃ G : MvPolynomial (Fin 3) ℝ, G ≠ 0 ∧
      VanishesOnSet G (⋃ i : Fin m, Set.range fun p : ℝ × ℝ => twoCycleVel (cfgs i) p.1 p.2) := by
  refine ⟨∏ i : Fin m, twoCycleQuartic (cfgs i), ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact twoCycleQuartic_ne_zero (cfgs i)
  · intro c hc
    rw [Set.mem_iUnion] at hc
    obtain ⟨i, hi⟩ := hc
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact (twoCycleQuartic_ideal_gen (cfgs i) (twoCycleQuartic (cfgs i))).mpr dvd_rfl c hi

lemma Q3_totalDegree : Q3.totalDegree = 2 := by
  have hle : Q3.totalDegree ≤ 2 := isHomogeneous_Q3.totalDegree_le
  have hge : 2 ≤ Q3.totalDegree := by
    have hcoeff : Q3.coeff (Finsupp.single (0 : Fin 3) 2) = 1 := by
      have h1 : Finsupp.single (1 : Fin 3) 2 ≠ Finsupp.single (0 : Fin 3) 2 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp at this
      have h2 : Finsupp.single (2 : Fin 3) 2 ≠ Finsupp.single (0 : Fin 3) 2 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp at this
      simp [Q3, MvPolynomial.coeff_X_pow, h1, h2]
    have hmem : Finsupp.single (0 : Fin 3) 2 ∈ Q3.support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]; norm_num
    have hsup : (Finsupp.single (0 : Fin 3) 2).sum (fun _ e => e) ≤ Q3.totalDegree :=
      Finset.le_sup (f := fun s => s.sum fun _ e => e) hmem
    rw [Finsupp.sum_single_index (by rfl)] at hsup
    exact hsup
  omega

/-- Helper: homogeneous component of a homogeneous polynomial of degree `m` is itself (for `k = m`)
or `0` (for `k ≠ m`). -/
lemma homogeneousComponent_of_isHomogeneous {m k : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous m) :
    MvPolynomial.homogeneousComponent k P = if k = m then P else 0 := by
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hk : k = m
  · subst hk
    rw [ite_eq_left rfl]
    by_cases hdeg : s.degree = k
    · rw [ite_eq_left hdeg]
    · rw [ite_eq_right hdeg]
      by_contra hne
      have hw := hP (Ne.symm hne)
      apply hdeg
      rw [Finsupp.degree_apply]
      simpa [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using hw
  · rw [ite_eq_right hk, AddMonoidAlgebra.coeff_zero]
    by_cases hdeg : s.degree = k
    · rw [ite_eq_left hdeg]
      by_contra hne
      have hw := hP hne
      have hdegm : s.degree = m := by
        rw [Finsupp.degree_apply]
        simpa [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using hw
      exact hk (hdeg.symm.trans hdegm)
    · rw [ite_eq_right hdeg]; rfl

/-- Over a field (or domain), `totalDegree (A * B) = A.totalDegree + B.totalDegree` for `A, B ≠ 0`. -/
lemma totalDegree_mul_eq {A B : MvPolynomial (Fin 3) ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).totalDegree = A.totalDegree + B.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul A B)
  set dA := A.totalDegree
  set dB := B.totalDegree
  have hAtop : MvPolynomial.homogeneousComponent dA A ≠ 0 := by
    intro h0
    have hne : A.support.Nonempty := MvPolynomial.support_nonempty.mpr hA
    obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup A.support hne (fun s => s.sum fun _ e => e)
    have hc : (MvPolynomial.homogeneousComponent dA A).coeff s = A.coeff s := by
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left]
      exact hmax.symm
    rw [h0, AddMonoidAlgebra.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc.symm
  have hBtop : MvPolynomial.homogeneousComponent dB B ≠ 0 := by
    intro h0
    have hne : B.support.Nonempty := MvPolynomial.support_nonempty.mpr hB
    obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup B.support hne (fun s => s.sum fun _ e => e)
    have hc : (MvPolynomial.homogeneousComponent dB B).coeff s = B.coeff s := by
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left]
      exact hmax.symm
    rw [h0, AddMonoidAlgebra.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc.symm
  have hprod_ne : MvPolynomial.homogeneousComponent dA A * MvPolynomial.homogeneousComponent dB B ≠ 0 :=
    mul_ne_zero hAtop hBtop
  have hcomp_eq : MvPolynomial.homogeneousComponent (dA + dB) (A * B) =
      MvPolynomial.homogeneousComponent dA A * MvPolynomial.homogeneousComponent dB B := by
    have hsum : A * B = ∑ i ∈ Finset.range (dA + 1), ∑ j ∈ Finset.range (dB + 1),
        MvPolynomial.homogeneousComponent i A * MvPolynomial.homogeneousComponent j B := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent A, ← MvPolynomial.sum_homogeneousComponent B]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hsum, map_sum]
    simp_rw [map_sum]
    rw [Finset.sum_eq_single dA]
    · rw [Finset.sum_eq_single dB]
      · rw [homogeneousComponent_of_isHomogeneous
          ((MvPolynomial.homogeneousComponent_isHomogeneous dA A).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous dB B)), ite_eq_left rfl]
      · intro j hj hne
        have hlt : j < dB := by have := Finset.mem_range.mp hj; omega
        rw [homogeneousComponent_of_isHomogeneous
          ((MvPolynomial.homogeneousComponent_isHomogeneous dA A).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous j B)), ite_eq_right (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self dB)) h
    · intro i hi hne
      refine Finset.sum_eq_zero fun j hj => ?_
      have hi_lt : i < dA := by have := Finset.mem_range.mp hi; omega
      have hj_le : j ≤ dB := by have := Finset.mem_range.mp hj; omega
      rw [homogeneousComponent_of_isHomogeneous
        ((MvPolynomial.homogeneousComponent_isHomogeneous i A).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j B)), ite_eq_right (by omega)]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self dA)) h
  have hmem_ne : (MvPolynomial.homogeneousComponent (dA + dB) (A * B)).support.Nonempty := by
    rw [hcomp_eq]; exact MvPolynomial.support_nonempty.mpr hprod_ne
  obtain ⟨s, hs⟩ := hmem_ne
  have hsc : (MvPolynomial.homogeneousComponent (dA + dB) (A * B)).coeff s ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_homogeneousComponent] at hsc
  split_ifs at hsc with hdeg
  · have hmemAB : s ∈ (A * B).support := MvPolynomial.mem_support_iff.mpr hsc
    have hsup : s.degree ≤ (A * B).totalDegree :=
      Finset.le_sup (f := fun s => s.sum fun _ e => e) hmemAB
    exact hdeg.symm.trans_le hsup
  · exact absurd rfl hsc

/-- `Q3 = X₀² + X₁² + X₂²` is irreducible (and hence prime) in `MvPolynomial (Fin 3) ℝ`. -/
lemma prime_Q3 : Prime Q3 := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu
    have := Q3_totalDegree
    omega
  · intro A B hAB
    have hA0 : A ≠ 0 := fun h => Q3_ne_zero (by rw [hAB, h, zero_mul])
    have hB0 : B ≠ 0 := fun h => Q3_ne_zero (by rw [hAB, h, mul_zero])
    by_cases hAd : A.totalDegree = 0
    · left
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hAd
      have hc0 : A.coeff 0 ≠ 0 := fun h0 => hA0 (by rw [hc, h0, map_zero])
      rw [hc]
      exact (IsUnit.mk0 (A.coeff 0) hc0).map MvPolynomial.C
    · by_cases hBd : B.totalDegree = 0
      · right
        have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hBd
        have hc0 : B.coeff 0 ≠ 0 := fun h0 => hB0 (by rw [hc, h0, map_zero])
        rw [hc]
        exact (IsUnit.mk0 (B.coeff 0) hc0).map MvPolynomial.C
      · exfalso
        have hsum : A.totalDegree + B.totalDegree = 2 := by
          rw [← totalDegree_mul_eq hA0 hB0, ← hAB, Q3_totalDegree]
        have hA1 : A.totalDegree = 1 := by omega
        -- Write A explicitly as `c + a0 X0 + a1 X1 + a2 X2`
        set c := A.coeff 0
        set a0 := A.coeff (Finsupp.single (0 : Fin 3) 1)
        set a1 := A.coeff (Finsupp.single (1 : Fin 3) 1)
        set a2 := A.coeff (Finsupp.single (2 : Fin 3) 1)
        have hA_eq : ∀ w : Fin 3 → ℝ,
            MvPolynomial.eval w A = c + a0 * w 0 + a1 * w 1 + a2 * w 2 := by
          intro w
          let S1 : Finset (Fin 3 →₀ ℕ) :=
            {0, Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1}
          have hsub : A.support ⊆ S1 := by
            intro s hs
            have hle : ∑ i : Fin 3, s i ≤ 1 := by
              have h1 := Finset.le_sup (f := fun s => s.sum fun _ e => e) hs
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
              change ∑ i : Fin 3, s i ≤ A.totalDegree at h1
              omega
            rw [Fin.sum_univ_three] at hle
            simp only [S1, Finset.mem_insert, Finset.mem_singleton]
            by_cases h0 : s 0 = 1
            · right; left; ext i; fin_cases i <;> simp <;> omega
            · by_cases h1 : s 1 = 1
              · right; right; left; ext i; fin_cases i <;> simp <;> omega
              · by_cases h2 : s 2 = 1
                · right; right; right; ext i; fin_cases i <;> simp <;> omega
                · left; ext i; fin_cases i <;> simp <;> omega
          rw [MvPolynomial.eval_eq', Finset.sum_subset hsub (fun s _ hs => by
            simp [MvPolynomial.notMem_support_iff.mp hs])]
          have hne01 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := by
            intro h; have := Finsupp.ext_iff.mp h 0; simp at this
          have hne02 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := by
            intro h; have := Finsupp.ext_iff.mp h 1; simp at this
          have hne03 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
            intro h; have := Finsupp.ext_iff.mp h 2; simp at this
          have hne12 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 1 1 := by
            intro h; have := Finsupp.ext_iff.mp h 0; simp at this
          have hne13 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 2 1 := by
            intro h; have := Finsupp.ext_iff.mp h 0; simp at this
          have hne23 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 2 1 := by
            intro h; have := Finsupp.ext_iff.mp h 1; simp at this
          simp only [S1, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne01, hne02,
            hne03, hne12, hne13, hne23, or_self, not_false_eq_true, Finset.sum_singleton,
            Fin.prod_univ_three,
            Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
            Fin.reduceEq, one_ne_zero, pow_one, one_mul, c, a0, a1, a2]
          ring
        have hlin_ne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 := by
          by_contra hall
          push Not at hall
          have hAc : A = MvPolynomial.C c := by
            apply mvPoly_ext_eval; intro w; rw [hA_eq w]; simp [hall.1, hall.2.1, hall.2.2]
          rw [hAc, MvPolynomial.totalDegree_C] at hA1
          omega
        -- Find w ≠ 0 with eval w A = 0, contradicting eval w Q3 = w0^2 + w1^2 + w2^2 > 0
        have hroot : ∃ w : Fin 3 → ℝ, MvPolynomial.eval w A = 0 ∧ 0 < MvPolynomial.eval w Q3 := by
          by_cases hc0 : c = 0
          · by_cases ha0 : a0 = 0
            · refine ⟨![1, 0, 0], ?_, ?_⟩
              · rw [hA_eq]; simp [hc0, ha0]
              · simp [Q3]
            · refine ⟨![-a1, a0, 0], ?_, ?_⟩
              · rw [hA_eq]; simp [hc0]; ring
              · simp only [Q3, map_add, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val_two]
                nlinarith [sq_pos_of_ne_zero ha0, sq_nonneg a1]
          · set r : ℝ := a0 ^ 2 + a1 ^ 2 + a2 ^ 2
            have hr_pos : 0 < r := by
              rcases hlin_ne with h | h | h
              · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a1, sq_nonneg a2]
              · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a0, sq_nonneg a2]
              · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a0, sq_nonneg a1]
            refine ⟨![-c * a0 / r, -c * a1 / r, -c * a2 / r], ?_, ?_⟩
            · rw [hA_eq]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons]
              have hr0 : r ≠ 0 := hr_pos.ne'
              field_simp [hr0]
              dsimp only [r]; ring
            · simp only [Q3, map_add, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              have hr0 : r ≠ 0 := hr_pos.ne'
              have hcalc : (-c * a0 / r) ^ 2 + (-c * a1 / r) ^ 2 + (-c * a2 / r) ^ 2 = c ^ 2 / r := by
                have h1 : (-c * a0 / r) ^ 2 + (-c * a1 / r) ^ 2 + (-c * a2 / r) ^ 2 =
                    c ^ 2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) / r ^ 2 := by field_simp [hr0]
                rw [h1, show a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = r from rfl]
                field_simp [hr0]
              rw [hcalc]
              exact div_pos (sq_pos_of_ne_zero hc0) hr_pos
        obtain ⟨w, hwA, hwQ⟩ := hroot
        have heq := congr_arg (MvPolynomial.eval w) hAB
        rw [map_mul, hwA, zero_mul] at heq
        linarith

/-- Polynomial Kelvin transform of weight `d`: `kelvin3 d F (w) = Q(w)^d F(w / Q(w))`. -/
noncomputable def kelvin3 (d : ℕ) (F : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ s ∈ F.support, MvPolynomial.C (F.coeff s) * Q3 ^ (d - ∑ i : Fin 3, s i) *
    ∏ i : Fin 3, MvPolynomial.X i ^ (s i)

lemma eval_kelvin3 {d : ℕ} {F : MvPolynomial (Fin 3) ℝ} (hd : F.totalDegree ≤ d)
    (w : Fin 3 → ℝ) (hw : MvPolynomial.eval w Q3 ≠ 0) :
    MvPolynomial.eval w (kelvin3 d F) =
      (MvPolynomial.eval w Q3) ^ d * MvPolynomial.eval (fun i => w i / MvPolynomial.eval w Q3) F := by
  unfold kelvin3
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.eval_eq' (f := F), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsle : ∑ i : Fin 3, s i ≤ d := by
    have h1 := Finset.le_sup (f := fun s => s.sum fun _ e => e) hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    exact h1.trans hd
  set q := MvPolynomial.eval w Q3
  have h1 : MvPolynomial.eval w (MvPolynomial.C (F.coeff s) * Q3 ^ (d - ∑ i : Fin 3, s i) *
      ∏ i : Fin 3, MvPolynomial.X i ^ s i) =
      F.coeff s * q ^ (d - ∑ i : Fin 3, s i) * ∏ i : Fin 3, w i ^ s i := by
    simp [q]
  have h2 : (∏ i : Fin 3, (w i / q) ^ s i) = (∏ i : Fin 3, w i ^ s i) / q ^ (∑ i : Fin 3, s i) := by
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [h1, h2]
  have hpow : q ^ (d - ∑ i : Fin 3, s i) * q ^ (∑ i : Fin 3, s i) = q ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hsle]
  have hqpow : q ^ (∑ i : Fin 3, s i) ≠ 0 := pow_ne_zero _ hw
  field_simp [hqpow]
  calc F.coeff s * q ^ (d - ∑ i : Fin 3, s i) * (∏ i : Fin 3, w i ^ s i) * q ^ ∑ i : Fin 3, s i
      = F.coeff s * (∏ i : Fin 3, w i ^ s i) * (q ^ (d - ∑ i : Fin 3, s i) * q ^ ∑ i : Fin 3, s i) := by ring
    _ = F.coeff s * (∏ i : Fin 3, w i ^ s i) * q ^ d := by rw [hpow]
    _ = (F.coeff s * ∏ i : Fin 3, w i ^ s i) * q ^ d := by ring

lemma kelvin3_mul {d₁ d₂ : ℕ} {F₁ F₂ : MvPolynomial (Fin 3) ℝ}
    (h1 : F₁.totalDegree ≤ d₁) (h2 : F₂.totalDegree ≤ d₂) :
    kelvin3 (d₁ + d₂) (F₁ * F₂) = kelvin3 d₁ F₁ * kelvin3 d₂ F₂ := by
  have h12 : (F₁ * F₂).totalDegree ≤ d₁ + d₂ := (MvPolynomial.totalDegree_mul F₁ F₂).trans (add_le_add h1 h2)
  apply sub_eq_zero.mp
  apply mvPoly_eq_zero_of_vanishes_on_open
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_apply (0 : Fin 3)))
    ⟨![1, 0, 0], by simp⟩
  intro w hw
  have hQne : MvPolynomial.eval w Q3 ≠ 0 := by
    have hpos : 0 < MvPolynomial.eval w Q3 := by
      simp only [Q3, map_add, map_pow, MvPolynomial.eval_X]
      nlinarith [sq_pos_of_pos hw, sq_nonneg (w 1), sq_nonneg (w 2)]
    exact hpos.ne'
  simp only [map_sub, map_mul, eval_kelvin3 h12 w hQne, eval_kelvin3 h1 w hQne,
    eval_kelvin3 h2 w hQne, pow_add]
  ring

lemma kelvin3_shift_weight {d₁ d₂ : ℕ} {F : MvPolynomial (Fin 3) ℝ}
    (h1 : F.totalDegree ≤ d₁) (hle : d₁ ≤ d₂) :
    kelvin3 d₂ F = Q3 ^ (d₂ - d₁) * kelvin3 d₁ F := by
  apply sub_eq_zero.mp
  apply mvPoly_eq_zero_of_vanishes_on_open
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_apply (0 : Fin 3)))
    ⟨![1, 0, 0], by simp⟩
  intro w hw
  have hQne : MvPolynomial.eval w Q3 ≠ 0 := by
    have hpos : 0 < MvPolynomial.eval w Q3 := by
      simp only [Q3, map_add, map_pow, MvPolynomial.eval_X]
      nlinarith [sq_pos_of_pos hw, sq_nonneg (w 1), sq_nonneg (w 2)]
    exact hpos.ne'
  simp only [map_sub, map_mul, map_pow, eval_kelvin3 (h1.trans hle) w hQne, eval_kelvin3 h1 w hQne]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, sub_self]

/-- Key Kelvin-inversion coprimality & degree lower bound for `twoCycleQuartic`:
if `eval v₁ (twoCycleQuartic cfg) ≠ 0`, then `G_tilde := kelvin3 4 (reflectShift v₁ (twoCycleQuartic cfg))`
has `totalDegree = 8` and is not divisible by `Q3`. -/
lemma kelvin3_twoCycleQuartic_props (cfg : TwoCycleConfig) (v₁ : Vec3)
    (hv₁ : MvPolynomial.eval (fun i => v₁ i) (twoCycleQuartic cfg) ≠ 0) :
    let Gu := reflectShift v₁ (twoCycleQuartic cfg)
    let Gt := kelvin3 4 Gu
    Gu.totalDegree ≤ 4 ∧ Gt.totalDegree = 8 ∧ ¬ (Q3 ∣ Gt) := by
  dsimp only
  set Gu := reflectShift v₁ (twoCycleQuartic cfg)
  set Gt := kelvin3 4 Gu
  have hGu_deg : Gu.totalDegree ≤ 4 := by
    rw [← twoCycleQuartic_totalDegree cfg]
    refine totalDegree_aeval_le_of_deg_le_one _ (fun i => ?_) _
    rw [sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      (by rw [MvPolynomial.totalDegree_neg]; exact (MvPolynomial.totalDegree_X _).le))
  -- Step 1: Gt.totalDegree = 8
  have hGt_deg : Gt.totalDegree = 8 := by
    have hle : Gt.totalDegree ≤ 8 := by
      unfold Gt kelvin3
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro s hs
      have hsle : ∑ i : Fin 3, s i ≤ 4 := by
        have h1 := Finset.le_sup (f := fun s => s.sum fun _ e => e) hs
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
        exact h1.trans hGu_deg
      calc (MvPolynomial.C (Gu.coeff s) * Q3 ^ (4 - ∑ i : Fin 3, s i) *
              ∏ i : Fin 3, MvPolynomial.X i ^ s i).totalDegree
          ≤ (MvPolynomial.C (Gu.coeff s) * Q3 ^ (4 - ∑ i : Fin 3, s i)).totalDegree +
              (∏ i : Fin 3, MvPolynomial.X i ^ s i).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ ((MvPolynomial.C (Gu.coeff s)).totalDegree + (Q3 ^ (4 - ∑ i : Fin 3, s i)).totalDegree) +
              ∑ i : Fin 3, (MvPolynomial.X i ^ s i).totalDegree := by
            gcongr
            · exact MvPolynomial.totalDegree_mul _ _
            · exact MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ (0 + (4 - ∑ i : Fin 3, s i) * 2) + ∑ i : Fin 3, s i := by
            gcongr
            · simp
            · exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [Q3_totalDegree])
            · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
        _ = 8 - ∑ i : Fin 3, s i := by omega
        _ ≤ 8 := by omega
    have hge : 8 ≤ Gt.totalDegree := by
      -- Evaluate `Gt` along the line `(t, 0, 0)`: coefficient of `t^8` is `Gu.coeff 0 = eval v₁ G ≠ 0`!
      let q : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, 0, 0] Gt
      have hGu0 : Gu.coeff 0 = MvPolynomial.eval (fun i => v₁ i) (twoCycleQuartic cfg) := by
        rw [← MvPolynomial.constantCoeff_eq, constantCoeff_reflectShift]
      have hq8 : q.coeff 8 = Gu.coeff 0 := by
        dsimp only [q, Gt, kelvin3]
        rw [map_sum, Polynomial.finsetSum_coeff]
        have hterm : ∀ s ∈ Gu.support,
            ((MvPolynomial.aeval ![Polynomial.X, 0, 0])
              (MvPolynomial.C (Gu.coeff s) * Q3 ^ (4 - ∑ i : Fin 3, s i) *
                ∏ i : Fin 3, MvPolynomial.X i ^ s i)).coeff 8 =
            if s = 0 then Gu.coeff 0 else 0 := by
          intro s hs
          have hQline : MvPolynomial.aeval ![Polynomial.X, 0, 0] Q3 = (Polynomial.X : Polynomial ℝ) ^ 2 := by
            simp [Q3]
          simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            Polynomial.algebraMap_eq, hQline, Fin.prod_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two]
          by_cases h1 : s 1 = 0
          · by_cases h2 : s 2 = 0
            · simp only [h1, h2, pow_zero, mul_one, ← pow_mul]
              have hsle : ∑ i : Fin 3, s i ≤ 4 := by
                have := Finset.le_sup (f := fun s => s.sum fun _ e => e) hs
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
                exact this.trans hGu_deg
              have hsum_s : ∑ i : Fin 3, s i = s 0 := by simp [Fin.sum_univ_three, h1, h2]
              by_cases h0 : s 0 = 0
              · have hs0 : s = 0 := by ext i; fin_cases i <;> simp [h0, h1, h2]
                subst hs0; simp
              · have hs0 : s ≠ 0 := fun h => h0 (by simp [h])
                have hne8 : 2 * (4 - ∑ i : Fin 3, s i) + s 0 ≠ 8 := by omega
                rw [ite_eq_right hs0, mul_assoc, ← pow_add, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hne8), mul_zero]
            · have hs0 : s ≠ 0 := fun h => h2 (by simp [h])
              simp [zero_pow h2, hs0]
          · have hs0 : s ≠ 0 := fun h => h1 (by simp [h])
            simp [zero_pow h1, hs0]
        rw [Finset.sum_congr rfl hterm]
        by_cases h0mem : (0 : Fin 3 →₀ ℕ) ∈ Gu.support
        · rw [Finset.sum_ite_eq', ite_eq_left h0mem]
        · rw [Finset.sum_ite_eq', ite_eq_right h0mem, MvPolynomial.notMem_support_iff.mp h0mem]
      -- If `Gt.totalDegree < 8`, then `q.natDegree < 8`, contradicting `q.coeff 8 ≠ 0`!
      by_contra hlt
      push Not at hlt
      have hq_deg : q.natDegree ≤ Gt.totalDegree := by
        dsimp only [q]
        conv_lhs => rw [MvPolynomial.as_sum Gt, map_sum]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun s hs => ?_⟩
        dsimp only [Function.comp_apply]
        rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        by_cases h1 : s 1 = 0
        · by_cases h2 : s 2 = 0
          · simp only [h1, h2, pow_zero, mul_one]
            calc (Polynomial.C (Gt.coeff s) * Polynomial.X ^ s 0).natDegree
                ≤ (Polynomial.C (Gt.coeff s)).natDegree + (Polynomial.X ^ s 0).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = s 0 := by simp
              _ ≤ ∑ i : Fin 3, s i :=
                  Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
              _ ≤ Gt.totalDegree := by
                  have := Finset.le_sup (f := fun s => s.sum fun _ e => e) hs
                  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          · simp [zero_pow h2]
        · simp [zero_pow h1]
      have hq8_zero : q.coeff 8 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hq8, hGu0] at hq8_zero
      exact hv₁ hq8_zero
    omega
  -- Step 2: `¬ (Q3 ∣ Gt)` via top homogeneous quartic part in oblique coordinates!
  have hndvd : ¬ (Q3 ∣ Gt) := by
    intro hdvd
    -- Every term in `Gt` with `∑ s i < 4` is divisible by `Q3`, so `Q3 ∣ homogeneousComponent 4 Gu`!
    have hGt_mod : Q3 ∣ MvPolynomial.homogeneousComponent 4 Gu := by
      have hdiff : Gt - MvPolynomial.homogeneousComponent 4 Gu =
          Q3 * ∑ s ∈ Gu.support.filter (fun s => ∑ i : Fin 3, s i < 4),
            MvPolynomial.C (Gu.coeff s) * Q3 ^ (4 - ∑ i : Fin 3, s i - 1) *
              ∏ i : Fin 3, MvPolynomial.X i ^ s i := by
        unfold Gt kelvin3
        have hcomp : MvPolynomial.homogeneousComponent 4 Gu =
            ∑ s ∈ Gu.support.filter (fun s => ∑ i : Fin 3, s i = 4),
              MvPolynomial.C (Gu.coeff s) * ∏ i : Fin 3, MvPolynomial.X i ^ s i := by
          ext s
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
          have hterm : ∀ t ∈ Gu.support.filter (fun t => ∑ i : Fin 3, t i = 4),
              (MvPolynomial.C (Gu.coeff t) * ∏ i : Fin 3, MvPolynomial.X i ^ t i).coeff s =
              if t = s then Gu.coeff t else 0 := by
            intro t _
            have hmon : MvPolynomial.C (Gu.coeff t) * ∏ i : Fin 3, MvPolynomial.X i ^ t i =
                MvPolynomial.monomial t (Gu.coeff t) := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp)]
            rw [hmon, MvPolynomial.coeff_monomial]
          rw [Finset.sum_congr rfl hterm]
          by_cases hdeg : s.degree = 4
          · rw [ite_eq_left hdeg]
            have hsum4 : ∑ i : Fin 3, s i = 4 := by
              rw [← Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)]
              simpa [Finsupp.degree_apply, Finsupp.sum] using hdeg
            by_cases hmem : s ∈ Gu.support
            · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_filter.mpr ⟨hmem, hsum4⟩)]
            · rw [Finset.sum_ite_eq', ite_eq_right (by simp [hmem]),
                MvPolynomial.notMem_support_iff.mp hmem]
          · rw [ite_eq_right hdeg]
            have hne4 : ∑ i : Fin 3, s i ≠ 4 := by
              intro h; apply hdeg
              rw [Finsupp.degree_apply]
              simpa [Finsupp.sum, ← Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)] using h
            rw [Finset.sum_ite_eq', ite_eq_right (by simp [hne4])]
        rw [hcomp, ← Finset.sum_filter_add_sum_filter_not Gu.support (fun s => ∑ i : Fin 3, s i = 4)]
        have heq4 : ∑ s ∈ Gu.support.filter (fun s => ∑ i : Fin 3, s i = 4),
            MvPolynomial.C (Gu.coeff s) * Q3 ^ (4 - ∑ i : Fin 3, s i) *
              ∏ i : Fin 3, MvPolynomial.X i ^ s i =
            ∑ s ∈ Gu.support.filter (fun s => ∑ i : Fin 3, s i = 4),
              MvPolynomial.C (Gu.coeff s) * ∏ i : Fin 3, MvPolynomial.X i ^ s i := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [(Finset.mem_filter.mp hs).2]; simp
        rw [heq4, add_sub_cancel_left]
        have hfilt : Gu.support.filter (fun s => ¬∑ i : Fin 3, s i = 4) =
            Gu.support.filter (fun s => ∑ i : Fin 3, s i < 4) := by
          ext s
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hs, hne⟩
            have hle : ∑ i : Fin 3, s i ≤ 4 := by
              have := Finset.le_sup (f := fun s => s.sum fun _ e => e) hs
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
              exact this.trans hGu_deg
            exact ⟨hs, by omega⟩
          · rintro ⟨hs, hlt⟩; exact ⟨hs, by omega⟩
        rw [hfilt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hlt := (Finset.mem_filter.mp hs).2
        have hpow : Q3 ^ (4 - ∑ i : Fin 3, s i) = Q3 * Q3 ^ (4 - ∑ i : Fin 3, s i - 1) := by
          conv_lhs => rw [show 4 - ∑ i : Fin 3, s i = (4 - ∑ i : Fin 3, s i - 1) + 1 by omega]
          rw [pow_succ']
        rw [hpow]; ring
      have hQdiff : Q3 ∣ Gt - MvPolynomial.homogeneousComponent 4 Gu := ⟨_, hdiff⟩
      have hsub := dvd_sub hdvd hQdiff
      simpa using hsub
    -- Compute `homogeneousComponent 4 Gu` explicitly in oblique coordinates!
    -- Under `(obliquePolyEquiv cfg).symm`:
    --   `Q3 ↦ Q_obl := X0^2 + X1^2 + X2^2 + 2d X1 X2`
    --   `homogeneousComponent 4 Gu ↦ G4 := (X0^2 + X1^2 + X2^2)^2 - 4 X1^2 X2^2`
    let Qobl : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 +
        MvPolynomial.C (2 * cfg.d) * MvPolynomial.X 1 * MvPolynomial.X 2
    have hQobl_eq : (obliquePolyEquiv cfg).symm Q3 = Qobl := by
      apply mvPoly_ext_eval
      intro p
      rw [eval_obliquePolyEquiv_symm, eval_Q3]
      change ‖p 0 • cfg.e1 + p 1 • cfg.e2 + p 2 • cfg.e3‖ ^ 2 = _
      have he1 : inner ℝ cfg.e1 cfg.e1 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he1]; norm_num
      have he2 : inner ℝ cfg.e2 cfg.e2 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he2]; norm_num
      have he3 : inner ℝ cfg.e3 cfg.e3 = 1 := by rw [real_inner_self_eq_norm_sq, cfg.he3]; norm_num
      have h21 : inner ℝ cfg.e2 cfg.e1 = 0 := by rw [real_inner_comm]; exact cfg.h12
      have h31 : inner ℝ cfg.e3 cfg.e1 = 0 := by rw [real_inner_comm]; exact cfg.h13
      have h32 : inner ℝ cfg.e3 cfg.e2 = cfg.d := by rw [real_inner_comm]; rfl
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        he1, he2, he3, cfg.h12, cfg.h13, h21, h31, h32, show inner ℝ cfg.e2 cfg.e3 = cfg.d from rfl,
        Qobl, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
      ring
    -- Show `homogeneousComponent 4 Gu = obliquePolyEquiv cfg ((X0^2 + X1^2 + X2^2)^2 - 4 X1^2 X2^2)`
    let G4std : MvPolynomial (Fin 3) ℝ :=
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) ^ 2 -
        MvPolynomial.C 4 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2
    have hG4_eq : MvPolynomial.homogeneousComponent 4 Gu = obliquePolyEquiv cfg G4std := by
      -- Compare homogeneous degree-4 parts by scaling `w ↦ t • w` and taking the coefficient of `t^4`!
      have hscale : ∀ (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ 4 →
          ∀ (w : Fin 3 → ℝ),
            (MvPolynomial.aeval (fun i => Polynomial.C (w i) * Polynomial.X) P).coeff 4 =
              MvPolynomial.eval w (MvPolynomial.homogeneousComponent 4 P) := by
        intro P _ w
        rw [MvPolynomial.as_sum P, map_sum, map_sum, Polynomial.finsetSum_coeff, map_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => by simp)]
        simp_rw [mul_pow, ← map_pow]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod,
          ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hhom_mon : MvPolynomial.homogeneousComponent 4 (MvPolynomial.monomial s (P.coeff s)) =
            if ∑ i : Fin 3, s i = 4 then MvPolynomial.monomial s (P.coeff s) else 0 := by
          ext t
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
          by_cases hst : s = t
          · subst hst
            have hdeg_eq : s.degree = ∑ i : Fin 3, s i := by
              rw [Finsupp.degree_apply, ← Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)]
              rfl
            by_cases h4 : ∑ i : Fin 3, s i = 4
            · rw [ite_eq_left h4, ite_eq_left (hdeg_eq.trans h4), MvPolynomial.coeff_monomial, ite_eq_left rfl]
            · rw [ite_eq_right h4, ite_eq_right (by omega), AddMonoidAlgebra.coeff_zero]; rfl
          · rw [ite_eq_right hst]
            by_cases h4 : ∑ i : Fin 3, s i = 4
            · rw [ite_eq_left h4, MvPolynomial.coeff_monomial, ite_eq_right hst]
              split_ifs <;> rfl
            · rw [ite_eq_right h4, AddMonoidAlgebra.coeff_zero]
              split_ifs <;> rfl
        rw [hhom_mon]
        by_cases h4 : ∑ i : Fin 3, s i = 4
        · rw [ite_eq_left h4.symm, ite_eq_left h4, MvPolynomial.eval_monomial,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          ring
        · rw [ite_eq_right (Ne.symm h4), ite_eq_right h4, map_zero, mul_zero]
      have hG4_hom : (obliquePolyEquiv cfg G4std).IsHomogeneous 4 := by
        have hlin : ∀ k : Fin 3, (obliqueCoordPoly cfg k).IsHomogeneous 1 := by
          intro k
          unfold obliqueCoordPoly
          exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
            simpa using (MvPolynomial.isHomogeneous_C (Fin 3) _).mul (MvPolynomial.isHomogeneous_X ℝ i)
        have hX : ∀ k : Fin 3, obliquePolyEquiv cfg (MvPolynomial.X k) = obliqueCoordPoly cfg k :=
          fun k => by simp [obliquePolyEquiv]
        have hC4 : obliquePolyEquiv cfg (MvPolynomial.C (4 : ℝ)) = MvPolynomial.C (4 : ℝ) := by
          simp [obliquePolyEquiv]
        simp only [G4std, map_sub, map_add, map_mul, map_pow, hX, hC4]
        have hsq : ∀ k : Fin 3, (obliqueCoordPoly cfg k ^ 2).IsHomogeneous 2 := fun k => by
          simpa using (hlin k).pow 2
        refine (((hsq 0).add (hsq 1) |>.add (hsq 2)).pow 2).sub ?_
        have := ((MvPolynomial.isHomogeneous_C (Fin 3) (4 : ℝ)).mul (hsq 1)).mul (hsq 2)
        simpa using this
      apply mvPoly_ext_eval
      intro w
      have hself : MvPolynomial.homogeneousComponent 4 (obliquePolyEquiv cfg G4std) =
          obliquePolyEquiv cfg G4std := by
        rw [homogeneousComponent_of_isHomogeneous hG4_hom, ite_eq_left rfl]
      rw [← hscale Gu hGu_deg w, ← hself,
        ← hscale (obliquePolyEquiv cfg G4std) hG4_hom.totalDegree_le w]
      -- Now compare the `t^4` coefficient of `Gu(t w) = G(v₁ - t w)` and `(obliquePolyEquiv cfg G4std)(t w)`!
      let q1 : Polynomial ℝ := MvPolynomial.aeval (fun i => Polynomial.C (w i) * Polynomial.X) Gu
      let q2 : Polynomial ℝ := MvPolynomial.aeval (fun i => Polynomial.C (w i) * Polynomial.X) (obliquePolyEquiv cfg G4std)
      change q1.coeff 4 = q2.coeff 4
      -- Set p_v = (obliqueEquiv cfg).symm v₁ and p_w = (obliqueEquiv cfg).symm (WithLp.toLp 2 w)
      set pv := (obliqueEquiv cfg).symm v₁
      set pw := (obliqueEquiv cfg).symm (WithLp.toLp 2 w)
      have heval_scale : ∀ (P : MvPolynomial (Fin 3) ℝ) (t : ℝ),
          (MvPolynomial.aeval (fun i => Polynomial.C (w i) * Polynomial.X) P).eval t =
            MvPolynomial.eval (fun i => t * w i) P := by
        intro P t
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
        | mul_X p i ih =>
          rw [map_mul, Polynomial.eval_mul, map_mul, ih]
          simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          ring
      have hq1_eval : ∀ t : ℝ, q1.eval t = MvPolynomial.eval (fun i => pv i - t * pw i) (stdTwoCycleQuartic cfg.a cfg.b) := by
        intro t
        rw [show q1.eval t = MvPolynomial.eval (fun i => t * w i) Gu from heval_scale Gu t,
          show Gu = reflectShift v₁ (twoCycleQuartic cfg) from rfl]
        have hvec : (fun i : Fin 3 => t * w i) = fun i => (t • WithLp.toLp 2 w) i := rfl
        rw [hvec, eval_reflectShift, ← obliquePolyEquiv_stdTwoCycleQuartic, eval_obliquePolyEquiv]
        have harg : (obliqueEquiv cfg).symm (v₁ - t • WithLp.toLp 2 w) = fun i => pv i - t * pw i := by
          ext i
          simp only [pv, pw, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [harg]
      have hq2_eval : ∀ t : ℝ, q2.eval t = t ^ 4 * MvPolynomial.eval pw G4std := by
        intro t
        rw [show q2.eval t = MvPolynomial.eval (fun i => t * w i) (obliquePolyEquiv cfg G4std) from
            heval_scale (obliquePolyEquiv cfg G4std) t,
          show (fun i : Fin 3 => t * w i) = fun i => (t • WithLp.toLp 2 w) i from rfl,
          eval_obliquePolyEquiv]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, G4std, map_sub, map_add, map_mul,
          map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, pw]
        ring
      -- Build the explicit polynomial `(pv - X pw)` plugged into `stdTwoCycleQuartic` and show `(q1 - q2).natDegree < 4`!
      have hdiff_deg : (q1 - q2).coeff 4 = 0 := by
        -- Explicitly compute `q1 - q2` by evaluation on ℝ!
        let r_poly : Polynomial ℝ :=
          ((Polynomial.C (pv 0) - Polynomial.C (pw 0) * Polynomial.X) ^ 2 -
            Polynomial.C (cfg.a ^ 2) - Polynomial.C (cfg.b ^ 2) +
            (Polynomial.C (pv 1) - Polynomial.C (pw 1) * Polynomial.X) ^ 2 +
            (Polynomial.C (pv 2) - Polynomial.C (pw 2) * Polynomial.X) ^ 2) ^ 2 -
          Polynomial.C 4 *
            (Polynomial.C (cfg.a ^ 2) - (Polynomial.C (pv 1) - Polynomial.C (pw 1) * Polynomial.X) ^ 2) *
            (Polynomial.C (cfg.b ^ 2) - (Polynomial.C (pv 2) - Polynomial.C (pw 2) * Polynomial.X) ^ 2) -
          Polynomial.C (MvPolynomial.eval pw G4std) * Polynomial.X ^ 4
        have hr_eq : q1 - q2 = r_poly := by
          apply sub_eq_zero.mp
          apply poly_eq_zero_of_vanishes_on_Ioo (a := 0) (b := 1) zero_lt_one
          intro t _
          simp only [Polynomial.eval_sub, hq1_eval t, hq2_eval t, r_poly, stdTwoCycleQuartic,
            G4std, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
            Polynomial.eval_X]
          ring
        rw [hr_eq]
        -- Expand `r_poly` and notice the `X^4` term cancels identically!
        set A0 : ℝ := pv 0 ^ 2 + pv 1 ^ 2 + pv 2 ^ 2 - cfg.a ^ 2 - cfg.b ^ 2
        set A1 : ℝ := -2 * (pv 0 * pw 0 + pv 1 * pw 1 + pv 2 * pw 2)
        set A2 : ℝ := pw 0 ^ 2 + pw 1 ^ 2 + pw 2 ^ 2
        set B0 : ℝ := cfg.a ^ 2 - pv 1 ^ 2
        set B1 : ℝ := 2 * pv 1 * pw 1
        set B2 : ℝ := -(pw 1 ^ 2)
        set C0 : ℝ := cfg.b ^ 2 - pv 2 ^ 2
        set C1 : ℝ := 2 * pv 2 * pw 2
        set C2 : ℝ := -(pw 2 ^ 2)
        have hr_exp : r_poly =
            Polynomial.C (2 * A2 * A1 - 4 * (B2 * C1 + B1 * C2)) * Polynomial.X ^ 3 +
            Polynomial.C (2 * A2 * A0 + A1 ^ 2 - 4 * (B2 * C0 + B1 * C1 + B0 * C2)) * Polynomial.X ^ 2 +
            Polynomial.C (2 * A1 * A0 - 4 * (B1 * C0 + B0 * C1)) * Polynomial.X +
            Polynomial.C (A0 ^ 2 - 4 * B0 * C0) := by
          apply sub_eq_zero.mp
          apply poly_eq_zero_of_vanishes_on_Ioo (a := 0) (b := 1) zero_lt_one
          intro t _
          simp only [r_poly, G4std, A0, A1, A2, B0, B1, B2, C0, C1, C2,
            Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, map_sub, map_add, map_mul, map_pow,
            MvPolynomial.eval_X, MvPolynomial.eval_C]
          ring
        rw [hr_exp]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      exact sub_eq_zero.mp (by simpa [Polynomial.coeff_sub] using hdiff_deg)
    -- Now apply `(obliquePolyEquiv cfg).symm` to `Q3 ∣ homogeneousComponent 4 Gu`!
    rw [hG4_eq] at hGt_mod
    have hdiv_obl : Qobl ∣ G4std := by
      rw [← hQobl_eq]
      obtain ⟨R, hR⟩ := hGt_mod
      refine ⟨(obliquePolyEquiv cfg).symm R, ?_⟩
      have := congr_arg (obliquePolyEquiv cfg).symm hR
      simpa using this
    -- Algebraically: `G4std = Qobl * (Qobl - 4d X1 X2) + 4(d^2 - 1) X1^2 X2^2`!
    have halg : G4std = Qobl * (Qobl - MvPolynomial.C (4 * cfg.d) * MvPolynomial.X 1 * MvPolynomial.X 2) +
        MvPolynomial.C (4 * (cfg.d ^ 2 - 1)) * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 := by
      apply mvPoly_ext_eval
      intro p
      simp only [G4std, Qobl, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C]
      ring
    have hdiv_rem : Qobl ∣ MvPolynomial.C (4 * (cfg.d ^ 2 - 1)) * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 := by
      rw [halg] at hdiv_obl
      exact (dvd_add_right ⟨_, rfl⟩).mp hdiv_obl
    have hc_ne : 4 * (cfg.d ^ 2 - 1) ≠ 0 := by
      have hd := abs_lt.mp cfg.hd
      dsimp only [TwoCycleConfig.d]; nlinarith
    have hdiv_mon : Qobl ∣ MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 := by
      obtain ⟨R, hR⟩ := hdiv_rem
      refine ⟨MvPolynomial.C (4 * (cfg.d ^ 2 - 1))⁻¹ * R, ?_⟩
      have h1 : MvPolynomial.C (4 * (cfg.d ^ 2 - 1))⁻¹ *
          (MvPolynomial.C (4 * (cfg.d ^ 2 - 1)) * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2) =
          MvPolynomial.C (4 * (cfg.d ^ 2 - 1))⁻¹ * (Qobl * R) := congr_arg _ hR
      rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at h1
      rw [h1]; ring
    have hQobl_prime : Prime Qobl := by
      rw [← hQobl_eq]
      exact (MulEquiv.prime_iff (obliquePolyEquiv cfg).symm.toMulEquiv).mpr prime_Q3
    have hQobl_deg : Qobl.totalDegree = 2 := by
      rw [← hQobl_eq]
      have := totalDegree_obliquePolyEquiv cfg ((obliquePolyEquiv cfg).symm Q3)
      simp only [AlgEquiv.apply_symm_apply, Q3_totalDegree] at this
      exact this.symm
    have hdiv_lin : Qobl ∣ MvPolynomial.X (1 : Fin 3) ∨ Qobl ∣ MvPolynomial.X (2 : Fin 3) := by
      rcases hQobl_prime.dvd_or_dvd hdiv_mon with h1 | h2
      · exact Or.inl (hQobl_prime.dvd_of_dvd_pow h1)
      · exact Or.inr (hQobl_prime.dvd_of_dvd_pow h2)
    rcases hdiv_lin with ⟨R, hR⟩ | ⟨R, hR⟩
    · have hXne : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) ≠ 0 := MvPolynomial.X_ne_zero _
      have hQne : Qobl ≠ 0 := hQobl_prime.ne_zero
      have hRne : R ≠ 0 := fun h0 => hXne (by rw [hR, h0, mul_zero])
      have hdeg := totalDegree_mul_eq hQne hRne
      rw [← hR, MvPolynomial.totalDegree_X, hQobl_deg] at hdeg
      omega
    · have hXne : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ≠ 0 := MvPolynomial.X_ne_zero _
      have hQne : Qobl ≠ 0 := hQobl_prime.ne_zero
      have hRne : R ≠ 0 := fun h0 => hXne (by rw [hR, h0, mul_zero])
      have hdeg := totalDegree_mul_eq hQne hRne
      rw [← hR, MvPolynomial.totalDegree_X, hQobl_deg] at hdeg
      omega
  exact ⟨hGu_deg, hGt_deg, hndvd⟩

/-- Prime cancellation: if `Prime q`, `¬ (q ∣ a)`, and `a ∣ q^s * b`, then `a ∣ b`. -/
lemma dvd_of_dvd_prime_pow_mul {q a b : MvPolynomial (Fin 3) ℝ}
    (hq : Prime q) (hndvd : ¬ (q ∣ a)) :
    ∀ s : ℕ, a ∣ q ^ s * b → a ∣ b
  | 0, h => by simpa using h
  | s + 1, h => by
    obtain ⟨r, hr⟩ := h
    have hq_dvd_ar : q ∣ a * r := ⟨q ^ s * b, by rw [← hr, pow_succ', mul_assoc]⟩
    have hq_dvd_r : q ∣ r := (hq.dvd_or_dvd hq_dvd_ar).resolve_left hndvd
    obtain ⟨r', rfl⟩ := hq_dvd_r
    have hcancel : q ^ s * b = a * r' := by
      apply mul_left_cancel₀ hq.ne_zero
      calc q * (q ^ s * b) = q ^ (s + 1) * b := by rw [pow_succ', mul_assoc]
        _ = a * (q * r') := hr
        _ = q * (a * r') := by ring
    exact dvd_of_dvd_prime_pow_mul hq hndvd s ⟨r', hcancel⟩

/-! ## 5. Smooth Partial Derivatives on `ℝ⁴`, Chain Rule, Formal Adjoint IBP, and Part (2) -/

/-- The coordinate line `t ↦ Function.update x i t` has derivative `Pi.single i 1` everywhere. -/
lemma hasDerivAt_update (x : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j = i
  · subst hj
    have hfun : (fun s : ℝ => Function.update x j s j) = id :=
      funext fun s => Function.update_self j s x
    rw [hfun, Pi.single_eq_same]
    exact hasDerivAt_id t
  · have hfun : (fun s : ℝ => Function.update x i s j) = fun _ => x j :=
      funext fun s => Function.update_of_ne hj s x
    rw [hfun, Pi.single_eq_of_ne hj]
    exact hasDerivAt_const t (x j)

lemma contDiff_update (x : Fin 4 → ℝ) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Function.update x i s) := by
  rw [contDiff_pi]
  intro j
  by_cases hj : j = i
  · subst hj
    have hfun : (fun s : ℝ => Function.update x j s j) = id :=
      funext fun s => Function.update_self j s x
    rw [hfun]
    exact contDiff_id
  · have hfun : (fun s : ℝ => Function.update x i s j) = fun _ => x j :=
      funext fun s => Function.update_of_ne hj s x
    rw [hfun]
    exact contDiff_const

lemma contDiff_coord (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 4 → ℝ => y i) :=
  contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i

lemma contDiff_mvPoly_eval (p : MvPolynomial (Fin 4) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 4 → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq =>
    have h : (fun x : Fin 4 → ℝ => MvPolynomial.eval x (p + q)) =
        fun x => MvPolynomial.eval x p + MvPolynomial.eval x q := funext fun x => map_add _ _ _
    rw [h]; exact hp.add hq
  | mul_X p i ih =>
    have h : (fun x : Fin 4 → ℝ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x p * x i := funext fun x => by simp
    rw [h]; exact ih.mul (contDiff_coord i)

lemma contDiff_iteratedDeriv_top {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m g) := by
  induction m with
  | zero => simpa using hg
  | succ m ih =>
    have heq : iteratedDeriv (m + 1) g = fun t => fderiv ℝ (iteratedDeriv m g) t 1 := by
      funext t
      rw [iteratedDeriv_succ]
      exact (ih.differentiable (by decide) t).hasFDerivAt.hasDerivAt.deriv
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff).comp
      (ih.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

lemma coordIterDeriv_zero (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) :
    coordIterDeriv i 0 f = f := by
  funext x; simp [coordIterDeriv]

lemma coordIterDeriv_one_eq_fderiv {i : Fin 4} {f : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Fin 4 → ℝ) :
    coordIterDeriv i 1 f x = fderiv ℝ f x (Pi.single i (1 : ℝ)) := by
  unfold coordIterDeriv
  rw [iteratedDeriv_one]
  have h1 : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact (hf.differentiable (by decide) x).hasFDerivAt
  exact (h1.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv

lemma coordIterDeriv_succ (i : Fin 4) (n : ℕ) (f : (Fin 4 → ℝ) → ℝ) :
    coordIterDeriv i (n + 1) f = coordIterDeriv i 1 (coordIterDeriv i n f) := by
  funext x
  unfold coordIterDeriv
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  congr 1
  funext s
  have hupd : ∀ t : ℝ, Function.update (Function.update x i s) i t = Function.update x i t := by
    intro t; simp
  simp only [hupd, Function.update_self]

lemma contDiff_coordIterDeriv {i : Fin 4} {n : ℕ} {f : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (coordIterDeriv i n f) := by
  induction n with
  | zero => simpa [coordIterDeriv_zero] using hf
  | succ n ih =>
    rw [coordIterDeriv_succ]
    have heq : coordIterDeriv i 1 (coordIterDeriv i n f) =
        fun x => fderiv ℝ (coordIterDeriv i n f) x (Pi.single i (1 : ℝ)) :=
      funext (coordIterDeriv_one_eq_fderiv ih)
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff).comp
      (ih.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

lemma contDiff_partialDeriv {α : Fin 4 → ℕ} {f : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv α f) :=
  contDiff_coordIterDeriv (contDiff_coordIterDeriv
    (contDiff_coordIterDeriv (contDiff_coordIterDeriv hf)))

lemma coordIterDeriv_one_add {i : Fin 4} {f g : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : Fin 4 → ℝ) :
    coordIterDeriv i 1 (fun y => f y + g y) x = coordIterDeriv i 1 f x + coordIterDeriv i 1 g x := by
  rw [coordIterDeriv_one_eq_fderiv (hf.add hg), coordIterDeriv_one_eq_fderiv hf,
    coordIterDeriv_one_eq_fderiv hg]
  have h1 : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    fderiv_fun_add (hf.differentiable (by decide) x) (hg.differentiable (by decide) x)
  rw [h1]; rfl

lemma coordIterDeriv_one_const_mul {i : Fin 4} {c : ℝ} {f : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Fin 4 → ℝ) :
    coordIterDeriv i 1 (fun y => c * f y) x = c * coordIterDeriv i 1 f x := by
  rw [coordIterDeriv_one_eq_fderiv (contDiff_const.mul hf), coordIterDeriv_one_eq_fderiv hf]
  have h1 : fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x :=
    fderiv_const_mul (hf.differentiable (by decide) x) c
  rw [h1]; rfl

lemma coordIterDeriv_one_mul {i : Fin 4} {f g : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : Fin 4 → ℝ) :
    coordIterDeriv i 1 (fun y => f y * g y) x =
      coordIterDeriv i 1 f x * g x + f x * coordIterDeriv i 1 g x := by
  unfold coordIterDeriv
  rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_one]
  have hf1 : DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i) :=
    ((hf.comp (contDiff_update x i)).differentiable (by decide) (x i))
  have hg1 : DifferentiableAt ℝ (fun t => g (Function.update x i t)) (x i) :=
    ((hg.comp (contDiff_update x i)).differentiable (by decide) (x i))
  have h := deriv_fun_mul hf1 hg1
  simpa [Function.update_eq_self] using h

lemma coordIterDeriv_add {i : Fin 4} {n : ℕ} {f g : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    coordIterDeriv i n (fun y => f y + g y) = fun x => coordIterDeriv i n f x + coordIterDeriv i n g x := by
  induction n with
  | zero => funext x; simp [coordIterDeriv_zero]
  | succ n ih =>
    funext x
    rw [coordIterDeriv_succ i n, coordIterDeriv_succ i n, coordIterDeriv_succ i n, ih]
    exact coordIterDeriv_one_add (contDiff_coordIterDeriv hf) (contDiff_coordIterDeriv hg) x

lemma coordIterDeriv_const_mul {i : Fin 4} {n : ℕ} {c : ℝ} {f : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    coordIterDeriv i n (fun y => c * f y) = fun x => c * coordIterDeriv i n f x := by
  induction n with
  | zero => funext x; simp [coordIterDeriv_zero]
  | succ n ih =>
    funext x
    rw [coordIterDeriv_succ i n, coordIterDeriv_succ i n, ih]
    exact coordIterDeriv_one_const_mul (contDiff_coordIterDeriv hf) x

lemma partialDeriv_add {α : Fin 4 → ℕ} {f g : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : Fin 4 → ℝ) :
    partialDeriv α (fun y => f y + g y) x = partialDeriv α f x + partialDeriv α g x := by
  unfold partialDeriv
  rw [coordIterDeriv_add hf hg,
    coordIterDeriv_add (contDiff_coordIterDeriv hf) (contDiff_coordIterDeriv hg),
    coordIterDeriv_add (contDiff_coordIterDeriv (contDiff_coordIterDeriv hf))
      (contDiff_coordIterDeriv (contDiff_coordIterDeriv hg)),
    coordIterDeriv_add (contDiff_coordIterDeriv (contDiff_coordIterDeriv (contDiff_coordIterDeriv hf)))
      (contDiff_coordIterDeriv (contDiff_coordIterDeriv (contDiff_coordIterDeriv hg)))]

lemma partialDeriv_const_mul {α : Fin 4 → ℕ} {c : ℝ} {f : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Fin 4 → ℝ) :
    partialDeriv α (fun y => c * f y) x = c * partialDeriv α f x := by
  unfold partialDeriv
  rw [coordIterDeriv_const_mul hf,
    coordIterDeriv_const_mul (contDiff_coordIterDeriv hf),
    coordIterDeriv_const_mul (contDiff_coordIterDeriv (contDiff_coordIterDeriv hf)),
    coordIterDeriv_const_mul (contDiff_coordIterDeriv (contDiff_coordIterDeriv (contDiff_coordIterDeriv hf)))]

lemma partialDeriv_finsetSum {ι : Type*} (s : Finset ι) {α : Fin 4 → ℕ}
    {f : ι → (Fin 4 → ℝ) → ℝ} (hf : ∀ j ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f j)) (x : Fin 4 → ℝ) :
    partialDeriv α (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, partialDeriv α (f j) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : ∀ (i : Fin 4) (n : ℕ), coordIterDeriv i n (fun _ => (0 : ℝ)) = fun _ => 0 := by
      intro i n; funext y; simp [coordIterDeriv]
    simp [partialDeriv, hz]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ j ∈ s, f j y) :=
      ContDiff.sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [partialDeriv_add hfa hfs x, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma coordIterDeriv_congr_eventuallyEq {i : Fin 4} {n : ℕ} {f g : (Fin 4 → ℝ) → ℝ}
    {x₀ : Fin 4 → ℝ} (hfg : f =ᶠ[nhds x₀] g) :
    coordIterDeriv i n f =ᶠ[nhds x₀] coordIterDeriv i n g := by
  induction n with
  | zero => simpa [coordIterDeriv_zero] using hfg
  | succ n ih =>
    rw [coordIterDeriv_succ i n f, coordIterDeriv_succ i n g]
    filter_upwards [ih.eventually_nhds] with y hy
    change iteratedDeriv 1 (fun t => coordIterDeriv i n f (Function.update y i t)) (y i) =
      iteratedDeriv 1 (fun t => coordIterDeriv i n g (Function.update y i t)) (y i)
    rw [iteratedDeriv_one, iteratedDeriv_one]
    have hcomp : (fun s => coordIterDeriv i n f (Function.update y i s)) =ᶠ[nhds (y i)]
        (fun s => coordIterDeriv i n g (Function.update y i s)) := by
      have hcont : ContinuousAt (fun s => Function.update y i s) (y i) :=
        (contDiff_update y i).continuous.continuousAt
      have hy0 : Function.update y i (y i) = y := Function.update_eq_self i y
      rw [← hy0] at hy
      exact hcont.eventually hy
    exact hcomp.deriv_eq

lemma partialDeriv_congr_eventuallyEq {α : Fin 4 → ℕ} {f g : (Fin 4 → ℝ) → ℝ}
    {x₀ : Fin 4 → ℝ} (hfg : f =ᶠ[nhds x₀] g) :
    partialDeriv α f x₀ = partialDeriv α g x₀ :=
  (coordIterDeriv_congr_eventuallyEq
    (coordIterDeriv_congr_eventuallyEq
      (coordIterDeriv_congr_eventuallyEq
        (coordIterDeriv_congr_eventuallyEq hfg)))).self_of_nhds

lemma tsupport_coordIterDeriv_subset {i : Fin 4} {n : ℕ} {f : (Fin 4 → ℝ) → ℝ} :
    tsupport (coordIterDeriv i n f) ⊆ tsupport f := by
  intro x hx
  by_contra hnot
  have hzero : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hz : coordIterDeriv i n f =ᶠ[nhds x] coordIterDeriv i n 0 :=
    coordIterDeriv_congr_eventuallyEq hzero
  have hz0 : coordIterDeriv i n (0 : (Fin 4 → ℝ) → ℝ) = 0 := by
    funext y; simp [coordIterDeriv]
  rw [hz0] at hz
  exact notMem_tsupport_iff_eventuallyEq.mpr hz hx

lemma tsupport_partialDeriv_subset {α : Fin 4 → ℕ} {f : (Fin 4 → ℝ) → ℝ} :
    tsupport (partialDeriv α f) ⊆ tsupport f :=
  tsupport_coordIterDeriv_subset.trans
    (tsupport_coordIterDeriv_subset.trans
      (tsupport_coordIterDeriv_subset.trans tsupport_coordIterDeriv_subset))

lemma hasCompactSupport_partialDeriv {α : Fin 4 → ℕ} {f : (Fin 4 → ℝ) → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (partialDeriv α f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) tsupport_partialDeriv_subset

/-- Predicate expressing that `F g` has a smooth chain-rule expansion in derivatives of `g ∘ φ`
up to order `k` with explicit top-order coefficient `topCoeff`. -/
def HasChainExp (φ : (Fin 4 → ℝ) → ℝ) (k : ℕ) (topCoeff : (Fin 4 → ℝ) → ℝ)
    (F : (ℝ → ℝ) → (Fin 4 → ℝ) → ℝ) : Prop :=
  ∃ c : ℕ → (Fin 4 → ℝ) → ℝ,
    (∀ m, ContDiff ℝ (⊤ : ℕ∞) (c m)) ∧
    c k = topCoeff ∧
    ∀ (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → ∀ x,
      F g x = ∑ m ∈ Finset.range (k + 1), c m x * iteratedDeriv m g (φ x)

lemma hasChainExp_zero {φ : (Fin 4 → ℝ) → ℝ} :
    HasChainExp φ 0 (fun _ => 1) (fun g => fun x => g (φ x)) :=
  ⟨fun _ => fun _ => 1, fun _ => contDiff_const, rfl, fun g _ x => by simp⟩

lemma hasChainExp_step {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {k : ℕ} {topCoeff : (Fin 4 → ℝ) → ℝ} {F : (ℝ → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hF : HasChainExp φ k topCoeff F) (i : Fin 4) :
    HasChainExp φ (k + 1) (fun x => topCoeff x * coordIterDeriv i 1 φ x)
      (fun g => coordIterDeriv i 1 (F g)) := by
  obtain ⟨c, hc_sm, hck, hFeq⟩ := hF
  let dφ := coordIterDeriv i 1 φ
  have hdφ : ContDiff ℝ (⊤ : ℕ∞) dφ := contDiff_coordIterDeriv hφ
  let c' : ℕ → (Fin 4 → ℝ) → ℝ := fun m =>
    match m with
    | 0 => coordIterDeriv i 1 (c 0)
    | m + 1 => fun x =>
        (if m + 1 ≤ k then coordIterDeriv i 1 (c (m + 1)) x else 0) + c m x * dφ x
  refine ⟨c', ?_, ?_, ?_⟩
  · intro m
    cases m with
    | zero => exact contDiff_coordIterDeriv (hc_sm 0)
    | succ m =>
      by_cases hle : m + 1 ≤ k
      · simp only [c', ite_eq_left hle]
        exact (contDiff_coordIterDeriv (hc_sm (m + 1))).add ((hc_sm m).mul hdφ)
      · simp only [c', ite_eq_right hle, zero_add]
        exact (hc_sm m).mul hdφ
  · funext x
    simp only [c', show ¬(k + 1 ≤ k) by omega, ↓reduceIte, zero_add, hck, dφ]
  · intro g hg x
    dsimp only
    have hFg_eq : F g = fun y => ∑ m ∈ Finset.range (k + 1), c m y * iteratedDeriv m g (φ y) :=
      funext (hFeq g hg)
    rw [hFg_eq]
    have hsm_term : ∀ m ∈ Finset.range (k + 1),
        ContDiff ℝ (⊤ : ℕ∞) (fun y => c m y * iteratedDeriv m g (φ y)) := fun m _ =>
      (hc_sm m).mul ((contDiff_iteratedDeriv_top hg m).comp hφ)
    -- Differentiate the finite sum term by term
    have hderiv_sum : ∀ (s : Finset ℕ),
        (∀ m ∈ s, ContDiff ℝ (⊤ : ℕ∞) (fun y => c m y * iteratedDeriv m g (φ y))) →
        coordIterDeriv i 1 (fun y => ∑ m ∈ s, c m y * iteratedDeriv m g (φ y)) x =
          ∑ m ∈ s, coordIterDeriv i 1 (fun y => c m y * iteratedDeriv m g (φ y)) x := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [coordIterDeriv]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [coordIterDeriv_one_add (hs a (Finset.mem_insert_self a s))
            (ContDiff.sum fun m hm => hs m (Finset.mem_insert_of_mem hm)),
          ih fun m hm => hs m (Finset.mem_insert_of_mem hm)]
    rw [hderiv_sum _ hsm_term]
    have hterm : ∀ m ∈ Finset.range (k + 1),
        coordIterDeriv i 1 (fun y => c m y * iteratedDeriv m g (φ y)) x =
          coordIterDeriv i 1 (c m) x * iteratedDeriv m g (φ x) +
          (c m x * dφ x) * iteratedDeriv (m + 1) g (φ x) := by
      intro m _
      have hg_m : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m g) := contDiff_iteratedDeriv_top hg m
      have hg_mφ : ContDiff ℝ (⊤ : ℕ∞) (fun y => iteratedDeriv m g (φ y)) := hg_m.comp hφ
      rw [coordIterDeriv_one_mul (hc_sm m) hg_mφ]
      -- Chain rule on `iteratedDeriv m g ∘ φ` along coordinate `i`
      have hchain : coordIterDeriv i 1 (fun y => iteratedDeriv m g (φ y)) x =
          iteratedDeriv (m + 1) g (φ x) * dφ x := by
        dsimp only [dφ]
        unfold coordIterDeriv
        rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_succ]
        have h1 : HasDerivAt (iteratedDeriv m g) (deriv (iteratedDeriv m g) (φ x))
            (φ (Function.update x i (x i))) := by
          rw [Function.update_eq_self]
          exact (hg_m.differentiable (by decide) (φ x)).hasDerivAt
        have h2 : HasDerivAt (fun t => φ (Function.update x i t))
            (deriv (fun t => φ (Function.update x i t)) (x i)) (x i) :=
          ((hφ.comp (contDiff_update x i)).differentiable (by decide) (x i)).hasDerivAt
        exact (h1.comp (x i) h2).deriv
      rw [hchain]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Reindex RHS `∑ m ∈ range (k + 2), c' m x * g^(m)(φ x)`
    rw [Finset.sum_range_succ' (fun m => c' m x * iteratedDeriv m g (φ x)) (k + 1)]
    simp only [c', add_mul]
    rw [Finset.sum_add_distrib]
    have hleft : (∑ m ∈ Finset.range (k + 1),
        (if m + 1 ≤ k then coordIterDeriv i 1 (c (m + 1)) x else 0) *
          iteratedDeriv (m + 1) g (φ x)) +
        coordIterDeriv i 1 (c 0) x * iteratedDeriv 0 g (φ x) =
        ∑ m ∈ Finset.range (k + 1), coordIterDeriv i 1 (c m) x * iteratedDeriv m g (φ x) := by
      rw [Finset.sum_range_succ' (fun m => coordIterDeriv i 1 (c m) x * iteratedDeriv m g (φ x)) k]
      congr 1
      rw [Finset.sum_range_succ]
      simp only [show ¬(k + 1 ≤ k) by omega, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m + 1 ≤ k := by have := Finset.mem_range.mp hm; omega
      simp [hmk]
    linarith

lemma hasChainExp_coordIterDeriv {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {k : ℕ} {topCoeff : (Fin 4 → ℝ) → ℝ} {F : (ℝ → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hF : HasChainExp φ k topCoeff F) (i : Fin 4) (n : ℕ) :
    HasChainExp φ (k + n) (fun x => topCoeff x * (coordIterDeriv i 1 φ x) ^ n)
      (fun g => coordIterDeriv i n (F g)) := by
  induction n with
  | zero =>
    simpa [coordIterDeriv_zero] using hF
  | succ n ih =>
    have hstep := hasChainExp_step hφ ih i
    have h1 : k + n + 1 = k + (n + 1) := by omega
    have h2 : (fun x => topCoeff x * coordIterDeriv i 1 φ x ^ n * coordIterDeriv i 1 φ x) =
        fun x => topCoeff x * coordIterDeriv i 1 φ x ^ (n + 1) := by
      funext x; rw [pow_succ]; ring
    have h3 : (fun g => coordIterDeriv i 1 (coordIterDeriv i n (F g))) =
        fun g => coordIterDeriv i (n + 1) (F g) := by
      funext g; rw [coordIterDeriv_succ i n]
    rwa [h1, h2, h3] at hstep

/-- Full multivariate chain-rule expansion with exact top-order principal symbol coefficient. -/
lemma hasChainExp_partialDeriv {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (α : Fin 4 → ℕ) :
    HasChainExp φ (∑ i : Fin 4, α i) (fun x => ∏ i : Fin 4, (coordIterDeriv i 1 φ x) ^ (α i))
      (fun g => partialDeriv α (fun y => g (φ y))) := by
  have h3 := hasChainExp_coordIterDeriv hφ hasChainExp_zero 3 (α 3)
  have h2 := hasChainExp_coordIterDeriv hφ h3 2 (α 2)
  have h1 := hasChainExp_coordIterDeriv hφ h2 1 (α 1)
  have h0 := hasChainExp_coordIterDeriv hφ h1 0 (α 0)
  have heq1 : 0 + α 3 + α 2 + α 1 + α 0 = ∑ i : Fin 4, α i := by
    simp [Fin.sum_univ_four]; omega
  have heq2 : (fun x => 1 * coordIterDeriv 3 1 φ x ^ α 3 * coordIterDeriv 2 1 φ x ^ α 2 *
      coordIterDeriv 1 1 φ x ^ α 1 * coordIterDeriv 0 1 φ x ^ α 0) =
      fun x => ∏ i : Fin 4, coordIterDeriv i 1 φ x ^ α i := by
    funext x; simp [Fin.prod_univ_four]; ring
  rwa [heq1, heq2] at h0

/-- Taylor vanishing: if `g ∈ C^∞(ℝ)` vanishes to order `N` at `φ x`,
then `partialDeriv α (g ∘ φ) x = 0` for every `|α| ≤ N`. -/
lemma partialDeriv_comp_eq_zero_of_iteratedDeriv_zero {φ : (Fin 4 → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {x : Fin 4 → ℝ} {N : ℕ} (hvan : ∀ m ≤ N, iteratedDeriv m g (φ x) = 0)
    {α : Fin 4 → ℕ} (hα : ∑ i : Fin 4, α i ≤ N) :
    partialDeriv α (fun y => g (φ y)) x = 0 := by
  obtain ⟨c, _, _, heq⟩ := hasChainExp_partialDeriv hφ α
  change (fun g => partialDeriv α (fun y => g (φ y))) g x = 0
  rw [heq g hg x]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmN : m ≤ N := by have := Finset.mem_range.mp hm; omega
  rw [hvan m hmN, mul_zero]

/-- Iterated derivative of `(t - t₀)^N / N!` at `t = t₀`. -/
lemma iteratedDeriv_sub_pow_div_factorial (t0 : ℝ) (N m : ℕ) :
    iteratedDeriv m (fun t : ℝ => (t - t0) ^ N / (N.factorial : ℝ)) t0 =
      if m = N then 1 else 0 := by
  have hbase : ∀ (k r : ℕ) (t : ℝ),
      iteratedDeriv r (fun s : ℝ => (s - t0) ^ k) t =
        (k.descFactorial r : ℝ) * (t - t0) ^ (k - r) := by
    intro k r
    induction r with
    | zero => intro t; simp
    | succ r ih =>
      intro t
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv r (fun s : ℝ => (s - t0) ^ k) =
          fun s => (k.descFactorial r : ℝ) * (s - t0) ^ (k - r) := funext ih
      rw [hfun, deriv_const_mul_field']
      dsimp only
      have hpow : deriv (fun s : ℝ => (s - t0) ^ (k - r)) t =
          ((k - r : ℕ) : ℝ) * (t - t0) ^ (k - r - 1) := by
        simp [mul_one]
      rw [hpow, show k - r - 1 = k - (r + 1) by omega, Nat.descFactorial_succ]
      push_cast; ring
  have hdiv : (fun t : ℝ => (t - t0) ^ N / (N.factorial : ℝ)) =
      fun t => ((N.factorial : ℝ)⁻¹) * (t - t0) ^ N := by
    funext t; rw [div_eq_inv_mul]
  rw [hdiv, iteratedDeriv_const_mul_field, hbase N m t0, sub_self]
  by_cases hmN : m = N
  · subst hmN
    simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  · rw [ite_eq_right hmN]
    by_cases hlt : m < N
    · rw [zero_pow (by omega), mul_zero, mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp

/-- Principal symbol identity: testing `L : LinearPDO N` on `((φ · - φ x₀)^N / N!)`
extracts its exact homogeneous principal symbol at `x₀`. -/
lemma linearPDO_apply_principal_symbol {N : ℕ} (L : LinearPDO N) {φ : (Fin 4 → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x₀ : Fin 4 → ℝ) :
    L.apply (fun y => (φ y - φ x₀) ^ N / (N.factorial : ℝ)) x₀ =
      ∑ α ∈ (multiIndices N).filter (fun α => ∑ i : Fin 4, α i = N),
        L.coeff α x₀ * ∏ i : Fin 4, (coordIterDeriv i 1 φ x₀) ^ (α i) := by
  unfold LinearPDO.apply
  let g : ℝ → ℝ := fun t => (t - φ x₀) ^ N / (N.factorial : ℝ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := ((contDiff_id.sub contDiff_const).pow N).div_const _
  rw [← Finset.sum_filter_add_sum_filter_not (multiIndices N) (fun α => ∑ i : Fin 4, α i = N)]
  have hlower : ∑ α ∈ (multiIndices N).filter (fun α => ¬∑ i : Fin 4, α i = N),
      L.coeff α x₀ * partialDeriv α (fun y => g (φ y)) x₀ = 0 := by
    refine Finset.sum_eq_zero fun α hα => ?_
    have hmem := Finset.mem_filter.mp hα
    have hle : ∑ i : Fin 4, α i ≤ N := (Finset.mem_filter.mp hmem.1).2
    have hlt : ∑ i : Fin 4, α i < N := lt_of_le_of_ne hle hmem.2
    obtain ⟨c, _, _, heq⟩ := hasChainExp_partialDeriv hφ α
    have heq' : partialDeriv α (fun y => g (φ y)) x₀ =
        ∑ m ∈ Finset.range ((∑ i : Fin 4, α i) + 1), c m x₀ * iteratedDeriv m g (φ x₀) := heq g hg x₀
    rw [heq', Finset.sum_eq_zero]
    · rw [mul_zero]
    · intro m hm
      have hm_lt : m < N := by have := Finset.mem_range.mp hm; omega
      rw [iteratedDeriv_sub_pow_div_factorial, ite_eq_right hm_lt.ne, mul_zero]
  rw [hlower, add_zero]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : ∑ i : Fin 4, α i = N := (Finset.mem_filter.mp hα).2
  obtain ⟨c, _, hctop, heq⟩ := hasChainExp_partialDeriv hφ α
  have heq' : partialDeriv α (fun y => g (φ y)) x₀ =
      ∑ m ∈ Finset.range ((∑ i : Fin 4, α i) + 1), c m x₀ * iteratedDeriv m g (φ x₀) := heq g hg x₀
  rw [heq', hdeg, Finset.sum_eq_single N]
  · rw [iteratedDeriv_sub_pow_div_factorial, ite_eq_left rfl, mul_one]
    have htop : c N x₀ = ∏ i : Fin 4, (coordIterDeriv i 1 φ x₀) ^ (α i) := by
      have := congr_fun hctop x₀; simpa [hdeg] using this
    rw [htop]
  · intro m _ hmN
    rw [iteratedDeriv_sub_pow_div_factorial, ite_eq_right hmN, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h

/-- Smoothness and first partial derivatives of `φ_c(y) = y 0 * ‖(fromFin4 y).2 - c‖²`. -/
lemma phiC_eq_poly (c : Vec3) (y : Fin 4 → ℝ) :
    y 0 * ‖(fromFin4 y).2 - c‖ ^ 2 =
      y 0 * ((y 1 - c 0) ^ 2 + (y 2 - c 1) ^ 2 + (y 3 - c 2) ^ 2) := by
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  simp only [fromFin4, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp

lemma contDiff_phiC (c : Vec3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 4 → ℝ => y 0 * ‖(fromFin4 y).2 - c‖ ^ 2) := by
  have heq : (fun y : Fin 4 → ℝ => y 0 * ‖(fromFin4 y).2 - c‖ ^ 2) =
      fun y => y 0 * ((y 1 - c 0) ^ 2 + (y 2 - c 1) ^ 2 + (y 3 - c 2) ^ 2) :=
    funext (phiC_eq_poly c)
  rw [heq]
  exact (contDiff_coord 0).mul
    (((((contDiff_coord 1).sub contDiff_const).pow 2).add
      (((contDiff_coord 2).sub contDiff_const).pow 2)).add
      (((contDiff_coord 3).sub contDiff_const).pow 2))

lemma coordIterDeriv_one_phiC (c : Vec3) (x : Fin 4 → ℝ) :
    coordIterDeriv 0 1 (fun y => y 0 * ‖(fromFin4 y).2 - c‖ ^ 2) x = ‖(fromFin4 x).2 - c‖ ^ 2 ∧
    coordIterDeriv 1 1 (fun y => y 0 * ‖(fromFin4 y).2 - c‖ ^ 2) x = 2 * x 0 * (x 1 - c 0) ∧
    coordIterDeriv 2 1 (fun y => y 0 * ‖(fromFin4 y).2 - c‖ ^ 2) x = 2 * x 0 * (x 2 - c 1) ∧
    coordIterDeriv 3 1 (fun y => y 0 * ‖(fromFin4 y).2 - c‖ ^ 2) x = 2 * x 0 * (x 3 - c 2) := by
  have heq : (fun y : Fin 4 → ℝ => y 0 * ‖(fromFin4 y).2 - c‖ ^ 2) =
      fun y => y 0 * ((y 1 - c 0) ^ 2 + (y 2 - c 1) ^ 2 + (y 3 - c 2) ^ 2) :=
    funext (phiC_eq_poly c)
  have hnorm : (x 1 - c 0) ^ 2 + (x 2 - c 1) ^ 2 + (x 3 - c 2) ^ 2 = ‖(fromFin4 x).2 - c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [fromFin4, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold coordIterDeriv; rw [iteratedDeriv_one, heq]
    have h1 : (fun t : ℝ => Function.update x 0 t 0 *
        ((Function.update x 0 t 1 - c 0) ^ 2 + (Function.update x 0 t 2 - c 1) ^ 2 +
          (Function.update x 0 t 3 - c 2) ^ 2)) =
        fun t => t * ‖(fromFin4 x).2 - c‖ ^ 2 := by
      funext t; simp [hnorm]
    rw [h1, ((hasDerivAt_id' (x 0)).mul_const (‖(fromFin4 x).2 - c‖ ^ 2)).deriv]; ring
  · unfold coordIterDeriv; rw [iteratedDeriv_one, heq]
    have h1 : (fun t : ℝ => Function.update x 1 t 0 *
        ((Function.update x 1 t 1 - c 0) ^ 2 + (Function.update x 1 t 2 - c 1) ^ 2 +
          (Function.update x 1 t 3 - c 2) ^ 2)) =
        fun t => x 0 * ((t - c 0) ^ 2 + (x 2 - c 1) ^ 2 + (x 3 - c 2) ^ 2) := by
      funext t; simp
    rw [h1]
    have hsq : HasDerivAt (fun t : ℝ => (t - c 0) ^ 2) (2 * (x 1 - c 0) ^ (2 - 1) * 1) (x 1) :=
      ((hasDerivAt_id (x 1)).sub_const (c 0)).pow 2
    have hd := ((hsq.add_const ((x 2 - c 1) ^ 2)).add_const ((x 3 - c 2) ^ 2)).const_mul (x 0)
    rw [hd.deriv]; ring
  · unfold coordIterDeriv; rw [iteratedDeriv_one, heq]
    have h1 : (fun t : ℝ => Function.update x 2 t 0 *
        ((Function.update x 2 t 1 - c 0) ^ 2 + (Function.update x 2 t 2 - c 1) ^ 2 +
          (Function.update x 2 t 3 - c 2) ^ 2)) =
        fun t => x 0 * ((x 1 - c 0) ^ 2 + (t - c 1) ^ 2 + (x 3 - c 2) ^ 2) := by
      funext t; simp
    rw [h1]
    have hsq : HasDerivAt (fun t : ℝ => (t - c 1) ^ 2) (2 * (x 2 - c 1) ^ (2 - 1) * 1) (x 2) :=
      ((hasDerivAt_id (x 2)).sub_const (c 1)).pow 2
    have hd := ((hsq.const_add ((x 1 - c 0) ^ 2)).add_const ((x 3 - c 2) ^ 2)).const_mul (x 0)
    rw [hd.deriv]; ring
  · unfold coordIterDeriv; rw [iteratedDeriv_one, heq]
    have h1 : (fun t : ℝ => Function.update x 3 t 0 *
        ((Function.update x 3 t 1 - c 0) ^ 2 + (Function.update x 3 t 2 - c 1) ^ 2 +
          (Function.update x 3 t 3 - c 2) ^ 2)) =
        fun t => x 0 * ((x 1 - c 0) ^ 2 + (x 2 - c 1) ^ 2 + (t - c 2) ^ 2) := by
      funext t; simp
    rw [h1]
    have hsq : HasDerivAt (fun t : ℝ => (t - c 2) ^ 2) (2 * (x 3 - c 2) ^ (2 - 1) * 1) (x 3) :=
      ((hasDerivAt_id (x 3)).sub_const (c 2)).pow 2
    have hd := (hsq.const_add ((x 1 - c 0) ^ 2 + (x 2 - c 1) ^ 2)).const_mul (x 0)
    rw [hd.deriv]; ring

/-- Helper: total degree of `aeval f σ` when `σ` is homogeneous of degree `N` and each `f i` has degree `≤ d`. -/
lemma totalDegree_aeval_fin4_hom_le {N d : ℕ} (topSet : Finset (Fin 4 → ℕ))
    (htop : ∀ α ∈ topSet, ∑ i : Fin 4, α i = N) (c : (Fin 4 → ℕ) → ℝ)
    (f : Fin 4 → MvPolynomial (Fin 3) ℝ) (hf : ∀ i : Fin 4, (f i).totalDegree ≤ d) :
    (MvPolynomial.aeval f
      (∑ α ∈ topSet, MvPolynomial.C (c α) * ∏ i : Fin 4, MvPolynomial.X i ^ (α i))).totalDegree ≤ d * N := by
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro α hα
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
  let g : Fin 4 → MvPolynomial (Fin 3) ℝ := fun i => (MvPolynomial.aeval f) (MvPolynomial.X (R := ℝ) i ^ α i)
  have h1 : (MvPolynomial.C (c α) * ∏ i : Fin 4, g i).totalDegree ≤
      (MvPolynomial.C (c α)).totalDegree + (∏ i : Fin 4, g i).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  rw [MvPolynomial.totalDegree_C, zero_add] at h1
  refine h1.trans ((MvPolynomial.totalDegree_finsetProd Finset.univ g).trans ?_)
  calc ∑ i : Fin 4, (g i).totalDegree
      ≤ ∑ i : Fin 4, α i * d := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only [g]
        rw [map_pow, MvPolynomial.aeval_X]
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = (∑ i : Fin 4, α i) * d := (Finset.sum_mul _ _ _).symm
    _ = d * N := by rw [htop α hα, mul_comm]

/-- Part (2) minimal order `8 ≤ N` on the two-cycle surface via Principal Symbol + Kelvin inversion. -/
lemma thm3_part2_min_order (cfg : TwoCycleConfig) (B : Set (Fin 4 → ℝ)) (N : ℕ)
    (L : LinearPDO N) (hBopen : IsOpen B) (_hBne : B.Nonempty) (hBpos : ∀ x ∈ B, 0 < x 0)
    (hLcont : L.HasContinuousCoeffsOn B) (hLex : L.HasExactOrderOn B)
    (hann : ∀ (h : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ α δ : ℝ, ∀ x ∈ B,
      L.apply (fun y => h (y 0 * ‖(fromFin4 y).2 - twoCycleVel cfg α δ‖ ^ 2)) x = 0) :
    8 ≤ N := by
  obtain ⟨α₀, hα₀_mem, hα₀_deg, x₀, hx₀B, hα₀_ne⟩ := hLex
  -- Open neighborhood B' ⊆ B where L.coeff α₀ ≠ 0
  let B' : Set (Fin 4 → ℝ) := { x ∈ B | L.coeff α₀ x ≠ 0 }
  have hB'open : IsOpen B' :=
    (hLcont α₀ hα₀_mem).isOpen_inter_preimage hBopen isOpen_ne
  have hB'ne : B'.Nonempty := ⟨x₀, hx₀B, hα₀_ne⟩
  -- Pick x₁ ∈ B' with `eval v₁ (twoCycleQuartic cfg) ≠ 0`
  have hx₁_ex : ∃ x₁ ∈ B', MvPolynomial.eval (fun i => (fromFin4 x₁).2 i) (twoCycleQuartic cfg) ≠ 0 := by
    by_contra hall
    push Not at hall
    -- Lift `twoCycleQuartic cfg` to a 4-variable polynomial in `(x 1, x 2, x 3)` and vanish on B'
    obtain ⟨y₀, hy₀⟩ := hB'ne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB'open y₀ hy₀
    have hvan : ∀ w : Fin 3 → ℝ, (∀ i : Fin 3, w i ∈ Set.Ioo (y₀ i.succ - ε / 2) (y₀ i.succ + ε / 2)) →
        MvPolynomial.eval w (twoCycleQuartic cfg) = 0 := by
      intro w hw
      let x : Fin 4 → ℝ := Fin.cons (α := fun _ => ℝ) (y₀ 0) w
      have hxB' : x ∈ B' := by
        apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro j
        fin_cases j
        · simp [x, hε]
        · have h0 : w 0 ∈ Set.Ioo (y₀ 1 - ε / 2) (y₀ 1 + ε / 2) := hw 0
          rw [Real.dist_eq, abs_lt]; change _ < w 0 - y₀ 1 ∧ w 0 - y₀ 1 < _
          exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
        · have h1 : w 1 ∈ Set.Ioo (y₀ 2 - ε / 2) (y₀ 2 + ε / 2) := hw 1
          rw [Real.dist_eq, abs_lt]; change _ < w 1 - y₀ 2 ∧ w 1 - y₀ 2 < _
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        · have h2 : w 2 ∈ Set.Ioo (y₀ 3 - ε / 2) (y₀ 3 + ε / 2) := hw 2
          rw [Real.dist_eq, abs_lt]; change _ < w 2 - y₀ 3 ∧ w 2 - y₀ 3 < _
          exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      have hval := hall x hxB'
      have hcoord : (fun i : Fin 3 => (fromFin4 x).2 i) = w := by
        ext i; fin_cases i <;> rfl
      rwa [hcoord] at hval
    have hG0 := mvPoly_eq_zero_of_vanishes_on_box
      (fun i : Fin 3 => y₀ i.succ - ε / 2) (fun i : Fin 3 => y₀ i.succ + ε / 2)
      (fun i => by linarith) (twoCycleQuartic cfg) hvan
    exact twoCycleQuartic_ne_zero cfg hG0
  obtain ⟨x₁, hx₁B', hGv₁⟩ := hx₁_ex
  have hx₁B : x₁ ∈ B := hx₁B'.1
  have hlam₁ : 0 < x₁ 0 := hBpos x₁ hx₁B
  set lam₁ : ℝ := x₁ 0
  set v₁ : Vec3 := (fromFin4 x₁).2
  -- Principal symbol polynomial `σ ∈ MvPolynomial (Fin 4) ℝ`, homogeneous of degree N, nonzero!
  let topSet : Finset (Fin 4 → ℕ) := (multiIndices N).filter (fun α => ∑ i : Fin 4, α i = N)
  let σ : MvPolynomial (Fin 4) ℝ :=
    ∑ α ∈ topSet, MvPolynomial.C (L.coeff α x₁) * ∏ i : Fin 4, MvPolynomial.X i ^ (α i)
  have hσ_ne : σ ≠ 0 := by
    intro h0
    let s₀ : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm α₀
    have hc : σ.coeff s₀ = L.coeff α₀ x₁ := by
      dsimp only [σ]
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ α ∈ topSet,
          (MvPolynomial.C (L.coeff α x₁) * ∏ i : Fin 4, MvPolynomial.X i ^ α i).coeff s₀ =
          if α = α₀ then L.coeff α x₁ else 0 := by
        intro α _
        have hmon : MvPolynomial.C (L.coeff α x₁) * ∏ i : Fin 4, MvPolynomial.X i ^ α i =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (L.coeff α x₁) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rfl
        rw [hmon, MvPolynomial.coeff_monomial]
        have hiff : Finsupp.equivFunOnFinite.symm α = s₀ ↔ α = α₀ :=
          ⟨fun h => Finsupp.equivFunOnFinite.symm.injective h, fun h => by rw [h]⟩
        by_cases h : α = α₀
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single α₀]
      · simp
      · intro α _ hne; exact ite_eq_right hne
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hα₀_mem, hα₀_deg⟩) h
    rw [h0, AddMonoidAlgebra.coeff_zero] at hc
    exact hx₁B'.2 hc.symm
  -- Homogeneity of `eval (t • y) σ = t^N * eval y σ`
  have hσ_scale : ∀ (t : ℝ) (y : Fin 4 → ℝ),
      MvPolynomial.eval (fun i => t * y i) σ = t ^ N * MvPolynomial.eval y σ := by
    intro t y
    simp only [σ, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hdeg : ∑ i : Fin 4, α i = N := (Finset.mem_filter.mp hα).2
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    ring
  -- Define `Su = σ(Q3, 2 λ₁ X₀, 2 λ₁ X₁, 2 λ₁ X₂)` and `P = σ(1, 2 λ₁ X₀, 2 λ₁ X₁, 2 λ₁ X₂)`
  let fSu : Fin 4 → MvPolynomial (Fin 3) ℝ :=
    ![Q3, MvPolynomial.C (2 * lam₁) * MvPolynomial.X 0,
      MvPolynomial.C (2 * lam₁) * MvPolynomial.X 1,
      MvPolynomial.C (2 * lam₁) * MvPolynomial.X 2]
  let fP : Fin 4 → MvPolynomial (Fin 3) ℝ :=
    ![1, MvPolynomial.C (2 * lam₁) * MvPolynomial.X 0,
      MvPolynomial.C (2 * lam₁) * MvPolynomial.X 1,
      MvPolynomial.C (2 * lam₁) * MvPolynomial.X 2]
  let Su : MvPolynomial (Fin 3) ℝ := MvPolynomial.aeval fSu σ
  let P : MvPolynomial (Fin 3) ℝ := MvPolynomial.aeval fP σ
  -- Step 1: `P ≠ 0` and `P.totalDegree ≤ N`
  have hP_eval : ∀ w : Fin 3 → ℝ,
      MvPolynomial.eval w P = MvPolynomial.eval ![1, 2 * lam₁ * w 0, 2 * lam₁ * w 1, 2 * lam₁ * w 2] σ := by
    intro w
    dsimp only [P]
    induction σ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i ih =>
      rw [map_mul, map_mul, map_mul, ih]
      fin_cases i <;> simp [fP]
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hσ_ne
    apply mvPoly_eq_zero_of_vanishes_on_open
      (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_apply (0 : Fin 4)))
      ⟨![1, 0, 0, 0], by simp⟩
    intro y hy
    have hy0 : y 0 ≠ 0 := hy.ne'
    have hlam0 : 2 * lam₁ ≠ 0 := by positivity
    let w : Fin 3 → ℝ := fun i => y i.succ / (2 * lam₁ * y 0)
    have hrew : y = fun i : Fin 4 => y 0 * (![1, 2 * lam₁ * w 0, 2 * lam₁ * w 1, 2 * lam₁ * w 2] i) := by
      ext i
      fin_cases i
      · simp
      · change y 1 = y 0 * (2 * lam₁ * (y 1 / (2 * lam₁ * y 0))); field_simp [hy0, hlam0]
      · change y 2 = y 0 * (2 * lam₁ * (y 2 / (2 * lam₁ * y 0))); field_simp [hy0, hlam0]
      · change y 3 = y 0 * (2 * lam₁ * (y 3 / (2 * lam₁ * y 0))); field_simp [hy0, hlam0]
    rw [hrew, hσ_scale (y 0), ← hP_eval w, hP0, map_zero, mul_zero]
  have hP_deg : P.totalDegree ≤ N := by
    have h1 := totalDegree_aeval_fin4_hom_le (d := 1) topSet (fun α hα => (Finset.mem_filter.mp hα).2)
      (fun α => L.coeff α x₁) fP (fun i => by
        fin_cases i
        · simp [fP]
        · dsimp only [fP, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
        · dsimp only [fP, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
        · dsimp only [fP, Fin.reduceFinMk, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))
    simpa [P, σ] using h1
  -- Step 2: `Su.totalDegree ≤ 2 * N` and `eval u Su = σ(Q3(u), 2 λ₁ u)`
  have hSu_eval : ∀ u : Fin 3 → ℝ,
      MvPolynomial.eval u Su =
        MvPolynomial.eval ![MvPolynomial.eval u Q3, 2 * lam₁ * u 0, 2 * lam₁ * u 1, 2 * lam₁ * u 2] σ := by
    intro u
    dsimp only [Su]
    induction σ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i ih =>
      rw [map_mul, map_mul, map_mul, ih]
      fin_cases i <;> simp [fSu]
  have hSu_deg : Su.totalDegree ≤ 2 * N :=
    totalDegree_aeval_fin4_hom_le (d := 2) topSet (fun α hα => (Finset.mem_filter.mp hα).2)
      (fun α => L.coeff α x₁) fSu (fun i => by
        fin_cases i
        · simp [fSu, Q3_totalDegree]
        · dsimp only [fSu, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
        · dsimp only [fSu, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
        · dsimp only [fSu, Fin.reduceFinMk, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega))
  -- Step 3: `reflectShift v₁ Su` vanishes on the two-cycle surface, so `Gu ∣ Su`
  have hvan_Sc : VanishesOnSet (reflectShift v₁ Su)
      (Set.range fun p : ℝ × ℝ => twoCycleVel cfg p.1 p.2) := by
    rintro c ⟨⟨α, δ⟩, rfl⟩
    rw [eval_reflectShift, hSu_eval, eval_Q3]
    have htest := hann (fun t => (t - x₁ 0 * ‖(fromFin4 x₁).2 - twoCycleVel cfg α δ‖ ^ 2) ^ N / (N.factorial : ℝ))
      (((contDiff_id.sub contDiff_const).pow N).div_const _) α δ x₁ hx₁B
    rw [linearPDO_apply_principal_symbol L (contDiff_phiC (twoCycleVel cfg α δ)) x₁] at htest
    have hd := coordIterDeriv_one_phiC (twoCycleVel cfg α δ) x₁
    have hv0 : x₁ 1 - (twoCycleVel cfg α δ) 0 = (v₁ - twoCycleVel cfg α δ) 0 := rfl
    have hv1 : x₁ 2 - (twoCycleVel cfg α δ) 1 = (v₁ - twoCycleVel cfg α δ) 1 := rfl
    have hv2 : x₁ 3 - (twoCycleVel cfg α δ) 2 = (v₁ - twoCycleVel cfg α δ) 2 := rfl
    rw [← htest]
    simp only [σ, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun β _ => ?_
    congr 1
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2,
      hv0, hv1, hv2, lam₁, v₁]
  have hdvd_c : twoCycleQuartic cfg ∣ reflectShift v₁ Su :=
    (twoCycleQuartic_ideal_gen cfg (reflectShift v₁ Su)).mp hvan_Sc
  have href_inv : ∀ F : MvPolynomial (Fin 3) ℝ, reflectShift v₁ (reflectShift v₁ F) = F := by
    intro F
    apply mvPoly_ext_eval
    intro w
    have h1 : MvPolynomial.eval (fun i => (WithLp.toLp 2 w : Vec3) i) (reflectShift v₁ (reflectShift v₁ F)) =
        MvPolynomial.eval (fun i => (v₁ - WithLp.toLp 2 w) i) (reflectShift v₁ F) :=
      eval_reflectShift v₁ (WithLp.toLp 2 w) (reflectShift v₁ F)
    have h2 : MvPolynomial.eval (fun i => (v₁ - WithLp.toLp 2 w) i) (reflectShift v₁ F) =
        MvPolynomial.eval (fun i => (v₁ - (v₁ - WithLp.toLp 2 w)) i) F :=
      eval_reflectShift v₁ (v₁ - WithLp.toLp 2 w) F
    have h3 : (fun i : Fin 3 => (v₁ - (v₁ - WithLp.toLp 2 w)) i) = w := by
      ext i; exact sub_sub_cancel (v₁ i) (w i)
    exact h1.trans (h2.trans (by rw [h3]))
  set Gu := reflectShift v₁ (twoCycleQuartic cfg)
  have hdvd_u : Gu ∣ Su := by
    obtain ⟨H, hH⟩ := hdvd_c
    refine ⟨reflectShift v₁ H, ?_⟩
    have := congr_arg (reflectShift v₁) hH
    simpa [href_inv, Gu] using this
  obtain ⟨Hu, hSu_eq⟩ := hdvd_u
  -- Step 4: Apply Kelvin transform `kelvin3` to `Su = Gu * Hu`!
  have hkelvin_Su : kelvin3 (2 * N) Su = Q3 ^ N * P := by
    apply sub_eq_zero.mp
    apply mvPoly_eq_zero_of_vanishes_on_open
      (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_apply (0 : Fin 3)))
      ⟨![1, 0, 0], by simp⟩
    intro w hw
    have hQpos : 0 < MvPolynomial.eval w Q3 := by
      simp only [Q3, map_add, map_pow, MvPolynomial.eval_X]
      nlinarith [sq_pos_of_pos hw, sq_nonneg (w 1), sq_nonneg (w 2)]
    have hQne : MvPolynomial.eval w Q3 ≠ 0 := hQpos.ne'
    simp only [map_sub, map_mul, map_pow, eval_kelvin3 hSu_deg w hQne, hSu_eval, hP_eval]
    set q := MvPolynomial.eval w Q3
    have hQinv : MvPolynomial.eval (fun i => w i / q) Q3 = q⁻¹ := by
      have hsum : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = q := by
        simp [q, Q3]
      simp only [Q3, map_add, map_pow, MvPolynomial.eval_X]
      field_simp [hQne]
      linarith
    rw [hQinv]
    have hvec : ![q⁻¹, 2 * lam₁ * (w 0 / q), 2 * lam₁ * (w 1 / q), 2 * lam₁ * (w 2 / q)] =
        fun i : Fin 4 => q⁻¹ * (![1, 2 * lam₁ * w 0, 2 * lam₁ * w 1, 2 * lam₁ * w 2] i) := by
      ext i; fin_cases i <;> simp [div_eq_inv_mul] <;> ring
    rw [hvec, hσ_scale q⁻¹]
    have hpow : q ^ (2 * N) * (q⁻¹) ^ N = q ^ N := by
      rw [inv_pow, two_mul, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hQne), mul_one]
    rw [← mul_assoc, hpow, sub_self]
  obtain ⟨hGu_deg, hGt_deg, hGt_ndvd⟩ := kelvin3_twoCycleQuartic_props cfg v₁ hGv₁
  set Gt := kelvin3 4 Gu
  set dH := Hu.totalDegree
  set m := max (2 * N) (4 + dH)
  have hm_ge1 : 2 * N ≤ m := le_max_left _ _
  have hm_ge2 : 4 + dH ≤ m := le_max_right _ _
  have hdvd_pow : Gt ∣ Q3 ^ (m - N) * P := by
    have h1 : kelvin3 m Su = Q3 ^ (m - N) * P := by
      rw [kelvin3_shift_weight hSu_deg hm_ge1, hkelvin_Su, ← mul_assoc, ← pow_add,
        show m - 2 * N + N = m - N by omega]
    have h2 : kelvin3 m Su = Gt * kelvin3 (m - 4) Hu := by
      have hm4 : 4 + (m - 4) = m := by omega
      rw [hSu_eq, ← hm4, kelvin3_mul hGu_deg (by omega)]
      have hsub : 4 + (m - 4) - 4 = m - 4 := by omega
      rw [hsub]
    exact ⟨kelvin3 (m - 4) Hu, by rw [← h1, h2]⟩
  have hGt_dvd_P : Gt ∣ P := dvd_of_dvd_prime_pow_mul prime_Q3 hGt_ndvd (m - N) hdvd_pow
  obtain ⟨R, hR⟩ := hGt_dvd_P
  have hGt_ne : Gt ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hGt_deg; omega
  have hR_ne : R ≠ 0 := fun h0 => hP_ne (by rw [hR, h0, mul_zero])
  have hdeg_eq := totalDegree_mul_eq hGt_ne hR_ne
  rw [← hR, hGt_deg] at hdeg_eq
  omega

/-! ## 6. Formal Adjoint Integration by Parts on `ℝ⁴` -/

/-- One-coordinate integration by parts for `f ∈ C^∞(ℝ⁴)` and `g ∈ C_c^∞(ℝ⁴)`. -/
lemma integral_mul_coordIterDeriv_one (i : Fin 4) {f g : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) :
    ∫ x, f x * (- coordIterDeriv i 1 g x) = ∫ x, coordIterDeriv i 1 f x * g x := by
  let e : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) i
  have hL : ∫ x, f x * (- coordIterDeriv i 1 g x) =
      ∫ p : ℝ × (Fin 3 → ℝ), f (e.symm p) * (- coordIterDeriv i 1 g (e.symm p)) := by
    rw [← hmp.symm.integral_comp' (g := fun x => f x * (- coordIterDeriv i 1 g x))]
    rfl
  have hR : ∫ x, coordIterDeriv i 1 f x * g x =
      ∫ p : ℝ × (Fin 3 → ℝ), coordIterDeriv i 1 f (e.symm p) * g (e.symm p) := by
    rw [← hmp.symm.integral_comp' (g := fun x => coordIterDeriv i 1 f x * g x)]
    rfl
  -- Integrability of all compactly supported continuous products on `ℝ⁴`
  have hg'_supp : HasCompactSupport (coordIterDeriv i 1 g) :=
    hg_supp.of_isClosed_subset (isClosed_tsupport _) tsupport_coordIterDeriv_subset
  have hint_fg : Integrable (fun x => f x * g x) volume :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (hg_supp.mul_left)
  have hint_fdg : Integrable (fun x => f x * (- coordIterDeriv i 1 g x)) volume :=
    (hf.continuous.mul (contDiff_coordIterDeriv hg).continuous.neg).integrable_of_hasCompactSupport
      (hg'_supp.neg.mul_left)
  have hint_dfg : Integrable (fun x => coordIterDeriv i 1 f x * g x) volume :=
    ((contDiff_coordIterDeriv hf).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hg_supp.mul_left
  rw [hL, hR]
  have hint1 : Integrable (fun p : ℝ × (Fin 3 → ℝ) => f (e.symm p) * (- coordIterDeriv i 1 g (e.symm p)))
      (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_fdg
  have hint2 : Integrable (fun p : ℝ × (Fin 3 → ℝ) => coordIterDeriv i 1 f (e.symm p) * g (e.symm p))
      (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_dfg
  rw [Measure.volume_eq_prod, integral_prod _ hint1, integral_prod _ hint2,
    integral_integral_swap hint1]
  conv_rhs => rw [integral_integral_swap hint2]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  -- 1D IBP along `t ↦ e.symm (t, y) = i.insertNth t y`
  have hupd : ∀ t s : ℝ, Function.update (e.symm (t, y)) i s = e.symm (s, y) := by
    intro t s
    ext j
    change Function.update (i.insertNth (α := fun _ => ℝ) t y) i s j = i.insertNth (α := fun _ => ℝ) s y j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp
  have hcoord_eq : ∀ t : ℝ, (e.symm (t, y)) i = t := fun t => by
    change i.insertNth (α := fun _ => ℝ) t y i = t; simp
  have hfg_1d_cont : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => e.symm (t, y)) := by
    have heq : (fun t : ℝ => e.symm (t, y)) = fun t => Function.update (e.symm (0, y)) i t :=
      funext fun t => (hupd 0 t).symm
    rw [heq]; exact contDiff_update (e.symm (0, y)) i
  let u : ℝ → ℝ := fun t => f (e.symm (t, y))
  let u' : ℝ → ℝ := fun t => coordIterDeriv i 1 f (e.symm (t, y))
  let v : ℝ → ℝ := fun t => g (e.symm (t, y))
  let v' : ℝ → ℝ := fun t => coordIterDeriv i 1 g (e.symm (t, y))
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := by
    intro t
    have hsm : ContDiff ℝ (⊤ : ℕ∞) u := hf.comp hfg_1d_cont
    have hd := (hsm.differentiable (by decide) t).hasDerivAt
    have hder : deriv u t = u' t := by
      dsimp only [u', coordIterDeriv]
      rw [iteratedDeriv_one, hcoord_eq t]
      congr 1; funext s; rw [hupd t s]
    rwa [hder] at hd
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (v' t) t := by
    intro t
    have hsm : ContDiff ℝ (⊤ : ℕ∞) v := hg.comp hfg_1d_cont
    have hd := (hsm.differentiable (by decide) t).hasDerivAt
    have hder : deriv v t = v' t := by
      dsimp only [v', coordIterDeriv]
      rw [iteratedDeriv_one, hcoord_eq t]
      congr 1; funext s; rw [hupd t s]
    rwa [hder] at hd
  -- Compact support of `v` and `v'` on `ℝ`
  have hv_supp : HasCompactSupport v := by
    obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : Fin 4 → ℝ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) ?_
    intro t ht
    have hmem : e.symm (t, y) ∈ Function.support g := ht
    have hle : dist (e.symm (t, y)) 0 ≤ R := hR (subset_tsupport g hmem)
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖t‖ = ‖e.symm (t, y) i‖ := by rw [hcoord_eq t]
      _ ≤ ‖e.symm (t, y)‖ := norm_le_pi_norm _ i
      _ = dist (e.symm (t, y)) 0 := (dist_zero_right _).symm
      _ ≤ R := hle
  have hv'_supp : HasCompactSupport v' := by
    have hg'_supp : HasCompactSupport (coordIterDeriv i 1 g) :=
      hg_supp.of_isClosed_subset (isClosed_tsupport _) tsupport_coordIterDeriv_subset
    obtain ⟨R, hR⟩ := hg'_supp.isBounded.subset_closedBall (0 : Fin 4 → ℝ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) ?_
    intro t ht
    have hle : dist (e.symm (t, y)) 0 ≤ R := hR (subset_tsupport _ ht)
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖t‖ = ‖e.symm (t, y) i‖ := by rw [hcoord_eq t]
      _ ≤ ‖e.symm (t, y)‖ := norm_le_pi_norm _ i
      _ = dist (e.symm (t, y)) 0 := (dist_zero_right _).symm
      _ ≤ R := hle
  have huv : Integrable (u * v) volume :=
    ((hf.comp hfg_1d_cont).continuous.mul (hg.comp hfg_1d_cont).continuous).integrable_of_hasCompactSupport
      hv_supp.mul_left
  have huv' : Integrable (u * v') volume :=
    ((hf.comp hfg_1d_cont).continuous.mul
      ((contDiff_coordIterDeriv hg).comp hfg_1d_cont).continuous).integrable_of_hasCompactSupport
      hv'_supp.mul_left
  have hu'v : Integrable (u' * v) volume :=
    (((contDiff_coordIterDeriv hf).comp hfg_1d_cont).continuous.mul
      (hg.comp hfg_1d_cont).continuous).integrable_of_hasCompactSupport hv_supp.mul_left
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => hu_deriv t) (fun t _ => hv_deriv t) huv' hu'v huv
  have hneg : ∫ t : ℝ, u t * (- v' t) = - ∫ t : ℝ, u t * v' t := by
    simp_rw [mul_neg]; exact integral_neg _
  change ∫ t : ℝ, u t * (- v' t) = ∫ t : ℝ, u' t * v t
  rw [hneg, hibp, neg_neg]

lemma integral_mul_coordIterDeriv (i : Fin 4) (n : ℕ) {f g : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) :
    ∫ x, f x * ((-1 : ℝ) ^ n * coordIterDeriv i n g x) = ∫ x, coordIterDeriv i n f x * g x := by
  induction n generalizing f g with
  | zero => simp [coordIterDeriv_zero]
  | succ n ih =>
    have hstep1 : ∫ x, f x * ((-1 : ℝ) ^ (n + 1) * coordIterDeriv i (n + 1) g x) =
        ∫ x, (coordIterDeriv i 1 f x) * ((-1 : ℝ) ^ n * coordIterDeriv i n g x) := by
      have h1 : ∀ x, f x * ((-1 : ℝ) ^ (n + 1) * coordIterDeriv i (n + 1) g x) =
          (-1 : ℝ) ^ n * (f x * (- coordIterDeriv i 1 (coordIterDeriv i n g) x)) := by
        intro x; rw [coordIterDeriv_succ, pow_succ]; ring
      simp_rw [h1]
      rw [integral_const_mul,
        integral_mul_coordIterDeriv_one i hf (contDiff_coordIterDeriv hg)
          (hg_supp.of_isClosed_subset (isClosed_tsupport _) tsupport_coordIterDeriv_subset),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [hstep1, ih (contDiff_coordIterDeriv hf) hg hg_supp]
    have hcomm : coordIterDeriv i n (coordIterDeriv i 1 f) = coordIterDeriv i (n + 1) f := by
      clear ih hstep1 hg hg_supp
      induction n generalizing f with
      | zero => simp [coordIterDeriv_zero]
      | succ n ihn =>
        rw [coordIterDeriv_succ i n, ihn hf, ← coordIterDeriv_succ i (n + 1)]
    rw [hcomm]

/-- Schwarz's theorem for first coordinate derivatives of smooth functions on `ℝ⁴`. -/
lemma coordIterDeriv_comm_one (i j : Fin 4) {h : (Fin 4 → ℝ) → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    coordIterDeriv i 1 (coordIterDeriv j 1 h) = coordIterDeriv j 1 (coordIterDeriv i 1 h) := by
  funext x
  rw [coordIterDeriv_one_eq_fderiv (contDiff_coordIterDeriv hh),
    coordIterDeriv_one_eq_fderiv (contDiff_coordIterDeriv hh)]
  have hd_ev : ∀ k : Fin 4, fderiv ℝ (coordIterDeriv k 1 h) x =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ h) x) := by
    intro k
    let evk : ((Fin 4 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))
    have heq : coordIterDeriv k 1 h = fun y => evk (fderiv ℝ h y) :=
      funext (coordIterDeriv_one_eq_fderiv hh)
    rw [heq]
    have hfd : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) x) x :=
      ((hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by decide) x).hasFDerivAt
    exact (evk.hasFDerivAt.comp x hfd).fderiv
  rw [hd_ev j, hd_ev i]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hsymm := (hh.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

lemma coordIterDeriv_comm (i j : Fin 4) (m n : ℕ) {h : (Fin 4 → ℝ) → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    coordIterDeriv i m (coordIterDeriv j n h) = coordIterDeriv j n (coordIterDeriv i m h) := by
  have h1 : ∀ (n : ℕ) {h : (Fin 4 → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) h →
      coordIterDeriv i 1 (coordIterDeriv j n h) = coordIterDeriv j n (coordIterDeriv i 1 h) := by
    intro n
    induction n with
    | zero => intro h _; simp [coordIterDeriv_zero]
    | succ n ih =>
      intro h hh
      rw [coordIterDeriv_succ j n h, coordIterDeriv_succ j n (coordIterDeriv i 1 h),
        coordIterDeriv_comm_one i j (contDiff_coordIterDeriv hh), ih hh]
  induction m generalizing h with
  | zero => simp [coordIterDeriv_zero]
  | succ m ih =>
    rw [coordIterDeriv_succ i m, coordIterDeriv_succ i m, ih hh, h1 n (contDiff_coordIterDeriv hh)]

lemma integral_mul_partialDeriv (α : Fin 4 → ℕ) {f g : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) :
    ∫ x, f x * ((-1 : ℝ) ^ (∑ i : Fin 4, α i) * partialDeriv α g x) =
      ∫ x, partialDeriv α f x * g x := by
  have hsum : ∑ i : Fin 4, α i = α 0 + α 1 + α 2 + α 3 := by simp [Fin.sum_univ_four]
  rw [hsum, pow_add, pow_add, pow_add]
  unfold partialDeriv
  have h0 : ∫ x, f x * (((-1 : ℝ) ^ α 0 * (-1 : ℝ) ^ α 1 * (-1 : ℝ) ^ α 2 * (-1 : ℝ) ^ α 3) *
      coordIterDeriv 0 (α 0) (coordIterDeriv 1 (α 1) (coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) g))) x) =
      ((-1 : ℝ) ^ α 1 * (-1 : ℝ) ^ α 2 * (-1 : ℝ) ^ α 3) *
      ∫ x, coordIterDeriv 0 (α 0) f x *
        coordIterDeriv 1 (α 1) (coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) g)) x := by
    have hrew : ∀ x, f x * (((-1 : ℝ) ^ α 0 * (-1 : ℝ) ^ α 1 * (-1 : ℝ) ^ α 2 * (-1 : ℝ) ^ α 3) *
        coordIterDeriv 0 (α 0) (coordIterDeriv 1 (α 1) (coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) g))) x) =
        ((-1 : ℝ) ^ α 1 * (-1 : ℝ) ^ α 2 * (-1 : ℝ) ^ α 3) *
          (f x * ((-1 : ℝ) ^ α 0 * coordIterDeriv 0 (α 0)
            (coordIterDeriv 1 (α 1) (coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) g))) x)) := fun x => by ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_mul_coordIterDeriv 0 (α 0) hf
      (contDiff_coordIterDeriv (contDiff_coordIterDeriv (contDiff_coordIterDeriv hg)))
      (hg_supp.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_coordIterDeriv_subset.trans
          (tsupport_coordIterDeriv_subset.trans tsupport_coordIterDeriv_subset)))]
  rw [h0, ← integral_const_mul]
  have h1 : ∫ x, ((-1 : ℝ) ^ α 1 * (-1 : ℝ) ^ α 2 * (-1 : ℝ) ^ α 3) *
      (coordIterDeriv 0 (α 0) f x *
        coordIterDeriv 1 (α 1) (coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) g)) x) =
      ((-1 : ℝ) ^ α 2 * (-1 : ℝ) ^ α 3) *
      ∫ x, coordIterDeriv 1 (α 1) (coordIterDeriv 0 (α 0) f) x *
        coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) g) x := by
    have hrew : ∀ x, ((-1 : ℝ) ^ α 1 * (-1 : ℝ) ^ α 2 * (-1 : ℝ) ^ α 3) *
        (coordIterDeriv 0 (α 0) f x *
          coordIterDeriv 1 (α 1) (coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) g)) x) =
        ((-1 : ℝ) ^ α 2 * (-1 : ℝ) ^ α 3) *
          (coordIterDeriv 0 (α 0) f x * ((-1 : ℝ) ^ α 1 *
            coordIterDeriv 1 (α 1) (coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) g)) x)) := fun x => by ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_mul_coordIterDeriv 1 (α 1) (contDiff_coordIterDeriv hf)
      (contDiff_coordIterDeriv (contDiff_coordIterDeriv hg))
      (hg_supp.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_coordIterDeriv_subset.trans tsupport_coordIterDeriv_subset))]
  rw [h1, ← integral_const_mul]
  have h2 : ∫ x, ((-1 : ℝ) ^ α 2 * (-1 : ℝ) ^ α 3) *
      (coordIterDeriv 1 (α 1) (coordIterDeriv 0 (α 0) f) x *
        coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) g) x) =
      (-1 : ℝ) ^ α 3 *
      ∫ x, coordIterDeriv 2 (α 2) (coordIterDeriv 1 (α 1) (coordIterDeriv 0 (α 0) f)) x *
        coordIterDeriv 3 (α 3) g x := by
    have hrew : ∀ x, ((-1 : ℝ) ^ α 2 * (-1 : ℝ) ^ α 3) *
        (coordIterDeriv 1 (α 1) (coordIterDeriv 0 (α 0) f) x *
          coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) g) x) =
        (-1 : ℝ) ^ α 3 *
          (coordIterDeriv 1 (α 1) (coordIterDeriv 0 (α 0) f) x * ((-1 : ℝ) ^ α 2 *
            coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) g) x)) := fun x => by ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_mul_coordIterDeriv 2 (α 2)
      (contDiff_coordIterDeriv (contDiff_coordIterDeriv hf))
      (contDiff_coordIterDeriv hg)
      (hg_supp.of_isClosed_subset (isClosed_tsupport _) tsupport_coordIterDeriv_subset)]
  rw [h2, ← integral_const_mul]
  have h3 : ∫ x, (-1 : ℝ) ^ α 3 *
      (coordIterDeriv 2 (α 2) (coordIterDeriv 1 (α 1) (coordIterDeriv 0 (α 0) f)) x *
        coordIterDeriv 3 (α 3) g x) =
      ∫ x, coordIterDeriv 3 (α 3) (coordIterDeriv 2 (α 2)
        (coordIterDeriv 1 (α 1) (coordIterDeriv 0 (α 0) f))) x * g x := by
    have hrew : ∀ x, (-1 : ℝ) ^ α 3 *
        (coordIterDeriv 2 (α 2) (coordIterDeriv 1 (α 1) (coordIterDeriv 0 (α 0) f)) x *
          coordIterDeriv 3 (α 3) g x) =
        coordIterDeriv 2 (α 2) (coordIterDeriv 1 (α 1) (coordIterDeriv 0 (α 0) f)) x *
          ((-1 : ℝ) ^ α 3 * coordIterDeriv 3 (α 3) g x) := fun x => by ring
    simp_rw [hrew]
    exact integral_mul_coordIterDeriv 3 (α 3)
      (contDiff_coordIterDeriv (contDiff_coordIterDeriv (contDiff_coordIterDeriv hf))) hg hg_supp
  rw [h3]
  have hreorder : coordIterDeriv 3 (α 3) (coordIterDeriv 2 (α 2)
      (coordIterDeriv 1 (α 1) (coordIterDeriv 0 (α 0) f))) =
      coordIterDeriv 0 (α 0) (coordIterDeriv 1 (α 1)
        (coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) f))) := by
    rw [coordIterDeriv_comm 1 0 (α 1) (α 0) hf,
      coordIterDeriv_comm 2 0 (α 2) (α 0) (contDiff_coordIterDeriv hf),
      coordIterDeriv_comm 3 0 (α 3) (α 0) (contDiff_coordIterDeriv (contDiff_coordIterDeriv hf))]
    congr 1
    rw [coordIterDeriv_comm 2 1 (α 2) (α 1) hf,
      coordIterDeriv_comm 3 1 (α 3) (α 1) (contDiff_coordIterDeriv hf)]
    congr 1
    exact coordIterDeriv_comm 3 2 (α 3) (α 2) hf
  rw [hreorder]

/-- Full formal adjoint identity `∫ f · (L* χ) = ∫ (L f) · χ` for smooth `L`, `f`, and `χ ∈ C_c^∞`. -/
lemma integral_mul_formalAdjoint {N : ℕ} (L : LinearPDO N)
    (hLsm : ∀ α ∈ multiIndices N, ContDiff ℝ (⊤ : ℕ∞) (L.coeff α))
    {f χ : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : HasCompactSupport χ) :
    ∫ x, f x * L.formalAdjoint χ x = ∫ x, L.apply f x * χ x := by
  unfold LinearPDO.formalAdjoint LinearPDO.apply
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  have hintL : ∀ α ∈ multiIndices N,
      Integrable (fun x => f x * (((-1 : ℝ) ^ ∑ i : Fin 4, α i) *
        partialDeriv α (fun y => L.coeff α y * χ y) x)) volume := by
    intro α hα
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y => L.coeff α y * χ y) := (hLsm α hα).mul hχ
    have hcs : HasCompactSupport (partialDeriv α (fun y => L.coeff α y * χ y)) :=
      hasCompactSupport_partialDeriv hχ_supp.mul_left
    exact (hf.continuous.mul (continuous_const.mul (contDiff_partialDeriv hsm).continuous)).integrable_of_hasCompactSupport
      (hcs.mul_left.mul_left)
  have hintR : ∀ α ∈ multiIndices N,
      Integrable (fun x => L.coeff α x * partialDeriv α f x * χ x) volume := by
    intro α hα
    exact (((hLsm α hα).continuous.mul (contDiff_partialDeriv hf).continuous).mul
      hχ.continuous).integrable_of_hasCompactSupport hχ_supp.mul_left
  rw [integral_finsetSum _ hintL, integral_finsetSum _ hintR]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y => L.coeff α y * χ y) := (hLsm α hα).mul hχ
  rw [integral_mul_partialDeriv α hf hsm hχ_supp.mul_left]
  refine integral_congr_ae (ae_of_all _ fun x => by ring)

/-! ## 7. Constructive Order-`2D` Annihilator `L_G` (Part (1)) and Full Theorem 3 -/

/-- Stirling-type coefficients for `(λ ∂_λ)^m = ∑_{r ≤ m} eulerPowCoeff m r · λ^r ∂_λ^r`. -/
def eulerPowCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, r => (r : ℝ) * eulerPowCoeff m r + if r = 0 then 0 else eulerPowCoeff m (r - 1)

lemma eulerPowCoeff_eq_zero_of_gt : ∀ (m r : ℕ), m < r → eulerPowCoeff m r = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | m + 1, 0, h => by omega
  | m + 1, r + 1, h => by
    simp only [eulerPowCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [eulerPowCoeff_eq_zero_of_gt m (r + 1) (by omega),
      eulerPowCoeff_eq_zero_of_gt m r (by omega)]
    ring

/-- Pure-number identity `∑_{r ≤ m} eulerPowCoeff m r · (s)_r = s^m`. -/
lemma sum_eulerPowCoeff_descFactorial (m s : ℕ) :
    ∑ r ∈ Finset.range (m + 1), eulerPowCoeff m r * (s.descFactorial r : ℝ) = (s : ℝ) ^ m := by
  induction m with
  | zero => simp [eulerPowCoeff]
  | succ m ih =>
    simp only [eulerPowCoeff, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ r ∈ Finset.range (m + 2),
        (r : ℝ) * eulerPowCoeff m r * (s.descFactorial r : ℝ) =
        ∑ r ∈ Finset.range (m + 1), eulerPowCoeff m r * ((r : ℝ) * (s.descFactorial r : ℝ)) := by
      rw [Finset.sum_range_succ, eulerPowCoeff_eq_zero_of_gt m (m + 1) (by omega)]
      simp only [mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun r _ => by ring
    have h2 : ∑ r ∈ Finset.range (m + 2),
        (if r = 0 then (0 : ℝ) else eulerPowCoeff m (r - 1)) * (s.descFactorial r : ℝ) =
        ∑ r ∈ Finset.range (m + 1), eulerPowCoeff m r * (s.descFactorial (r + 1) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    have hcomb : ∀ r ∈ Finset.range (m + 1),
        eulerPowCoeff m r * ((r : ℝ) * (s.descFactorial r : ℝ)) +
        eulerPowCoeff m r * (s.descFactorial (r + 1) : ℝ) =
        (s : ℝ) * (eulerPowCoeff m r * (s.descFactorial r : ℝ)) := by
      intro r _
      have hdesc : (r : ℝ) * (s.descFactorial r : ℝ) + (s.descFactorial (r + 1) : ℝ) =
          (s : ℝ) * (s.descFactorial r : ℝ) := by
        by_cases hle : r ≤ s
        · rw [Nat.descFactorial_succ]
          have hsub : (r : ℝ) + ((s - r : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast Nat.add_sub_cancel' hle
          push_cast
          nlinarith
        · have h0 : s.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          have h1 : s.descFactorial (r + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h0, h1]; simp
      calc _ = eulerPowCoeff m r * ((r : ℝ) * (s.descFactorial r : ℝ) + (s.descFactorial (r + 1) : ℝ)) := by ring
        _ = eulerPowCoeff m r * ((s : ℝ) * (s.descFactorial r : ℝ)) := by rw [hdesc]
        _ = (s : ℝ) * (eulerPowCoeff m r * (s.descFactorial r : ℝ)) := by ring
    rw [Finset.sum_congr rfl hcomb, ← Finset.mul_sum, ih, pow_succ']

/-- Coefficients of `P(E_λ) = ∑_r eulerOpCoeff P r · λ^r ∂_λ^r` for a polynomial `P : Polynomial ℝ`. -/
noncomputable def eulerOpCoeff (P : Polynomial ℝ) (r : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * eulerPowCoeff m r

lemma eulerOpCoeff_eq_zero_of_gt (P : Polynomial ℝ) {r : ℕ} (hr : P.natDegree < r) :
    eulerOpCoeff P r = 0 := by
  unfold eulerOpCoeff
  refine Finset.sum_eq_zero fun m hm => ?_
  have hlt : m < r := by have := Finset.mem_range.mp hm; omega
  rw [eulerPowCoeff_eq_zero_of_gt m r hlt, mul_zero]

lemma eulerOpCoeff_one (r : ℕ) : eulerOpCoeff (1 : Polynomial ℝ) r = if r = 0 then 1 else 0 := by
  unfold eulerOpCoeff
  simp only [Polynomial.natDegree_one]
  rw [Finset.range_one, Finset.sum_singleton, Polynomial.coeff_one_zero, one_mul]
  cases r with
  | zero => simp [eulerPowCoeff]
  | succ r => simp [eulerPowCoeff]

/-- Exact action of `P(E_λ)` on `λ^s`: `∑_{r ≤ d} eulerOpCoeff P r · λ^r · ∂_λ^r (λ^s) = P(s) · λ^s`. -/
lemma sum_eulerOpCoeff_pow_deriv (P : Polynomial ℝ) {d : ℕ} (hd : P.natDegree ≤ d)
    (s : ℕ) (lam : ℝ) :
    ∑ r ∈ Finset.range (d + 1),
      eulerOpCoeff P r * lam ^ r * iteratedDeriv r (fun t : ℝ => t ^ s) lam =
      P.eval (s : ℝ) * lam ^ s := by
  have hideriv : ∀ r : ℕ, lam ^ r * iteratedDeriv r (fun t : ℝ => t ^ s) lam =
      (s.descFactorial r : ℝ) * lam ^ s := by
    intro r
    have hbase : ∀ (k : ℕ) (t : ℝ),
        iteratedDeriv k (fun u : ℝ => u ^ s) t = (s.descFactorial k : ℝ) * t ^ (s - k) := by
      intro k
      induction k with
      | zero => intro t; simp
      | succ k ih =>
        intro t
        rw [iteratedDeriv_succ, show iteratedDeriv k (fun u : ℝ => u ^ s) =
            fun u => (s.descFactorial k : ℝ) * u ^ (s - k) from funext ih,
          deriv_const_mul_field']
        dsimp only
        rw [deriv_pow_field, show s - k - 1 = s - (k + 1) by omega, Nat.descFactorial_succ]
        push_cast; ring
    rw [hbase r lam]
    by_cases hle : r ≤ s
    · calc lam ^ r * ((s.descFactorial r : ℝ) * lam ^ (s - r))
          = (s.descFactorial r : ℝ) * (lam ^ r * lam ^ (s - r)) := by ring
        _ = (s.descFactorial r : ℝ) * lam ^ (r + (s - r)) := by rw [← pow_add]
        _ = (s.descFactorial r : ℝ) * lam ^ s := by rw [Nat.add_sub_cancel' hle]
    · have h0 : s.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]
  simp_rw [mul_assoc, hideriv, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  unfold eulerOpCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.range (P.natDegree + 1),
      ∑ r ∈ Finset.range (d + 1), P.coeff m * eulerPowCoeff m r * (s.descFactorial r : ℝ) =
        P.coeff m * (s : ℝ) ^ m := by
    intro m hm
    have hmd : m ≤ d := by have := Finset.mem_range.mp hm; omega
    have hrew : ∀ r, P.coeff m * eulerPowCoeff m r * (s.descFactorial r : ℝ) =
        P.coeff m * (eulerPowCoeff m r * (s.descFactorial r : ℝ)) := fun r => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmd)) (fun r _ hr => by
      have hgt : m < r := by rw [Finset.mem_range] at hr; omega
      rw [eulerPowCoeff_eq_zero_of_gt m r hgt, zero_mul])]
    exact sum_eulerPowCoeff_descFactorial m s
  rw [Finset.sum_congr rfl hinner, Polynomial.eval_eq_sum_range]

/-- Shifted falling-factorial polynomial `∏_{i < m} (X - C (a + i))` of degree `m`. -/
noncomputable def realFallPoly (a : ℝ) (m : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C (a + (i : ℝ)))

lemma realFallPoly_eval (a : ℝ) (m : ℕ) (x : ℝ) :
    (realFallPoly a m).eval x = ∏ i ∈ Finset.range m, (x - (a + (i : ℝ))) := by
  unfold realFallPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => by simp

lemma realFallPoly_natDegree_le (a : ℝ) (m : ℕ) : (realFallPoly a m).natDegree ≤ m := by
  induction m with
  | zero => simp [realFallPoly]
  | succ m ih =>
    unfold realFallPoly at ih ⊢
    rw [Finset.prod_range_succ]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X_sub_C]
    omega

/-- The exact Euler polynomial `P_{ℓ, j}(s)` of Eq. (5) for total degree `D`. -/
noncomputable def eulerPolyLG (D ℓ j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((2 : ℝ) ^ (ℓ + 2 * j)) *
    realFallPoly ((D - j : ℕ) : ℝ) j *
    realFallPoly (((D - ℓ - j : ℕ) : ℝ) - 1 / 2) (ℓ + j)

lemma eulerPolyLG_natDegree_le (D ℓ j : ℕ) : (eulerPolyLG D ℓ j).natDegree ≤ ℓ + 2 * j := by
  unfold eulerPolyLG
  have h1 : (Polynomial.C ((2 : ℝ) ^ (ℓ + 2 * j)) * realFallPoly ((D - j : ℕ) : ℝ) j).natDegree ≤ j := by
    have hm := Polynomial.natDegree_mul_le (p := Polynomial.C ((2 : ℝ) ^ (ℓ + 2 * j)))
      (q := realFallPoly ((D - j : ℕ) : ℝ) j)
    rw [Polynomial.natDegree_C, zero_add] at hm
    exact hm.trans (realFallPoly_natDegree_le _ _)
  have h2 := Polynomial.natDegree_mul_le
    (p := Polynomial.C ((2 : ℝ) ^ (ℓ + 2 * j)) * realFallPoly ((D - j : ℕ) : ℝ) j)
    (q := realFallPoly (((D - ℓ - j : ℕ) : ℝ) - 1 / 2) (ℓ + j))
  have h3 := realFallPoly_natDegree_le (((D - ℓ - j : ℕ) : ℝ) - 1 / 2) (ℓ + j)
  omega

lemma eulerPolyLG_zero_zero (D : ℕ) : eulerPolyLG D 0 0 = 1 := by
  simp [eulerPolyLG, realFallPoly]

/-- Universal scalar `C_D(s) = 4^D (∏_{r < D} (s - r)) (∏_{r < D} (s + 1/2 - r))` of Eq. (6). -/
noncomputable def scalarCD (D s : ℕ) : ℝ :=
  (4 : ℝ) ^ D * (∏ r ∈ Finset.range D, ((s : ℝ) - (r : ℝ))) *
    (∏ r ∈ Finset.range D, ((s : ℝ) + 1 / 2 - (r : ℝ)))

lemma eulerPolyLG_eval_zero_of_lt {D ℓ j s : ℕ} (hs1 : D - j ≤ s) (hs2 : s < D) :
    (eulerPolyLG D ℓ j).eval (s : ℝ) = 0 := by
  unfold eulerPolyLG
  rw [Polynomial.eval_mul, Polynomial.eval_mul, realFallPoly_eval]
  have hprod0 : ∏ i ∈ Finset.range j, ((s : ℝ) - (((D - j : ℕ) : ℝ) + (i : ℝ))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (show s - (D - j) < j by omega)) ?_
    have hnat : (D - j) + (s - (D - j)) = s := by omega
    have hreal : (((D - j : ℕ) : ℝ) + ((s - (D - j) : ℕ) : ℝ)) = (s : ℝ) := by exact_mod_cast hnat
    linarith
  rw [hprod0, mul_zero, zero_mul]

lemma eulerPolyLG_factor_identity {D ℓ j s : ℕ} (hle : ℓ + 2 * j ≤ D) (hs : D ≤ s) :
    let p := D - ℓ - j
    ((∏ r ∈ Finset.range p, ((2 * (s - r) * (2 * (s - r) + 1) : ℕ) : ℝ)) *
      ((2 : ℝ) ^ ℓ * ((s - p).descFactorial ℓ : ℝ))) * (eulerPolyLG D ℓ j).eval (s : ℝ) =
    scalarCD D s := by
  dsimp only
  set p := D - ℓ - j
  have hp_add : p + (ℓ + j) = D := by omega
  have hpl : p + ℓ = D - j := by omega
  have hlap_prod : (∏ r ∈ Finset.range p, ((2 * (s - r) * (2 * (s - r) + 1) : ℕ) : ℝ)) =
      (4 : ℝ) ^ p * (∏ r ∈ Finset.range p, ((s : ℝ) - (r : ℝ))) *
        (∏ r ∈ Finset.range p, ((s : ℝ) + 1 / 2 - (r : ℝ))) := by
    have hterm : ∀ r ∈ Finset.range p, ((2 * (s - r) * (2 * (s - r) + 1) : ℕ) : ℝ) =
        4 * ((s : ℝ) - (r : ℝ)) * ((s : ℝ) + 1 / 2 - (r : ℝ)) := by
      intro r hr
      have hrs : r ≤ s := by have := Finset.mem_range.mp hr; omega
      have hcast : ((s - r : ℕ) : ℝ) = (s : ℝ) - (r : ℝ) := Nat.cast_sub hrs
      push_cast [hcast]; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]
  have hdesc_prod : ((s - p).descFactorial ℓ : ℝ) =
      ∏ i ∈ Finset.range ℓ, ((s : ℝ) - ((p : ℝ) + (i : ℝ))) := by
    have hgen : ∀ (n m : ℕ), m ≤ n → (n.descFactorial m : ℝ) =
        ∏ i ∈ Finset.range m, ((n : ℝ) - (i : ℝ)) := by
      intro n m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hmn
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega),
          Nat.cast_sub (by omega), mul_comm]
    rw [hgen (s - p) ℓ (by omega)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.cast_sub (by omega)]; ring
  rw [hlap_prod, hdesc_prod]
  unfold eulerPolyLG scalarCD
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, realFallPoly_eval, realFallPoly_eval]
  -- Combine the three pieces of `∏_{r < D} (s - r)` and the two pieces of `∏_{r < D} (s + 1/2 - r)`
  have hcomb1 : (∏ r ∈ Finset.range p, ((s : ℝ) - (r : ℝ))) *
      (∏ i ∈ Finset.range ℓ, ((s : ℝ) - ((p : ℝ) + (i : ℝ)))) *
      (∏ i ∈ Finset.range j, ((s : ℝ) - (((D - j : ℕ) : ℝ) + (i : ℝ)))) =
      ∏ r ∈ Finset.range D, ((s : ℝ) - (r : ℝ)) := by
    have h1 : (∏ r ∈ Finset.range p, ((s : ℝ) - (r : ℝ))) *
        (∏ i ∈ Finset.range ℓ, ((s : ℝ) - ((p : ℝ) + (i : ℝ)))) =
        ∏ r ∈ Finset.range (D - j), ((s : ℝ) - (r : ℝ)) := by
      rw [← hpl, Finset.prod_range_add]
      congr 1; refine Finset.prod_congr rfl fun i _ => by push_cast; ring
    rw [h1]
    have hD : (D - j) + j = D := by omega
    conv_rhs => rw [← hD, Finset.prod_range_add]
    congr 1; refine Finset.prod_congr rfl fun i _ => by push_cast; ring
  have hcomb2 : (∏ r ∈ Finset.range p, ((s : ℝ) + 1 / 2 - (r : ℝ))) *
      (∏ i ∈ Finset.range (ℓ + j), ((s : ℝ) - (((p : ℝ) - 1 / 2) + (i : ℝ)))) =
      ∏ r ∈ Finset.range D, ((s : ℝ) + 1 / 2 - (r : ℝ)) := by
    conv_rhs => rw [← hp_add, Finset.prod_range_add]
    congr 1; refine Finset.prod_congr rfl fun i _ => by push_cast; ring
  have hpow2 : (4 : ℝ) ^ p * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (ℓ + 2 * j) = (4 : ℝ) ^ D := by
    have h4 : ∀ n : ℕ, (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := fun n => by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4 p, h4 D, ← pow_add, ← pow_add]
    congr 1; omega
  calc (4 : ℝ) ^ p * (∏ r ∈ Finset.range p, ((s : ℝ) - (r : ℝ))) *
          (∏ r ∈ Finset.range p, ((s : ℝ) + 1 / 2 - (r : ℝ))) *
        ((2 : ℝ) ^ ℓ * ∏ i ∈ Finset.range ℓ, ((s : ℝ) - ((p : ℝ) + (i : ℝ)))) *
        ((2 : ℝ) ^ (ℓ + 2 * j) *
          (∏ i ∈ Finset.range j, ((s : ℝ) - (((D - j : ℕ) : ℝ) + (i : ℝ)))) *
          (∏ i ∈ Finset.range (ℓ + j), ((s : ℝ) - (((p : ℝ) - 1 / 2) + (i : ℝ)))))
      = ((4 : ℝ) ^ p * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (ℓ + 2 * j)) *
        ((∏ r ∈ Finset.range p, ((s : ℝ) - (r : ℝ))) *
          (∏ i ∈ Finset.range ℓ, ((s : ℝ) - ((p : ℝ) + (i : ℝ)))) *
          (∏ i ∈ Finset.range j, ((s : ℝ) - (((D - j : ℕ) : ℝ) + (i : ℝ))))) *
        ((∏ r ∈ Finset.range p, ((s : ℝ) + 1 / 2 - (r : ℝ))) *
          (∏ i ∈ Finset.range (ℓ + j), ((s : ℝ) - (((p : ℝ) - 1 / 2) + (i : ℝ))))) := by ring
    _ = (4 : ℝ) ^ D * (∏ r ∈ Finset.range D, ((s : ℝ) - (r : ℝ))) *
        (∏ r ∈ Finset.range D, ((s : ℝ) + 1 / 2 - (r : ℝ))) := by
        rw [hpow2, hcomb1, hcomb2]

/-- Helper: `MvPolynomial.monomial α (1 : ℝ)` is homogeneous of degree `α.degree`. -/
lemma isHomogeneous_monomial_one (α : Fin 3 →₀ ℕ) :
    (MvPolynomial.monomial α (1 : ℝ)).IsHomogeneous α.degree := by
  intro d hd
  rw [MvPolynomial.coeff_monomial] at hd
  by_cases h : α = d
  · subst h
    rw [Finsupp.weight_apply, Finsupp.degree_apply]; simp [Finsupp.sum]
  · simp [h] at hd

/-- Chosen harmonic decomposition of each monomial `u^α = ∑_{2j ≤ |α|} Q^j · monHarm α j`. -/
noncomputable def monHarm (α : Fin 3 →₀ ℕ) : ℕ → MvPolynomial (Fin 3) ℝ :=
  Classical.choose (exists_harmonic_decomp_homogeneous α.degree (MvPolynomial.monomial α (1 : ℝ))
    (isHomogeneous_monomial_one α))

lemma monHarm_spec (α : Fin 3 →₀ ℕ) :
    (∀ j, (monHarm α j).IsHomogeneous (α.degree - 2 * j)) ∧
    (∀ j, laplacian3Poly (monHarm α j) = 0) ∧
    MvPolynomial.monomial α (1 : ℝ) = ∑ j ∈ Finset.range (α.degree / 2 + 1), Q3 ^ j * monHarm α j :=
  Classical.choose_spec (exists_harmonic_decomp_homogeneous α.degree (MvPolynomial.monomial α (1 : ℝ))
    (isHomogeneous_monomial_one α))

lemma monHarm_zero_zero : monHarm 0 0 = 1 := by
  have h := (monHarm_spec 0).2.2
  simp at h
  exact h.symm

/-- Taylor coefficient polynomial `gCoeff G α (v) = ((-1)^|α| / α!) ∂^α G (v)` satisfying
`eval v (gCoeff G α) = (reflectShift v G).coeff α`. -/
noncomputable def gCoeff (G : MvPolynomial (Fin 3) ℝ) (α : Fin 3 →₀ ℕ) :
    MvPolynomial (Fin 3) ℝ :=
  ((-1 : ℝ) ^ α.degree / (∏ i : Fin 3, ((α i).factorial : ℝ))) • pderiv3Multi α G

lemma gCoeff_zero (G : MvPolynomial (Fin 3) ℝ) : gCoeff G 0 = G := by
  simp [gCoeff, pderiv3Multi_zero]

lemma eval_gCoeff (G : MvPolynomial (Fin 3) ℝ) (α : Fin 3 →₀ ℕ) (v : Vec3) :
    MvPolynomial.eval (fun i => v i) (gCoeff G α) = (reflectShift v G).coeff α := by
  have hfac_ne : (∏ i : Fin 3, ((α i).factorial : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hconst : MvPolynomial.constantCoeff (pderiv3Multi α (reflectShift v G)) =
      (reflectShift v G).coeff α * ∏ i : Fin 3, ((α i).factorial : ℝ) := by
    conv_lhs => rw [MvPolynomial.as_sum (reflectShift v G)]
    rw [map_sum, map_sum]
    simp_rw [constantCoeff_pderiv3Multi_monomial]
    by_cases hmem : α ∈ (reflectShift v G).support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne; exact ite_eq_right (Ne.symm hne)
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hmem, zero_mul]
      intro β hβ
      exact ite_eq_right (by rintro rfl; exact hmem hβ)
  have href : pderiv3Multi α (reflectShift v G) =
      (-1 : ℝ) ^ α.degree • reflectShift v (pderiv3Multi α G) := by
    have hd := diffOp3_reflectShift_homogeneous (isHomogeneous_monomial_one α) v G
    simpa [diffOp3_monomial] using hd
  rw [href, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C,
    constantCoeff_reflectShift] at hconst
  unfold gCoeff
  rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  have h1 : (-1 : ℝ) ^ α.degree * MvPolynomial.eval (fun i => v i) (pderiv3Multi α G) =
      (reflectShift v G).coeff α * ∏ i : Fin 3, ((α i).factorial : ℝ) := hconst
  field_simp [hfac_ne]
  linarith

/-- Finite box of 3D multi-indices of total degree at most `D`. -/
noncomputable def degBox3 (D : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin 3 => Finset.range (D + 1)).image
    (fun f : Fin 3 → ℕ => Finsupp.equivFunOnFinite.symm f)).filter (fun α => α.degree ≤ D)

lemma support_reflectShift_subset_degBox3 (G : MvPolynomial (Fin 3) ℝ) (v : Vec3) :
    (reflectShift v G).support ⊆ degBox3 G.totalDegree := by
  intro α hα
  have hdeg_le : (reflectShift v G).totalDegree ≤ G.totalDegree := by
    refine totalDegree_aeval_le_of_deg_le_one _ (fun i => ?_) G
    rw [sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      (by rw [MvPolynomial.totalDegree_neg]; exact (MvPolynomial.totalDegree_X _).le))
  have hα_deg : α.degree ≤ G.totalDegree := by
    have h1 : α.degree ≤ (reflectShift v G).totalDegree :=
      Finset.le_sup (f := fun s => s.sum fun _ e => e) hα
    exact h1.trans hdeg_le
  refine Finset.mem_filter.mpr ⟨?_, hα_deg⟩
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun i => α i, fun i => ?_, by ext i; rfl⟩
  have hle : α i ≤ α.degree := by
    have hsum : α.degree = ∑ j : Fin 3, α j := by
      rw [Finsupp.degree_apply, ← Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)]; rfl
    rw [hsum]
    exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  dsimp only; omega

/-- Bridge from `MvPolynomial (Fin 3) ℝ` partial derivatives `pderiv3Multi` to `Fin 4 → ℝ`
spatial partial derivatives `coordIterDeriv 1/2/3`. -/
lemma coordIterDeriv_succ_eval_mvPoly3 (i : Fin 3) (m : ℕ) (P : MvPolynomial (Fin 3) ℝ) (c : Vec3)
    (x : Fin 4 → ℝ) :
    coordIterDeriv i.succ m (fun y : Fin 4 → ℝ => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) P) x =
      MvPolynomial.eval (fun j => (fromFin4 x).2 j - c j) (((pderiv3 i) ^ m) P) := by
  have hsm : ∀ (Q : MvPolynomial (Fin 3) ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 4 → ℝ => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add p₁ q₁ hp₁ hq₁ =>
      have : (fun y : Fin 4 → ℝ => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) (p₁ + q₁)) =
          fun y => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) p₁ +
            MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) q₁ := funext fun y => map_add _ _ _
      rw [this]; exact hp₁.add hq₁
    | mul_X p₁ k ih₁ =>
      have : (fun y : Fin 4 → ℝ => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) (p₁ * MvPolynomial.X k)) =
          fun y => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) p₁ * (y k.succ - c k) := by
        funext y; rw [map_mul, MvPolynomial.eval_X]; fin_cases k <;> rfl
      rw [this]; exact ih₁.mul ((contDiff_coord k.succ).sub contDiff_const)
  induction m generalizing P x with
  | zero => simp [coordIterDeriv_zero]
  | succ m ih =>
    rw [coordIterDeriv_succ i.succ m, pow_succ', Module.End.mul_apply]
    have hinner : coordIterDeriv i.succ m
        (fun y : Fin 4 → ℝ => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) P) =
        fun y => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) (((pderiv3 i) ^ m) P) :=
      funext (ih P)
    rw [hinner]
    set R := ((pderiv3 i) ^ m) P
    clear ih hinner
    induction R using MvPolynomial.induction_on with
    | C a =>
      have h1 : coordIterDeriv i.succ 1 (fun _ : Fin 4 → ℝ => a) x = 0 := by
        simp [coordIterDeriv]
      simpa [pderiv3] using h1
    | add p q hp hq =>
      have hrew : (fun y : Fin 4 → ℝ => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) (p + q)) =
          fun y => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) p +
            MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) q := funext fun y => map_add _ _ _
      rw [hrew, coordIterDeriv_one_add (hsm p) (hsm q), hp, hq]
      simp
    | mul_X p k ih =>
      have hrew : (fun y : Fin 4 → ℝ => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) (p * MvPolynomial.X k)) =
          fun y => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) p * (y k.succ - c k) := by
        funext y; rw [map_mul, MvPolynomial.eval_X]; fin_cases k <;> rfl
      rw [hrew, coordIterDeriv_one_mul (hsm p) ((contDiff_coord k.succ).sub contDiff_const), ih]
      have hX_deriv : coordIterDeriv i.succ 1 (fun y : Fin 4 → ℝ => y k.succ - c k) x =
          if k = i then 1 else 0 := by
        unfold coordIterDeriv; rw [iteratedDeriv_one]
        by_cases hki : k = i
        · subst hki
          simp only [Function.update_self, ↓reduceIte]
          simp
        · have hne : k.succ ≠ i.succ := fun h => hki (Fin.succ_injective _ h)
          simp only [Function.update_of_ne hne, ite_eq_right hki]
          exact deriv_const _ _
      have hX_val : x k.succ - c k = (fromFin4 x).2 k - c k := by fin_cases k <;> rfl
      rw [hX_deriv, hX_val]
      change _ = MvPolynomial.eval (fun j => (fromFin4 x).2 j - c j) (MvPolynomial.pderiv i (p * MvPolynomial.X k))
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul, MvPolynomial.eval_X]
      by_cases hki : k = i <;> simp [hki, pderiv3] <;> ring

lemma partialDeriv_prod_pow_mvPoly3 (β : Fin 4 → ℕ) (s : ℕ) (P : MvPolynomial (Fin 3) ℝ) (c : Vec3)
    (x : Fin 4 → ℝ) :
    partialDeriv β (fun y : Fin 4 → ℝ => y 0 ^ s * MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) P) x =
      iteratedDeriv (β 0) (fun t : ℝ => t ^ s) (x 0) *
        MvPolynomial.eval (fun j => (fromFin4 x).2 j - c j)
          (pderiv3Multi (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) P) := by
  -- Pull `y 0 ^ s` through coordinates 3, 2, 1 (where `y 0` is constant!), then pull spatial eval through coord 0!
  have hpull : ∀ (i : Fin 4) (hi : i ≠ 0) (n : ℕ) (g : (Fin 4 → ℝ) → ℝ),
      coordIterDeriv i n (fun y : Fin 4 → ℝ => y 0 ^ s * g y) =
      fun y => y 0 ^ s * coordIterDeriv i n g y := by
    intro i hi n g
    funext y
    unfold coordIterDeriv
    have hfun : (fun t : ℝ => Function.update y i t 0 ^ s * g (Function.update y i t)) =
        fun t => y 0 ^ s * g (Function.update y i t) := by
      funext t; rw [Function.update_of_ne hi.symm]
    rw [hfun, iteratedDeriv_const_mul_field]
  unfold partialDeriv
  rw [hpull 3 (by decide) (β 3), hpull 2 (by decide) (β 2), hpull 1 (by decide) (β 1)]
  have hsp : coordIterDeriv 1 (β 1) (coordIterDeriv 2 (β 2) (coordIterDeriv 3 (β 3)
      (fun y : Fin 4 → ℝ => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) P))) =
      fun y => MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j)
        (pderiv3Multi (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) P) := by
    funext y
    rw [show coordIterDeriv 3 (β 3) _ = fun z => MvPolynomial.eval (fun j => (fromFin4 z).2 j - c j)
          (((pderiv3 2) ^ (β 3)) P) from funext (coordIterDeriv_succ_eval_mvPoly3 2 (β 3) P c),
      show coordIterDeriv 2 (β 2) _ = fun z => MvPolynomial.eval (fun j => (fromFin4 z).2 j - c j)
          (((pderiv3 1) ^ (β 2)) (((pderiv3 2) ^ (β 3)) P)) from
        funext (coordIterDeriv_succ_eval_mvPoly3 1 (β 2) _ c)]
    change coordIterDeriv (Fin.succ 0) (β 1) _ y = _
    rw [coordIterDeriv_succ_eval_mvPoly3 0 (β 1) _ c]
    rfl
  rw [hsp]
  unfold coordIterDeriv
  set K := MvPolynomial.eval (fun j => (fromFin4 x).2 j - c j)
    (pderiv3Multi (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) P)
  have hfun0 : (fun t : ℝ => Function.update x 0 t 0 ^ s *
      MvPolynomial.eval (fun j => (fromFin4 (Function.update x 0 t)).2 j - c j)
        (pderiv3Multi (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) P)) =
      fun t => K * t ^ s := by
    funext t
    have hfrom : (fromFin4 (Function.update x 0 t)).2 = (fromFin4 x).2 := by
      ext j; fin_cases j <;> simp [fromFin4]
    rw [Function.update_self, hfrom, mul_comm]
  rw [hfun0, iteratedDeriv_const_mul_field, mul_comm]

/-- Explicit construction of the order-`2D` polynomial-coefficient annihilator `L_G` (Eq. (5)). -/
noncomputable def annihilatorLG (G : MvPolynomial (Fin 3) ℝ) :
    LinearPDO (2 * G.totalDegree) where
  coeff β x :=
    if ∑ i : Fin 4, β i ≤ 2 * G.totalDegree then
      ∑ α ∈ degBox3 G.totalDegree,
        ∑ j ∈ Finset.range (α.degree / 2 + 1),
          let ℓ := α.degree - 2 * j
          let p := G.totalDegree - ℓ - j
          eulerOpCoeff (eulerPolyLG G.totalDegree ℓ j) (β 0) * (x 0) ^ (β 0) *
            MvPolynomial.eval (fun i => (fromFin4 x).2 i) (gCoeff G α) *
            (monHarm α j * Q3 ^ p).coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ))
    else 0
  support_order β hβ x := by rw [ite_eq_right (by omega)]

lemma annihilatorLG_hasPolyCoeffs (G : MvPolynomial (Fin 3) ℝ) :
    (annihilatorLG G).HasPolyCoeffs := by
  intro β hβ
  have hle : ∑ i : Fin 4, β i ≤ 2 * G.totalDegree := (Finset.mem_filter.mp hβ).2
  -- Lift `MvPolynomial (Fin 3) ℝ` into `MvPolynomial (Fin 4) ℝ` via `X i ↦ X i.succ`
  let lift3 : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.X i.succ)
  have hlift_eval : ∀ (P : MvPolynomial (Fin 3) ℝ) (x : Fin 4 → ℝ),
      MvPolynomial.eval x (lift3 P) = MvPolynomial.eval (fun i => (fromFin4 x).2 i) P := by
    intro P x
    induction P using MvPolynomial.induction_on with
    | C a => simp [lift3]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i ih =>
      rw [map_mul, map_mul, map_mul, ih]
      simp only [lift3, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      fin_cases i <;> rfl
  refine ⟨∑ α ∈ degBox3 G.totalDegree, ∑ j ∈ Finset.range (α.degree / 2 + 1),
      MvPolynomial.C (eulerOpCoeff (eulerPolyLG G.totalDegree (α.degree - 2 * j) j) (β 0)) *
        MvPolynomial.X 0 ^ (β 0) * lift3 (gCoeff G α) *
        MvPolynomial.C ((monHarm α j * Q3 ^ (G.totalDegree - (α.degree - 2 * j) - j)).coeff
          (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ))), fun x => ?_⟩
  simp only [annihilatorLG, ite_eq_left hle, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, hlift_eval]

lemma annihilatorLG_coeff_top_pureV (G : MvPolynomial (Fin 3) ℝ) (x : Fin 4 → ℝ) :
    (annihilatorLG G).coeff ![0, 2 * G.totalDegree, 0, 0] x =
      MvPolynomial.eval (fun i => (fromFin4 x).2 i) G := by
  set D := G.totalDegree
  have hle : ∑ i : Fin 4, (![0, 2 * D, 0, 0] : Fin 4 → ℕ) i ≤ 2 * D := by
    simp [Fin.sum_univ_four]
  simp only [annihilatorLG, Matrix.cons_val_zero, pow_zero, mul_one]
  rw [ite_eq_left (by simpa [D] using hle)]
  set sTop : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => (![0, 2 * D, 0, 0] : Fin 4 → ℕ) i.succ)
  have hsTop_eq : sTop = Finsupp.single (0 : Fin 3) (2 * D) := by
    ext i; fin_cases i <;> simp [sTop]
  have h0_mem : (0 : Fin 3 →₀ ℕ) ∈ degBox3 D := by
    refine Finset.mem_filter.mpr ⟨?_, by simp⟩
    simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun _ => 0, fun _ => Nat.zero_lt_succ D, by ext i; simp⟩
  rw [Finset.sum_eq_single (0 : Fin 3 →₀ ℕ)]
  · have hdeg0 : (0 : Fin 3 →₀ ℕ).degree = 0 := map_zero Finsupp.degree
    simp only [hdeg0, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, mul_zero, eulerPolyLG_zero_zero, eulerOpCoeff_one, ↓reduceIte, one_mul,
      gCoeff_zero, monHarm_zero_zero]
    -- Coefficient of `X_0^{2D}` in `Q3 ^ D` is `1`!
    have hQcoeff : (Q3 ^ D).coeff sTop = 1 := by
      rw [hsTop_eq]
      let q : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, 0, 0] (Q3 ^ D)
      have hq : q = Polynomial.X ^ (2 * D) := by
        simp only [q, Q3, map_pow, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [zero_pow (by norm_num), add_zero, add_zero, ← pow_mul, mul_comm]
      have hq_c : q.coeff (2 * D) = 1 := by rw [hq, Polynomial.coeff_X_pow_self]
      have hq_eq : q.coeff (2 * D) = (Q3 ^ D).coeff (Finsupp.single (0 : Fin 3) (2 * D)) := by
        dsimp only [q]
        conv_lhs => rw [MvPolynomial.as_sum (Q3 ^ D), map_sum, Polynomial.finsetSum_coeff]
        have hterm : ∀ s ∈ (Q3 ^ D).support,
            ((MvPolynomial.aeval ![Polynomial.X, 0, 0])
              (MvPolynomial.monomial s ((Q3 ^ D).coeff s))).coeff (2 * D) =
            if s = Finsupp.single (0 : Fin 3) (2 * D) then (Q3 ^ D).coeff s else 0 := by
          intro s _
          rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          by_cases h1 : s 1 = 0
          · by_cases h2 : s 2 = 0
            · simp only [h1, h2, pow_zero, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              by_cases h0 : s 0 = 2 * D
              · have hs : s = Finsupp.single (0 : Fin 3) (2 * D) := by
                  ext i; fin_cases i <;> simp [h0, h1, h2]
                rw [ite_eq_left h0.symm, ite_eq_left hs, mul_one]
              · have hs : s ≠ Finsupp.single (0 : Fin 3) (2 * D) := by
                  intro h; exact h0 (by simpa using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) h)
                rw [ite_eq_right (Ne.symm h0), ite_eq_right hs, mul_zero]
            · have hs : s ≠ Finsupp.single (0 : Fin 3) (2 * D) := by
                intro h; exact h2 (by simpa using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) h)
              rw [zero_pow h2, mul_zero, mul_zero, Polynomial.coeff_zero, ite_eq_right hs]
          · have hs : s ≠ Finsupp.single (0 : Fin 3) (2 * D) := by
              intro h; exact h1 (by simpa using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h)
            rw [zero_pow h1, mul_zero, zero_mul, mul_zero, Polynomial.coeff_zero, ite_eq_right hs]
        rw [Finset.sum_congr rfl hterm]
        by_cases hmem : Finsupp.single (0 : Fin 3) (2 * D) ∈ (Q3 ^ D).support
        · rw [Finset.sum_eq_single (Finsupp.single (0 : Fin 3) (2 * D))]
          · simp
          · intro s _ hs; exact ite_eq_right hs
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero (fun s hs => ite_eq_right (by rintro rfl; exact hmem hs)),
            MvPolynomial.notMem_support_iff.mp hmem]
      rw [← hq_eq, hq_c]
    have hQcoeff' : (Q3 ^ G.totalDegree).coeff sTop = 1 := hQcoeff
    rw [hQcoeff', mul_one]
  · intro α hα hne
    refine Finset.sum_eq_zero fun j hj => ?_
    have hα_pos : 0 < α.degree := by
      by_contra h0
      apply hne
      have hdeg0 : α.degree = 0 := by omega
      ext i
      have hle_i : α i ≤ α.degree := by
        have hsum : α.degree = ∑ k : Fin 3, α k := by
          rw [Finsupp.degree_apply, ← Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)]; rfl
        rw [hsum]
        exact Finset.single_le_sum (f := fun k => α k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp; omega
    have hα_le : α.degree ≤ D := (Finset.mem_filter.mp hα).2
    have hj_le : 2 * j ≤ α.degree := by have := Finset.mem_range.mp hj; omega
    set ℓ := α.degree - 2 * j
    set p := D - ℓ - j
    -- `monHarm α j * Q3 ^ p` is homogeneous of degree `ℓ + 2 * p = 2 * D - α.degree < 2 * D = sTop.degree`!
    have hhom : (monHarm α j * Q3 ^ p).IsHomogeneous (ℓ + 2 * p) := by
      have h1 := (monHarm_spec α).1 j
      have h2 : (Q3 ^ p).IsHomogeneous (2 * p) := by
        simpa [mul_comm] using isHomogeneous_Q3.pow p
      exact h1.mul h2
    have hcoeff0 : (monHarm α j * Q3 ^ p).coeff sTop = 0 := by
      by_contra hc
      have hdeg := hhom hc
      have htop_deg : Finsupp.weight (1 : Fin 3 → ℕ) sTop = 2 * D := by
        rw [hsTop_eq, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
        simp
      rw [htop_deg] at hdeg
      omega
    rw [hcoeff0, mul_zero]
  · intro h; exact absurd h0_mem h

/-- Action of `L_G` on any monomial power `φ_c(λ, v)^s = (λ ‖v - c‖²)^s`:
vanishes identically for `0 ≤ s < D`, and equals `C_D(s) λ^s Q(v-c)^{s-D} G(c)` for `s ≥ D`! -/
lemma annihilatorLG_apply_phiC_pow (G : MvPolynomial (Fin 3) ℝ) (c : Vec3) (s : ℕ) (x : Fin 4 → ℝ) :
    (annihilatorLG G).apply (fun y => (y 0 * ‖(fromFin4 y).2 - c‖ ^ 2) ^ s) x =
      if G.totalDegree ≤ s then
        scalarCD G.totalDegree s * (x 0) ^ s * (‖(fromFin4 x).2 - c‖ ^ 2) ^ (s - G.totalDegree) *
          MvPolynomial.eval (fun i => c i) G
      else 0 := by
  set D := G.totalDegree
  have hrew : (fun y : Fin 4 → ℝ => (y 0 * ‖(fromFin4 y).2 - c‖ ^ 2) ^ s) =
      fun y => y 0 ^ s * MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) (Q3 ^ s) := by
    funext y
    rw [mul_pow, ← eval_Q3 ((fromFin4 y).2 - c), map_pow]
    rfl
  rw [hrew]
  unfold LinearPDO.apply
  -- Expand `annihilatorLG G`, substitute `partialDeriv_prod_pow_mvPoly3`, and swap sums over `β` and `(α, j)`!
  have hstep1 : ∑ β ∈ multiIndices (2 * D),
      (annihilatorLG G).coeff β x *
        partialDeriv β (fun y => y 0 ^ s * MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) (Q3 ^ s)) x =
      ∑ α ∈ degBox3 D, ∑ j ∈ Finset.range (α.degree / 2 + 1),
        MvPolynomial.eval (fun i => (fromFin4 x).2 i) (gCoeff G α) *
        (∑ β ∈ multiIndices (2 * D),
          (eulerOpCoeff (eulerPolyLG D (α.degree - 2 * j) j) (β 0) * (x 0) ^ (β 0) *
            iteratedDeriv (β 0) (fun t : ℝ => t ^ s) (x 0)) *
          ((monHarm α j * Q3 ^ (D - (α.degree - 2 * j) - j)).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) *
            MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i)
              (pderiv3Multi (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) (Q3 ^ s)))) := by
    have hterm : ∀ β ∈ multiIndices (2 * D),
        (annihilatorLG G).coeff β x *
          partialDeriv β (fun y => y 0 ^ s * MvPolynomial.eval (fun j => (fromFin4 y).2 j - c j) (Q3 ^ s)) x =
        ∑ α ∈ degBox3 D, ∑ j ∈ Finset.range (α.degree / 2 + 1),
          MvPolynomial.eval (fun i => (fromFin4 x).2 i) (gCoeff G α) *
          ((eulerOpCoeff (eulerPolyLG D (α.degree - 2 * j) j) (β 0) * (x 0) ^ (β 0) *
              iteratedDeriv (β 0) (fun t : ℝ => t ^ s) (x 0)) *
            ((monHarm α j * Q3 ^ (D - (α.degree - 2 * j) - j)).coeff
                (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) *
              MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i)
                (pderiv3Multi (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) (Q3 ^ s)))) := by
      intro β hβ
      have hle : ∑ i : Fin 4, β i ≤ 2 * G.totalDegree := (Finset.mem_filter.mp hβ).2
      rw [partialDeriv_prod_pow_mvPoly3]
      simp only [annihilatorLG, ite_eq_left hle, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hstep1]
  -- Evaluate the inner sum over `β ∈ multiIndices (2 * D)` for each `(α, j)`!
  have hinner : ∀ α ∈ degBox3 D, ∀ j ∈ Finset.range (α.degree / 2 + 1),
      (∑ β ∈ multiIndices (2 * D),
        (eulerOpCoeff (eulerPolyLG D (α.degree - 2 * j) j) (β 0) * (x 0) ^ (β 0) *
          iteratedDeriv (β 0) (fun t : ℝ => t ^ s) (x 0)) *
        ((monHarm α j * Q3 ^ (D - (α.degree - 2 * j) - j)).coeff
            (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) *
          MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i)
            (pderiv3Multi (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) (Q3 ^ s)))) =
      if D ≤ s then
        scalarCD D s * (x 0) ^ s * (‖(fromFin4 x).2 - c‖ ^ 2) ^ (s - D + j) *
          MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (monHarm α j)
      else 0 := by
    intro α hα j hj
    have hα_le : α.degree ≤ D := (Finset.mem_filter.mp hα).2
    have hj_le : 2 * j ≤ α.degree := by have := Finset.mem_range.mp hj; omega
    set ℓ := α.degree - 2 * j
    set p := D - ℓ - j
    set R := monHarm α j * Q3 ^ p
    have hR_hom : R.IsHomogeneous (ℓ + 2 * p) :=
      ((monHarm_spec α).1 j).mul (by simpa [mul_comm] using isHomogeneous_Q3.pow p)
    have hdeg_sum : (ℓ + 2 * j) + (ℓ + 2 * p) = 2 * D := by omega
    -- Factor the `β` sum into `(r ∈ range (ℓ + 2*j + 1)) × (γ ∈ R.support)`!
    let prodBox : Finset (ℕ × (Fin 3 →₀ ℕ)) := Finset.range (ℓ + 2 * j + 1) ×ˢ R.support
    let embed : ℕ × (Fin 3 →₀ ℕ) → (Fin 4 → ℕ) :=
      fun q => Fin.cons (α := fun _ => ℕ) q.1 (fun i : Fin 3 => q.2 i)
    have hembed_inj : Function.Injective embed := by
      intro a b hab
      apply Prod.ext
      · have := congr_fun hab 0; simpa [embed] using this
      · ext i; have := congr_fun hab i.succ; simpa [embed] using this
    have hembed_mem : ∀ q ∈ prodBox, embed q ∈ multiIndices (2 * D) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have hr : q.1 ≤ ℓ + 2 * j := by have := Finset.mem_range.mp hq1; omega
      have hγ_deg : ∑ i : Fin 3, q.2 i = ℓ + 2 * p := by
        have hw := hR_hom (MvPolynomial.mem_support_iff.mp hq2)
        simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hw
      have htot : ∑ i : Fin 4, embed q i ≤ 2 * D := by
        rw [Fin.sum_univ_succ]
        change q.1 + ∑ i : Fin 3, q.2 i ≤ 2 * D
        omega
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, htot⟩
      have hle_i : embed q i ≤ ∑ k : Fin 4, embed q k :=
        Finset.single_le_sum (f := fun k => embed q k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hfactor : (∑ β ∈ multiIndices (2 * D),
        (eulerOpCoeff (eulerPolyLG D ℓ j) (β 0) * (x 0) ^ (β 0) *
          iteratedDeriv (β 0) (fun t : ℝ => t ^ s) (x 0)) *
        (R.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) *
          MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i)
            (pderiv3Multi (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) (Q3 ^ s)))) =
        (∑ r ∈ Finset.range (ℓ + 2 * j + 1),
          eulerOpCoeff (eulerPolyLG D ℓ j) r * (x 0) ^ r *
            iteratedDeriv r (fun t : ℝ => t ^ s) (x 0)) *
        (∑ γ ∈ R.support, R.coeff γ *
          MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (pderiv3Multi γ (Q3 ^ s))) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let term : (Fin 4 → ℕ) → ℝ := fun β =>
        (eulerOpCoeff (eulerPolyLG D ℓ j) (β 0) * (x 0) ^ (β 0) *
          iteratedDeriv (β 0) (fun t : ℝ => t ^ s) (x 0)) *
        (R.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) *
          MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i)
            (pderiv3Multi (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)) (Q3 ^ s)))
      have himg : ∑ q ∈ prodBox,
          (eulerOpCoeff (eulerPolyLG D ℓ j) q.1 * (x 0) ^ q.1 *
            iteratedDeriv q.1 (fun t : ℝ => t ^ s) (x 0)) *
          (R.coeff q.2 * MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (pderiv3Multi q.2 (Q3 ^ s))) =
          ∑ β ∈ prodBox.image embed, term β := by
        rw [Finset.sum_image (fun a _ b _ h => hembed_inj h)]
        refine Finset.sum_congr rfl fun q _ => ?_
        have h0 : embed q 0 = q.1 := rfl
        have hs : Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => embed q i.succ) = q.2 := by
          ext i; rfl
        simp only [term, h0, hs]
      change ∑ β ∈ multiIndices (2 * D), term β = _
      rw [himg]
      symm
      refine Finset.sum_subset (Finset.image_subset_iff.mpr hembed_mem) fun β _ hnot => ?_
      by_cases hr : ℓ + 2 * j < β 0
      · have hgt : (eulerPolyLG D ℓ j).natDegree < β 0 :=
          lt_of_le_of_lt (eulerPolyLG_natDegree_le D ℓ j) hr
        simp only [term, eulerOpCoeff_eq_zero_of_gt _ hgt, zero_mul]
      · push Not at hr
        set γ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => β i.succ)
        by_cases hγ : γ ∈ R.support
        · exfalso
          apply hnot
          refine Finset.mem_image.mpr ⟨(β 0, γ),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hγ⟩, ?_⟩
          ext i; cases i using Fin.cases with
          | zero => rfl
          | succ i => rfl
        · have hγ0 : R.coeff (Finsupp.equivFunOnFinite.symm fun i => β i.succ) = 0 :=
            MvPolynomial.notMem_support_iff.mp hγ
          simp only [term, hγ0, zero_mul, mul_zero]
    rw [hfactor]
    -- Evaluate the 1D Euler sum and the 3D harmonic-Laplacian sum!
    rw [sum_eulerOpCoeff_pow_deriv (eulerPolyLG D ℓ j) (eulerPolyLG_natDegree_le D ℓ j) s (x 0)]
    have hsp_eval : (∑ γ ∈ R.support, R.coeff γ *
        MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (pderiv3Multi γ (Q3 ^ s))) =
        MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (diffOp3 R (Q3 ^ s)) := by
      unfold diffOp3
      rw [LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [LinearMap.smul_apply, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
    rw [hsp_eval]
    have hdiffR : diffOp3 R (Q3 ^ s) = diffOp3 (monHarm α j) ((laplacian3Poly ^ p) (Q3 ^ s)) := by
      have hQpow : diffOp3 (Q3 ^ p) = laplacian3Poly ^ p := by
        induction p with
        | zero =>
          rw [pow_zero, pow_zero, show (1 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 1 from rfl,
            diffOp3_C, one_smul]; rfl
        | succ k ih => rw [pow_succ', diffOp3_mul, diffOp3_Q3, ih, pow_succ']; rfl
      rw [show R = monHarm α j * Q3 ^ p from rfl, diffOp3_mul, LinearMap.comp_apply, hQpow]
    rw [hdiffR, diffOp3_harmonic_laplacian_Q3_pow p s ℓ (monHarm α j)
      ((monHarm_spec α).1 j) ((monHarm_spec α).2.1 j)]
    by_cases hsD : D ≤ s
    · rw [ite_eq_left hsD, ite_eq_left (show p + ℓ ≤ s by omega)]
      simp only [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
        map_pow]
      have hQeval : MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) Q3 =
          ‖(fromFin4 x).2 - c‖ ^ 2 := eval_Q3 ((fromFin4 x).2 - c)
      rw [hQeval, show s - p - ℓ = s - D + j by omega]
      have hfac := eulerPolyLG_factor_identity (D := D) (ℓ := ℓ) (j := j) (s := s) (by omega) hsD
      dsimp only at hfac
      calc (eulerPolyLG D ℓ j).eval (s : ℝ) * x 0 ^ s *
            ((∏ r ∈ Finset.range p, ((2 * (s - r) * (2 * (s - r) + 1) : ℕ) : ℝ)) *
              ((2 : ℝ) ^ ℓ * ((s - p).descFactorial ℓ : ℝ)) *
              ((‖(fromFin4 x).2 - c‖ ^ 2) ^ (s - D + j) *
                MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (monHarm α j)))
          = (((∏ r ∈ Finset.range p, ((2 * (s - r) * (2 * (s - r) + 1) : ℕ) : ℝ)) *
              ((2 : ℝ) ^ ℓ * ((s - p).descFactorial ℓ : ℝ))) *
              (eulerPolyLG D ℓ j).eval (s : ℝ)) *
            x 0 ^ s * (‖(fromFin4 x).2 - c‖ ^ 2) ^ (s - D + j) *
            MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (monHarm α j) := by ring
        _ = scalarCD D s * x 0 ^ s * (‖(fromFin4 x).2 - c‖ ^ 2) ^ (s - D + j) *
            MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (monHarm α j) := by rw [hfac]
    · rw [ite_eq_right hsD]
      by_cases hspl : p + ℓ ≤ s
      · rw [ite_eq_left hspl,
          eulerPolyLG_eval_zero_of_lt (D := D) (ℓ := ℓ) (j := j) (s := s) (by omega) (by omega)]
        simp
      · rw [ite_eq_right hspl, map_zero, mul_zero]
  -- Assemble over `(α, j)`!
  by_cases hsD : D ≤ s
  · rw [ite_eq_left hsD]
    have hsum_all : ∑ α ∈ degBox3 D, ∑ j ∈ Finset.range (α.degree / 2 + 1),
        MvPolynomial.eval (fun i => (fromFin4 x).2 i) (gCoeff G α) *
        (if D ≤ s then scalarCD D s * x 0 ^ s * (‖(fromFin4 x).2 - c‖ ^ 2) ^ (s - D + j) *
          MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (monHarm α j) else 0) =
        scalarCD D s * x 0 ^ s * (‖(fromFin4 x).2 - c‖ ^ 2) ^ (s - D) *
        MvPolynomial.eval (fun i => c i) G := by
      simp_rw [ite_eq_left hsD]
      have hpull : ∀ α ∈ degBox3 D, ∑ j ∈ Finset.range (α.degree / 2 + 1),
          MvPolynomial.eval (fun i => (fromFin4 x).2 i) (gCoeff G α) *
          (scalarCD D s * x 0 ^ s * (‖(fromFin4 x).2 - c‖ ^ 2) ^ (s - D + j) *
            MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (monHarm α j)) =
          scalarCD D s * x 0 ^ s * (‖(fromFin4 x).2 - c‖ ^ 2) ^ (s - D) *
          ((reflectShift (fromFin4 x).2 G).coeff α *
            MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (MvPolynomial.monomial α 1)) := by
        intro α _
        rw [eval_gCoeff, (monHarm_spec α).2.2, map_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hQev : MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) Q3 =
            ‖(fromFin4 x).2 - c‖ ^ 2 := eval_Q3 ((fromFin4 x).2 - c)
        rw [map_mul, map_pow, hQev, pow_add]
        ring
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
      congr 1
      have hG_rec : MvPolynomial.eval (fun i => c i) G =
          MvPolynomial.eval (fun i => (fromFin4 x).2 i - c i) (reflectShift (fromFin4 x).2 G) := by
        have h1 := eval_reflectShift (fromFin4 x).2 ((fromFin4 x).2 - c) G
        simpa [sub_sub_cancel] using h1.symm
      rw [hG_rec]
      conv_rhs => rw [MvPolynomial.as_sum (reflectShift (fromFin4 x).2 G), map_sum]
      refine (Finset.sum_subset (support_reflectShift_subset_degBox3 G (fromFin4 x).2)
        (fun α _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul])).symm.trans ?_
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [show MvPolynomial.monomial α ((reflectShift (fromFin4 x).2 G).coeff α) =
          (reflectShift (fromFin4 x).2 G).coeff α • MvPolynomial.monomial α 1 by
        simp [MvPolynomial.smul_monomial],
        Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
    rw [Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun j hj => by rw [hinner α hα j hj]]
    exact hsum_all
  · rw [ite_eq_right hsD]
    refine Finset.sum_eq_zero fun α hα => Finset.sum_eq_zero fun j hj => ?_
    rw [hinner α hα j hj, ite_eq_right hsD, mul_zero]

/-- `L_G` annihilates `h(λ ‖v - c‖²)` for every smooth `h ∈ C^∞(ℝ)` whenever `G(c) = 0`. -/
lemma annihilatorLG_apply_comp_eq_zero (G : MvPolynomial (Fin 3) ℝ) (c : Vec3)
    (hGc : MvPolynomial.eval (fun i => c i) G = 0)
    (h : ℝ → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Fin 4 → ℝ) :
    (annihilatorLG G).apply (fun y => h (y 0 * ‖(fromFin4 y).2 - c‖ ^ 2)) x = 0 := by
  set D := G.totalDegree
  let φ : (Fin 4 → ℝ) → ℝ := fun y => y 0 * ‖(fromFin4 y).2 - c‖ ^ 2
  set t0 : ℝ := φ x
  -- Degree-`2D` Taylor polynomial of `h` at `t0`
  let T : ℝ → ℝ := fun t =>
    ∑ m ∈ Finset.range (2 * D + 1), (iteratedDeriv m h t0 / (m.factorial : ℝ)) * (t - t0) ^ m
  have hT_sm : ContDiff ℝ (⊤ : ℕ∞) T :=
    ContDiff.sum fun m _ => contDiff_const.mul ((contDiff_id.sub contDiff_const).pow m)
  let g : ℝ → ℝ := fun t => h t - T t
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := hh.sub hT_sm
  have hg_van : ∀ m ≤ 2 * D, iteratedDeriv m g t0 = 0 := by
    intro m hm
    have hT_deriv : iteratedDeriv m T t0 = iteratedDeriv m h t0 := by
      have hterm : ∀ k ∈ Finset.range (2 * D + 1),
          iteratedDeriv m (fun t => (iteratedDeriv k h t0 / (k.factorial : ℝ)) * (t - t0) ^ k) t0 =
          if m = k then iteratedDeriv k h t0 else 0 := by
        intro k _
        have hrew : (fun t => (iteratedDeriv k h t0 / (k.factorial : ℝ)) * (t - t0) ^ k) =
            fun t => iteratedDeriv k h t0 * ((t - t0) ^ k / (k.factorial : ℝ)) := by
          funext t; ring
        rw [hrew, iteratedDeriv_const_mul_field, iteratedDeriv_sub_pow_div_factorial]
        split_ifs <;> ring
      have hsum_deriv : iteratedDeriv m T t0 =
          ∑ k ∈ Finset.range (2 * D + 1),
            iteratedDeriv m (fun t => (iteratedDeriv k h t0 / (k.factorial : ℝ)) * (t - t0) ^ k) t0 := by
        -- Prove iteratedDeriv distributes over finite sum of smooth functions
        have hgen : ∀ (r : ℕ) (s : Finset ℕ) (F : ℕ → ℝ → ℝ),
            (∀ k ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F k)) →
            iteratedDeriv r (fun t => ∑ k ∈ s, F k t) = fun t => ∑ k ∈ s, iteratedDeriv r (F k) t := by
          intro r
          induction r with
          | zero => intro s F _; funext t; simp
          | succ r ihr =>
            intro s F hF
            funext t
            rw [iteratedDeriv_succ, ihr s F hF]
            have hdiff : ∀ k ∈ s, DifferentiableAt ℝ (iteratedDeriv r (F k)) t := fun k hk =>
              (contDiff_iteratedDeriv_top (hF k hk) r).differentiable (by decide) t
            rw [deriv_fun_sum hdiff]
            refine Finset.sum_congr rfl fun k _ => by rw [← iteratedDeriv_succ]
        exact congr_fun (hgen m (Finset.range (2 * D + 1)) _
          fun k _ => contDiff_const.mul ((contDiff_id.sub contDiff_const).pow k)) t0
      rw [hsum_deriv, Finset.sum_congr rfl hterm, Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; exact ite_eq_right (Ne.symm hkm)
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hsub : iteratedDeriv m g t0 = iteratedDeriv m h t0 - iteratedDeriv m T t0 := by
      have hgen : ∀ (r : ℕ) (u v : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) v →
          iteratedDeriv r (fun t => u t - v t) = fun t => iteratedDeriv r u t - iteratedDeriv r v t := by
        intro r
        induction r with
        | zero => intro u v _ _; funext t; simp
        | succ r ihr =>
          intro u v hu hv
          funext t
          rw [iteratedDeriv_succ, ihr u v hu hv,
            deriv_fun_sub ((contDiff_iteratedDeriv_top hu r).differentiable (by decide) t)
              ((contDiff_iteratedDeriv_top hv r).differentiable (by decide) t)]
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact congr_fun (hgen m h T hh hT_sm) t0
    rw [hsub, hT_deriv, sub_self]
  -- Split `h ∘ φ = T ∘ φ + g ∘ φ`: `L_G (g ∘ φ) x = 0` by Taylor vanishing, `L_G (T ∘ φ) x = 0` by linearity + monomials!
  have hLg : (annihilatorLG G).apply (fun y => g (φ y)) x = 0 := by
    unfold LinearPDO.apply
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hle : ∑ i : Fin 4, β i ≤ 2 * D := (Finset.mem_filter.mp hβ).2
    rw [partialDeriv_comp_eq_zero_of_iteratedDeriv_zero (contDiff_phiC c) hg_sm hg_van hle, mul_zero]
  have hLT : (annihilatorLG G).apply (fun y => T (φ y)) x = 0 := by
    -- Express `T` as a polynomial in `t`, i.e., linear combination of `t^s`
    let P_T : Polynomial ℝ :=
      ∑ m ∈ Finset.range (2 * D + 1),
        Polynomial.C (iteratedDeriv m h t0 / (m.factorial : ℝ)) * (Polynomial.X - Polynomial.C t0) ^ m
    have hT_eq : ∀ t : ℝ, T t = ∑ s ∈ Finset.range (P_T.natDegree + 1), P_T.coeff s * t ^ s := by
      intro t
      have h1 : P_T.eval t = T t := by
        simp [P_T, T, Polynomial.eval_finsetSum]
      rw [← h1, Polynomial.eval_eq_sum_range]
    have hrew : (fun y => T (φ y)) = fun y => ∑ s ∈ Finset.range (P_T.natDegree + 1), P_T.coeff s * (φ y) ^ s :=
      funext fun y => hT_eq (φ y)
    rw [hrew]
    unfold LinearPDO.apply
    have hterm : ∀ β ∈ multiIndices (2 * D),
        (annihilatorLG G).coeff β x *
          partialDeriv β (fun y => ∑ s ∈ Finset.range (P_T.natDegree + 1), P_T.coeff s * (φ y) ^ s) x =
        ∑ s ∈ Finset.range (P_T.natDegree + 1),
          P_T.coeff s * ((annihilatorLG G).coeff β x * partialDeriv β (fun y => (φ y) ^ s) x) := by
      intro β _
      rw [partialDeriv_finsetSum _ (fun s _ => contDiff_const.mul ((contDiff_phiC c).pow s)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [partialDeriv_const_mul ((contDiff_phiC c).pow s)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Finset.mul_sum]
    have hmono := annihilatorLG_apply_phiC_pow G c s x
    rw [hGc, mul_zero, ite_self] at hmono
    change P_T.coeff s * (annihilatorLG G).apply (fun y => (φ y) ^ s) x = 0
    rw [hmono, mul_zero]
  have hsplit : (fun y => h (φ y)) = fun y => T (φ y) + g (φ y) := by
    funext y; dsimp only [g]; ring
  change (annihilatorLG G).apply (fun y => h (φ y)) x = 0
  rw [hsplit]
  have hadd : (annihilatorLG G).apply (fun y => T (φ y) + g (φ y)) x =
      (annihilatorLG G).apply (fun y => T (φ y)) x + (annihilatorLG G).apply (fun y => g (φ y)) x := by
    unfold LinearPDO.apply
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hTφ : ContDiff ℝ (⊤ : ℕ∞) (fun y => T (φ y)) := hT_sm.comp (contDiff_phiC c)
    have hgφ : ContDiff ℝ (⊤ : ℕ∞) (fun y => g (φ y)) := hg_sm.comp (contDiff_phiC c)
    rw [partialDeriv_add hTφ hgφ, mul_add]
  rw [hadd, hLT, hLg, add_zero]

/-- Smooth 4D bump function `χ` supported in `Metric.closedBall x₀ r` equal to `1` on a neighborhood of `x₀`. -/
lemma exists_smooth_bump_4d (x₀ : Fin 4 → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ φ : (Fin 4 → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Metric.closedBall x₀ r ∧
      φ =ᶠ[nhds x₀] (fun _ => 1) := by
  let b : ∀ i : Fin 4, ContDiffBump (x₀ i) := fun i => ⟨r / 2, r, by positivity, by linarith⟩
  let φ : (Fin 4 → ℝ) → ℝ := fun x => ∏ i : Fin 4, b i (x i)
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · have hφ_eq : φ = fun x => ((b 0 (x 0) * b 1 (x 1)) * b 2 (x 2)) * b 3 (x 3) := by
      funext x; simp [φ, Fin.prod_univ_four]
    rw [hφ_eq]
    exact ((((b 0).contDiff.comp (contDiff_coord 0)).mul
      ((b 1).contDiff.comp (contDiff_coord 1))).mul
      ((b 2).contDiff.comp (contDiff_coord 2))).mul
      ((b 3).contDiff.comp (contDiff_coord 3))
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
    intro i
    by_contra hgt
    push Not at hgt
    have hi0 : b i (x i) = 0 := by
      have hnot : x i ∉ tsupport (b i) := by
        rw [(b i).tsupport_eq, Metric.mem_closedBall]; exact not_le.mpr hgt
      exact image_eq_zero_of_notMem_tsupport hnot
    have hφ0 : φ x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi0
    exact hx hφ0
  · refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
    intro i
    by_contra hgt
    push Not at hgt
    have hi0 : b i (x i) = 0 := by
      have hnot : x i ∉ tsupport (b i) := by
        rw [(b i).tsupport_eq, Metric.mem_closedBall]; exact not_le.mpr hgt
      exact image_eq_zero_of_notMem_tsupport hnot
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hi0)
  · filter_upwards [Metric.ball_mem_nhds x₀ (show 0 < r / 2 by positivity)] with x hx
    rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)] at hx
    refine Finset.prod_eq_one fun i _ => ?_
    exact (b i).one_of_mem_closedBall (Metric.mem_closedBall.mpr (hx i).le)

/-- Helper: `partialDeriv α (a * (· 1 - x₀ 1)^N)` at `x₀` vanishes for `α ≠ ![0, N, 0, 0]` (`|α| ≤ N`)
and equals `a(x₀) * N!` for `α = ![0, N, 0, 0]`. -/
lemma partialDeriv_mul_pow_coord1 {N : ℕ} {a : (Fin 4 → ℝ) → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (x₀ : Fin 4 → ℝ) {α : Fin 4 → ℕ} (hα : ∑ i : Fin 4, α i ≤ N) :
    partialDeriv α (fun y => a y * (y 1 - x₀ 1) ^ N) x₀ =
      if α = ![0, N, 0, 0] then a x₀ * (N.factorial : ℝ) else 0 := by
  -- Pull `(y 1 - x₀ 1)^N` through coordinates `3, 2, 0` (where `y 1` is constant!)
  have hpull_ne : ∀ (i : Fin 4) (hi : i ≠ 1) (n : ℕ) (g : (Fin 4 → ℝ) → ℝ),
      coordIterDeriv i n (fun y : Fin 4 → ℝ => g y * (y 1 - x₀ 1) ^ N) =
      fun y => coordIterDeriv i n g y * (y 1 - x₀ 1) ^ N := by
    intro i hi n g
    funext y
    unfold coordIterDeriv
    have hfun : (fun t : ℝ => g (Function.update y i t) * (Function.update y i t 1 - x₀ 1) ^ N) =
        fun t => (y 1 - x₀ 1) ^ N * g (Function.update y i t) := by
      funext t; rw [Function.update_of_ne hi.symm, mul_comm]
    rw [hfun, iteratedDeriv_const_mul_field, mul_comm]
  unfold partialDeriv
  rw [hpull_ne 3 (by decide) (α 3), hpull_ne 2 (by decide) (α 2)]
  set g : (Fin 4 → ℝ) → ℝ := coordIterDeriv 2 (α 2) (coordIterDeriv 3 (α 3) a)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_coordIterDeriv (contDiff_coordIterDeriv ha)
  -- Commute coord 0 past coord 1? Even easier: `coordIterDeriv 1 (α 1) (g * (y 1 - x₀ 1)^N)`
  -- is `∑_{k ≤ α 1} C(α 1, k) * ∂_1^{α 1 - k} g * (N)_k * (y 1 - x₀ 1)^{N - k}`!
  have hleib : ∀ (m : ℕ) (u : (Fin 4 → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) u →
      coordIterDeriv 1 m (fun y => u y * (y 1 - x₀ 1) ^ N) =
      fun y => ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℕ) : ℝ) * (N.descFactorial k : ℝ) *
          coordIterDeriv 1 (m - k) u y * (y 1 - x₀ 1) ^ (N - k) := by
    intro m
    induction m with
    | zero => intro u _; funext y; simp [coordIterDeriv_zero]
    | succ m ih =>
      intro u hu
      funext y
      rw [coordIterDeriv_succ, ih u hu]
      -- Differentiate each summand in coordinate 1!
      have hterm_sm : ∀ k ∈ Finset.range (m + 1), ContDiff ℝ (⊤ : ℕ∞)
          (fun z : Fin 4 → ℝ => ((m.choose k : ℕ) : ℝ) * (N.descFactorial k : ℝ) *
            coordIterDeriv 1 (m - k) u z * (z 1 - x₀ 1) ^ (N - k)) := fun k _ =>
        ((contDiff_const.mul (contDiff_coordIterDeriv hu)).mul
          (((contDiff_coord 1).sub contDiff_const).pow (N - k)))
      have hderiv_sum : ∀ (s : Finset ℕ) (F : ℕ → (Fin 4 → ℝ) → ℝ),
          (∀ k ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F k)) →
          coordIterDeriv 1 1 (fun z => ∑ k ∈ s, F k z) y =
            ∑ k ∈ s, coordIterDeriv 1 1 (F k) y := by
        intro s F hF
        induction s using Finset.induction_on with
        | empty => simp [coordIterDeriv]
        | insert a s ha ihs =>
          simp only [Finset.sum_insert ha]
          rw [coordIterDeriv_one_add (hF a (Finset.mem_insert_self a s))
              (ContDiff.sum fun k hk => hF k (Finset.mem_insert_of_mem hk)),
            ihs fun k hk => hF k (Finset.mem_insert_of_mem hk)]
      rw [hderiv_sum _ _ hterm_sm]
      have hstep : ∀ k ∈ Finset.range (m + 1),
          coordIterDeriv 1 1 (fun z : Fin 4 → ℝ =>
            ((m.choose k : ℕ) : ℝ) * (N.descFactorial k : ℝ) *
              coordIterDeriv 1 (m - k) u z * (z 1 - x₀ 1) ^ (N - k)) y =
          ((m.choose k : ℕ) : ℝ) * (N.descFactorial k : ℝ) *
            coordIterDeriv 1 (m + 1 - k) u y * (y 1 - x₀ 1) ^ (N - k) +
          ((m.choose k : ℕ) : ℝ) * (N.descFactorial (k + 1) : ℝ) *
            coordIterDeriv 1 (m - k) u y * (y 1 - x₀ 1) ^ (N - (k + 1)) := by
        intro k hk
        have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
        rw [coordIterDeriv_one_mul (contDiff_const.mul (contDiff_coordIterDeriv hu))
          (((contDiff_coord 1).sub contDiff_const).pow (N - k)),
          coordIterDeriv_one_const_mul (contDiff_coordIterDeriv hu),
          ← coordIterDeriv_succ, show m - k + 1 = m + 1 - k by omega]
        have hpow_d : coordIterDeriv 1 1 (fun z : Fin 4 → ℝ => (z 1 - x₀ 1) ^ (N - k)) y =
            ((N - k : ℕ) : ℝ) * (y 1 - x₀ 1) ^ (N - (k + 1)) := by
          unfold coordIterDeriv; rw [iteratedDeriv_one]
          have hfun : (fun t : ℝ => (Function.update y 1 t 1 - x₀ 1) ^ (N - k)) =
              fun t => (t - x₀ 1) ^ (N - k) := funext fun t => by simp
          rw [hfun]
          simp [show N - k - 1 = N - (k + 1) by omega]
        rw [hpow_d, Nat.descFactorial_succ]
        push_cast; ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      -- Combine using Pascal's identity `(m+1).choose (k+1) = m.choose k + m.choose (k+1)`!
      rw [Finset.sum_range_succ' (fun k => (((m + 1).choose k : ℕ) : ℝ) *
          (N.descFactorial k : ℝ) * coordIterDeriv 1 (m + 1 - k) u y * (y 1 - x₀ 1) ^ (N - k)) (m + 1)]
      conv_lhs =>
        arg 1
        rw [Finset.sum_range_succ' (fun k => ((m.choose k : ℕ) : ℝ) *
          (N.descFactorial k : ℝ) * coordIterDeriv 1 (m + 1 - k) u y * (y 1 - x₀ 1) ^ (N - k)) m]
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ (fun k => ((m.choose k : ℕ) : ℝ) *
          (N.descFactorial (k + 1) : ℝ) * coordIterDeriv 1 (m - k) u y * (y 1 - x₀ 1) ^ (N - (k + 1))) m]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.descFactorial_zero,
        Nat.cast_one, one_mul, Nat.sub_zero]
      -- Match the middle `k ∈ range m` sum using `Nat.choose_succ_succ`
      have hmid : (∑ k ∈ Finset.range m,
            ((m.choose (k + 1) : ℕ) : ℝ) * (N.descFactorial (k + 1) : ℝ) *
              coordIterDeriv 1 (m + 1 - (k + 1)) u y * (y 1 - x₀ 1) ^ (N - (k + 1))) +
          (∑ k ∈ Finset.range m,
            ((m.choose k : ℕ) : ℝ) * (N.descFactorial (k + 1) : ℝ) *
              coordIterDeriv 1 (m - k) u y * (y 1 - x₀ 1) ^ (N - (k + 1))) =
          ∑ k ∈ Finset.range m,
            (((m + 1).choose (k + 1) : ℕ) : ℝ) * (N.descFactorial (k + 1) : ℝ) *
              coordIterDeriv 1 (m + 1 - (k + 1)) u y * (y 1 - x₀ 1) ^ (N - (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
        push_cast; ring
      rw [Finset.sum_range_succ (fun k => (((m + 1).choose (k + 1) : ℕ) : ℝ) *
        (N.descFactorial (k + 1) : ℝ) * coordIterDeriv 1 (m + 1 - (k + 1)) u y *
        (y 1 - x₀ 1) ^ (N - (k + 1))) m]
      simp only [Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul]
      linarith
  rw [hleib (α 1) g hg]
  -- Apply `coordIterDeriv 0 (α 0)` to the finite sum, pulling out `(y 1 - x₀ 1)^(N - k)`!
  have hsum0 : ∀ (s : Finset ℕ) (F : ℕ → (Fin 4 → ℝ) → ℝ),
      (∀ k ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F k)) →
      coordIterDeriv 0 (α 0) (fun y => ∑ k ∈ s, F k y) x₀ =
        ∑ k ∈ s, coordIterDeriv 0 (α 0) (F k) x₀ := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simp [coordIterDeriv]
    | insert a s ha ihs =>
      simp only [Finset.sum_insert ha]
      rw [coordIterDeriv_add (hF a (Finset.mem_insert_self a s))
          (ContDiff.sum fun k hk => hF k (Finset.mem_insert_of_mem hk))]
      dsimp only
      rw [ihs fun k hk => hF k (Finset.mem_insert_of_mem hk)]
  rw [hsum0 _ _ fun k _ => ((contDiff_const.mul (contDiff_coordIterDeriv hg)).mul
    (((contDiff_coord 1).sub contDiff_const).pow (N - k)))]
  have hterm0 : ∀ k ∈ Finset.range (α 1 + 1),
      coordIterDeriv 0 (α 0) (fun y : Fin 4 → ℝ =>
        ((α 1).choose k : ℝ) * (N.descFactorial k : ℝ) *
          coordIterDeriv 1 (α 1 - k) g y * (y 1 - x₀ 1) ^ (N - k)) x₀ =
      if k = N then
        ((α 1).choose N : ℝ) * (N.factorial : ℝ) * coordIterDeriv 0 (α 0) (coordIterDeriv 1 (α 1 - N) g) x₀
      else 0 := by
    intro k hk
    have hkN : k ≤ N := by
      have h1 : k ≤ α 1 := by have := Finset.mem_range.mp hk; omega
      have h2 : α 1 ≤ ∑ i : Fin 4, α i :=
        Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
      omega
    have hpull0 : coordIterDeriv 0 (α 0) (fun y : Fin 4 → ℝ =>
        ((α 1).choose k : ℝ) * (N.descFactorial k : ℝ) *
          coordIterDeriv 1 (α 1 - k) g y * (y 1 - x₀ 1) ^ (N - k)) x₀ =
        coordIterDeriv 0 (α 0) (fun y : Fin 4 → ℝ =>
          ((α 1).choose k : ℝ) * (N.descFactorial k : ℝ) * coordIterDeriv 1 (α 1 - k) g y) x₀ *
          (x₀ 1 - x₀ 1) ^ (N - k) := by
      change iteratedDeriv (α 0) (fun t : ℝ => ((α 1).choose k : ℝ) * (N.descFactorial k : ℝ) *
          coordIterDeriv 1 (α 1 - k) g (Function.update x₀ 0 t) *
          (Function.update x₀ 0 t 1 - x₀ 1) ^ (N - k)) (x₀ 0) =
        iteratedDeriv (α 0) (fun t : ℝ => ((α 1).choose k : ℝ) * (N.descFactorial k : ℝ) *
          coordIterDeriv 1 (α 1 - k) g (Function.update x₀ 0 t)) (x₀ 0) *
          (x₀ 1 - x₀ 1) ^ (N - k)
      have hfun : (fun t : ℝ => ((α 1).choose k : ℝ) * (N.descFactorial k : ℝ) *
          coordIterDeriv 1 (α 1 - k) g (Function.update x₀ 0 t) *
          (Function.update x₀ 0 t 1 - x₀ 1) ^ (N - k)) =
          fun t => (x₀ 1 - x₀ 1) ^ (N - k) * (((α 1).choose k : ℝ) * (N.descFactorial k : ℝ) *
            coordIterDeriv 1 (α 1 - k) g (Function.update x₀ 0 t)) := by
        funext t; rw [Function.update_of_ne (by decide)]; ring
      rw [hfun, iteratedDeriv_const_mul_field, mul_comm]
    rw [hpull0, sub_self]
    by_cases heq : k = N
    · subst heq
      rw [ite_eq_left rfl, Nat.sub_self, pow_zero, mul_one,
        coordIterDeriv_const_mul (contDiff_coordIterDeriv hg), Nat.descFactorial_self]
    · rw [ite_eq_right heq, zero_pow (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm0]
  by_cases hαeq : α = ![0, N, 0, 0]
  · subst hαeq
    rw [ite_eq_left rfl, Finset.sum_eq_single N]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul,
        coordIterDeriv_zero, ↓reduceIte, g]
      ring
    · intro k _ hkN; exact ite_eq_right hkN
    · intro h; exact absurd (Finset.mem_range.mpr (by simp)) h
  · rw [ite_eq_right hαeq]
    have hα1_lt : α 1 < N := by
      by_contra hge
      push Not at hge
      have hsum4 : ∑ i : Fin 4, α i = α 0 + α 1 + α 2 + α 3 := by simp [Fin.sum_univ_four]
      apply hαeq
      ext i; fin_cases i <;> simp <;> omega
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkN : k ≠ N := by have := Finset.mem_range.mp hk; omega
    exact ite_eq_right hkN

/-- Part (1) of Theorem 3: complete constructive order-`2D` annihilator `L_G`. -/
lemma thm3_part1_annihilator (lamMin lamMax V : ℝ) (S : Set Vec3) (G : MvPolynomial (Fin 3) ℝ)
    (B : Set (Fin 4 → ℝ))
    (hlamMin : 0 < lamMin) (_hlam : lamMin < lamMax) (_hV : 0 < V)
    (hGne : G ≠ 0) (hD1 : 1 ≤ G.totalDegree) (hGS : VanishesOnSet G S)
    (hBopen : IsOpen B) (hBne : B.Nonempty)
    (hBsub : ∀ x ∈ B, lamMin < x 0 ∧ x 0 < lamMax ∧ ‖(fromFin4 x).2‖ < V) :
    ∃ L_G : LinearPDO (2 * G.totalDegree),
      L_G.HasPolyCoeffs ∧
      L_G.HasExactOrderOn B ∧
      (∀ (h : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ c ∈ S, ∀ x ∈ B,
        L_G.apply (fun y => h (y 0 * ‖(fromFin4 y).2 - c‖ ^ 2)) x = 0) ∧
      (∀ χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ B →
        (∫ x, L_G.formalAdjoint χ x = 0) ∧
        (∀ c ∈ S, ∀ E : ℝ, 0 < E →
          ∫ x, recoilKernel E (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * L_G.formalAdjoint χ x = 0)) ∧
      (∀ n : ℕ, ∃ χs : Fin n → (Fin 4 → ℝ) → ℝ,
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (χs i) ∧ HasCompactSupport (χs i) ∧ tsupport (χs i) ⊆ B) ∧
        LinearIndependent ℝ (fun i => L_G.formalAdjoint (χs i))) := by
  set D := G.totalDegree
  let L_G : LinearPDO (2 * D) := annihilatorLG G
  have hpoly : L_G.HasPolyCoeffs := annihilatorLG_hasPolyCoeffs G
  have hLsm : ∀ α ∈ multiIndices (2 * D), ContDiff ℝ (⊤ : ℕ∞) (L_G.coeff α) := by
    intro α hα
    obtain ⟨p, hp⟩ := hpoly α hα
    have heq : L_G.coeff α = fun x => MvPolynomial.eval x p := funext hp
    rw [heq]
    exact contDiff_mvPoly_eval p
  -- Open nonempty subset `Bnz := {x ∈ B | G(v) ≠ 0}`
  let Gcont : (Fin 4 → ℝ) → ℝ := fun x => MvPolynomial.eval (fun i => (fromFin4 x).2 i) G
  have hGcont : Continuous Gcont := by
    have hcoord : Continuous (fun x : Fin 4 → ℝ => fun i : Fin 3 => (fromFin4 x).2 i) :=
      continuous_pi fun i => by
        fin_cases i <;> exact continuous_apply _
    exact (MvPolynomial.continuous_eval (p := G)).comp hcoord
  let Bnz : Set (Fin 4 → ℝ) := { x ∈ B | Gcont x ≠ 0 }
  have hBnz_open : IsOpen Bnz := hBopen.inter (isOpen_ne.preimage hGcont)
  have hBnz_ne : Bnz.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨y₀, hy₀⟩ := hBne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hBopen y₀ hy₀
    apply hGne
    apply mvPoly_eq_zero_of_vanishes_on_box
      (fun i : Fin 3 => y₀ i.succ - ε / 2) (fun i : Fin 3 => y₀ i.succ + ε / 2)
      (fun i => by linarith)
    intro w hw
    let x : Fin 4 → ℝ := Fin.cons (α := fun _ => ℝ) (y₀ 0) w
    have hxB : x ∈ B := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro j
      fin_cases j
      · simp [x, hε]
      · have h0 : w 0 ∈ Set.Ioo (y₀ 1 - ε / 2) (y₀ 1 + ε / 2) := hw 0
        rw [Real.dist_eq, abs_lt]; change _ < w 0 - y₀ 1 ∧ w 0 - y₀ 1 < _
        exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · have h1 : w 1 ∈ Set.Ioo (y₀ 2 - ε / 2) (y₀ 2 + ε / 2) := hw 1
        rw [Real.dist_eq, abs_lt]; change _ < w 1 - y₀ 2 ∧ w 1 - y₀ 2 < _
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · have h2 : w 2 ∈ Set.Ioo (y₀ 3 - ε / 2) (y₀ 3 + ε / 2) := hw 2
        rw [Real.dist_eq, abs_lt]; change _ < w 2 - y₀ 3 ∧ w 2 - y₀ 3 < _
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have hnot : x ∉ Bnz := by simp [hemp]
    have h0 : Gcont x = 0 := by
      by_contra hne; exact hnot ⟨hxB, hne⟩
    have hcoord : (fun i : Fin 3 => (fromFin4 x).2 i) = w := by ext i; fin_cases i <;> rfl
    simpa [Gcont, hcoord] using h0
  refine ⟨L_G, hpoly, ?_, ?_, ?_, ?_⟩
  · -- Exact order `2 * D` on `B`
    obtain ⟨x₀, hx₀B, hGx₀⟩ := hBnz_ne
    refine ⟨![0, 2 * D, 0, 0], ?_, by simp [Fin.sum_univ_four], x₀, hx₀B, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_,
        by simp [Fin.sum_univ_four]⟩
      fin_cases i <;> simp
    · rw [annihilatorLG_coeff_top_pureV]; exact hGx₀
  · -- Annihilation of `h(φ_c)` on `B` for `c ∈ S`
    intro h hh c hc x _
    exact annihilatorLG_apply_comp_eq_zero G c (hGS c hc) h hh x
  · -- Formal adjoint integral identities (`∫ L_G* χ = 0` and `∫ K(E, φ_c) L_G* χ = 0`)
    intro χ hχ hχ_supp hχ_sub
    have hτ_sm : ContDiff ℝ (⊤ : ℕ∞) (L_G.formalAdjoint χ) :=
      ContDiff.sum fun α hα => contDiff_const.mul (contDiff_partialDeriv ((hLsm α hα).mul hχ))
    have hτ_supp : HasCompactSupport (L_G.formalAdjoint χ) := by
      have htsub : tsupport (L_G.formalAdjoint χ) ⊆ tsupport χ := by
        refine closure_minimal ?_ (isClosed_tsupport _)
        intro x hx
        by_contra hnot
        have hzero : χ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hsum0 : L_G.formalAdjoint χ x = 0 := by
          unfold LinearPDO.formalAdjoint
          refine Finset.sum_eq_zero fun α _ => ?_
          have hmul0 : (fun y => L_G.coeff α y * χ y) =ᶠ[nhds x] 0 := by
            filter_upwards [hzero] with y hy; simp [hy]
          rw [partialDeriv_congr_eventuallyEq hmul0]
          have hz : partialDeriv α (0 : (Fin 4 → ℝ) → ℝ) x = 0 := by
            have : ∀ (i : Fin 4) (n : ℕ), coordIterDeriv i n (0 : (Fin 4 → ℝ) → ℝ) = 0 := fun i n => by
              funext y; simp [coordIterDeriv]
            simp [partialDeriv, this]
          rw [hz, mul_zero]
        exact hx hsum0
      exact hχ_supp.of_isClosed_subset (isClosed_tsupport _) htsub
    constructor
    · -- `∫ L_G* χ = 0`
      have h1 : ∫ x, (1 : ℝ) * L_G.formalAdjoint χ x = ∫ x, L_G.apply (fun _ => 1) x * χ x :=
        integral_mul_formalAdjoint L_G hLsm contDiff_const hχ hχ_supp
      have hL1 : ∀ x, L_G.apply (fun _ => 1) x = 0 := by
        intro x
        have h0 := annihilatorLG_apply_phiC_pow G 0 0 x
        rw [ite_eq_right (by omega)] at h0
        simpa using h0
      simp only [one_mul, hL1, zero_mul, integral_zero] at h1
      exact h1
    · -- `∫ K(E, φ_c) · L_G* χ = 0` via positive/negative part pushforwards + `measure_eq_of_moments_eq_Icc`!
      intro c hc E hE
      let τ : (Fin 4 → ℝ) → ℝ := L_G.formalAdjoint χ
      let φ : (Fin 4 → ℝ) → ℝ := fun x => x 0 * ‖(fromFin4 x).2 - c‖ ^ 2
      have hφ_cont : Continuous φ := (contDiff_phiC c).continuous
      -- Boundedness of `φ` on `tsupport χ ⊆ B`
      have hφ_nonneg : ∀ x ∈ tsupport χ, 0 ≤ φ x := by
        intro x hx
        have hlam0 : 0 < x 0 := hlamMin.trans (hBsub x (hχ_sub hx)).1
        exact mul_nonneg hlam0.le (sq_nonneg _)
      obtain ⟨Mφ, hMφ⟩ := hχ_supp.exists_bound_of_continuousOn hφ_cont.continuousOn
      set M : ℝ := max Mφ 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      -- Positive and negative parts of `τ`
      let τp : (Fin 4 → ℝ) → ℝ := fun x => max (τ x) 0
      let τm : (Fin 4 → ℝ) → ℝ := fun x => max (-τ x) 0
      have hτp_cont : Continuous τp := hτ_sm.continuous.max continuous_const
      have hτm_cont : Continuous τm := hτ_sm.continuous.neg.max continuous_const
      have hτp_supp : HasCompactSupport τp :=
        hτ_supp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
          simp only [Function.mem_support, τp] at hx
          refine subset_tsupport τ ?_
          intro h0; simp [h0] at hx) (isClosed_tsupport _))
      have hτm_supp : HasCompactSupport τm :=
        hτ_supp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
          simp only [Function.mem_support, τm] at hx
          refine subset_tsupport τ ?_
          intro h0; simp [h0] at hx) (isClosed_tsupport _))
      have hτp_int : Integrable τp volume := hτp_cont.integrable_of_hasCompactSupport hτp_supp
      have hτm_int : Integrable τm volume := hτm_cont.integrable_of_hasCompactSupport hτm_supp
      let μp : Measure (Fin 4 → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (τp x))
      let μm : Measure (Fin 4 → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (τm x))
      have hμp_fin : IsFiniteMeasure μp := ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => le_max_right _ _)).mp hτp_int.hasFiniteIntegral⟩
      have hμm_fin : IsFiniteMeasure μm := ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => le_max_right _ _)).mp hτm_int.hasFiniteIntegral⟩
      -- Shift `φ` by `+ 1` so pushforward lives on `[1, M + 1] ⊂ (0, ∞)`!
      let ψ : (Fin 4 → ℝ) → ℝ := fun x => φ x + 1
      have hψ_meas : Measurable ψ := (hφ_cont.add continuous_const).measurable
      let νp : Measure ℝ := μp.map ψ
      let νm : Measure ℝ := μm.map ψ
      have : IsFiniteMeasure νp := Measure.isFiniteMeasure_map μp ψ
      have : IsFiniteMeasure νm := Measure.isFiniteMeasure_map μm ψ
      have hν_supp : ∀ (μ : Measure (Fin 4 → ℝ)) (f : (Fin 4 → ℝ) → ℝ),
          Measurable f →
          μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) →
          (∀ x, x ∉ tsupport χ → f x = 0) →
          (μ.map ψ) (Set.Icc (1 : ℝ) (M + 1))ᶜ = 0 := by
        intro μ f hf_meas hμ hf0
        rw [Measure.map_apply hψ_meas measurableSet_Icc.compl, hμ,
          withDensity_apply _ (hψ_meas measurableSet_Icc.compl)]
        refine (setLIntegral_eq_zero_iff (hψ_meas measurableSet_Icc.compl) hf_meas.ennreal_ofReal).mpr ?_
        filter_upwards with x hx
        by_cases hmem : x ∈ tsupport χ
        · exfalso
          apply hx
          have hnn : 0 ≤ φ x := hφ_nonneg x hmem
          have hle : φ x ≤ M := (le_abs_self _).trans ((hMφ x hmem).trans (le_max_left _ _))
          exact ⟨by linarith, by linarith⟩
        · simp [hf0 x hmem]
      have hτ_out : ∀ x, x ∉ tsupport χ → τ x = 0 := by
        intro x hx
        have hzero : χ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        unfold τ LinearPDO.formalAdjoint
        refine Finset.sum_eq_zero fun α _ => ?_
        have hmul0 : (fun y => L_G.coeff α y * χ y) =ᶠ[nhds x] 0 := by
          filter_upwards [hzero] with y hy; simp [hy]
        rw [partialDeriv_congr_eventuallyEq hmul0]
        have hz : partialDeriv α (0 : (Fin 4 → ℝ) → ℝ) x = 0 := by
          have : ∀ (i : Fin 4) (n : ℕ), coordIterDeriv i n (0 : (Fin 4 → ℝ) → ℝ) = 0 := fun i n => by
            funext y; simp [coordIterDeriv]
          simp [partialDeriv, this]
        rw [hz, mul_zero]
      have hνp_supp : νp (Set.Icc (1 : ℝ) (M + 1))ᶜ = 0 :=
        hν_supp μp τp hτp_cont.measurable rfl fun x hx => by simp [τp, hτ_out x hx]
      have hνm_supp : νm (Set.Icc (1 : ℝ) (M + 1))ᶜ = 0 :=
        hν_supp μm τm hτm_cont.measurable rfl fun x hx => by simp [τm, hτ_out x hx]
      -- Equal moments `∫ t^k dνp = ∫ t^k dνm` for all `k ≥ 1`!
      have hν_eq : νp = νm := by
        refine measure_eq_of_moments_eq_Icc zero_lt_one (by linarith) hνp_supp hνm_supp fun k _ => ?_
        rw [integral_map (f := fun t : ℝ => t ^ k) hψ_meas.aemeasurable (continuous_pow k).aestronglyMeasurable,
          integral_map (f := fun t : ℝ => t ^ k) hψ_meas.aemeasurable (continuous_pow k).aestronglyMeasurable]
        have hwd_p : ∫ x, ψ x ^ k ∂μp = ∫ x, ψ x ^ k * τp x := by
          rw [integral_withDensity_eq_integral_toReal_smul hτp_cont.measurable.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul, mul_comm]
        have hwd_m : ∫ x, ψ x ^ k ∂μm = ∫ x, ψ x ^ k * τm x := by
          rw [integral_withDensity_eq_integral_toReal_smul hτm_cont.measurable.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul, mul_comm]
        rw [hwd_p, hwd_m]
        have hint_p : Integrable (fun x => ψ x ^ k * τp x) volume :=
          (((hφ_cont.add continuous_const).pow k).mul hτp_cont).integrable_of_hasCompactSupport
            hτp_supp.mul_left
        have hint_m : Integrable (fun x => ψ x ^ k * τm x) volume :=
          (((hφ_cont.add continuous_const).pow k).mul hτm_cont).integrable_of_hasCompactSupport
            hτm_supp.mul_left
        apply sub_eq_zero.mp
        rw [← integral_sub hint_p hint_m]
        have hdiff : (fun x => ψ x ^ k * τp x - ψ x ^ k * τm x) = fun x => ψ x ^ k * τ x := by
          funext x
          have hpm : τp x - τm x = τ x := by
            dsimp only [τp, τm]
            rcases le_total 0 (τ x) with h | h <;> simp [h]
          rw [← mul_sub, hpm]
        rw [hdiff]
        have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y => (φ y + 1) ^ k) :=
          ((contDiff_phiC c).add contDiff_const).pow k
        rw [integral_mul_formalAdjoint L_G hLsm hsm hχ hχ_supp]
        have hzero : ∀ x, L_G.apply (fun y => (φ y + 1) ^ k) x = 0 := fun x =>
          annihilatorLG_apply_comp_eq_zero G c (hGS c hc) (fun t => (t + 1) ^ k)
            ((contDiff_id.add contDiff_const).pow k) x
        simp [hzero]
      -- Pushforward equality `νp = νm` immediately gives `∫ K(E, φ x) · τ x = 0`!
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
      have hK_bound : ∀ q : ℝ, ‖K_shift q‖ ≤ (Real.sqrt E)⁻¹ := by
        intro q
        unfold K_shift recoilKernel
        split_ifs with hcond
        · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          exact inv_anti₀ (Real.sqrt_pos.mpr hE) (Real.sqrt_le_sqrt hcond.2.2)
        · simp [inv_nonneg, Real.sqrt_nonneg]
      have hInt_p : Integrable (fun x => recoilKernel E (φ x) * τp x) volume := by
        have hmeas : AEStronglyMeasurable (fun x => recoilKernel E (φ x) * τp x) volume :=
          ((hK_meas.comp hψ_meas).aestronglyMeasurable.mul hτp_cont.aestronglyMeasurable).congr
            (ae_of_all _ fun x => by simp [K_shift, ψ])
        refine Integrable.mono' (hτp_int.const_mul (Real.sqrt E)⁻¹) hmeas (ae_of_all _ fun x => ?_)
        rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
        have h1 : ‖recoilKernel E (φ x)‖ ≤ (Real.sqrt E)⁻¹ := by
          simpa [K_shift, ψ] using hK_bound (ψ x)
        exact mul_le_mul_of_nonneg_right h1 (le_max_right _ _)
      have hInt_m : Integrable (fun x => recoilKernel E (φ x) * τm x) volume := by
        have hmeas : AEStronglyMeasurable (fun x => recoilKernel E (φ x) * τm x) volume :=
          ((hK_meas.comp hψ_meas).aestronglyMeasurable.mul hτm_cont.aestronglyMeasurable).congr
            (ae_of_all _ fun x => by simp [K_shift, ψ])
        refine Integrable.mono' (hτm_int.const_mul (Real.sqrt E)⁻¹) hmeas (ae_of_all _ fun x => ?_)
        rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
        have h1 : ‖recoilKernel E (φ x)‖ ≤ (Real.sqrt E)⁻¹ := by
          simpa [K_shift, ψ] using hK_bound (ψ x)
        exact mul_le_mul_of_nonneg_right h1 (le_max_right _ _)
      have hdiff_K : (fun x => recoilKernel E (φ x) * τ x) =
          fun x => recoilKernel E (φ x) * τp x - recoilKernel E (φ x) * τm x := by
        funext x
        have hpm : τp x - τm x = τ x := by
          dsimp only [τp, τm]
          rcases le_total 0 (τ x) with h | h <;> simp [h]
        rw [← mul_sub, hpm]
      change ∫ x, recoilKernel E (φ x) * τ x = 0
      rw [hdiff_K, integral_sub hInt_p hInt_m]
      apply sub_eq_zero.mpr
      have hmap_p : ∫ x, recoilKernel E (φ x) * τp x = ∫ q, K_shift q ∂νp := by
        rw [integral_map hψ_meas.aemeasurable hK_meas.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul hτp_cont.measurable.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul, mul_comm]
        simp [K_shift, ψ, τp]
      have hmap_m : ∫ x, recoilKernel E (φ x) * τm x = ∫ q, K_shift q ∂νm := by
        rw [integral_map hψ_meas.aemeasurable hK_meas.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul hτm_cont.measurable.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul, mul_comm]
        simp [K_shift, ψ, τm]
      rw [hmap_p, hmap_m, hν_eq]
  · -- Infinite-dimensionality: `n` disjoint bump functions in `Bnz` with `L_G* (χ_i) x_i ≠ 0`!
    intro n
    obtain ⟨x₀, hx₀⟩ := hBnz_ne
    obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hBnz_open x₀ hx₀
    -- Place `n` points `pts i` along coordinate 0 inside `Metric.ball x₀ R`
    let step : ℝ := R / (4 * (n + 1 : ℝ))
    have hstep_pos : 0 < step := by positivity
    let pts : Fin n → (Fin 4 → ℝ) := fun i => Function.update x₀ 0 (x₀ 0 + (i.1 : ℝ) * (2 * step))
    have hpts_ball : ∀ i : Fin n, Metric.closedBall (pts i) (step / 2) ⊆ Bnz := by
      intro i y hy
      apply hballR
      rw [Metric.mem_ball, dist_pi_lt_iff hR]
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)] at hy
      intro k
      have hyk := hy k
      by_cases hk : k = 0
      · subst hk
        have hpts0 : pts i 0 = x₀ 0 + (i.1 : ℝ) * (2 * step) := by simp [pts]
        rw [Real.dist_eq, hpts0] at hyk
        rw [Real.dist_eq]
        have hi_lt : (i.1 : ℝ) < (n + 1 : ℝ) := by exact_mod_cast (Nat.lt_succ_of_lt i.2)
        have hbound : (i.1 : ℝ) * (2 * step) + step / 2 < R := by
          have h1 : (i.1 : ℝ) * (2 * step) < (n + 1 : ℝ) * (2 * step) :=
            mul_lt_mul_of_pos_right hi_lt (by positivity)
          have h2 : (n + 1 : ℝ) * (2 * step) = R / 2 := by
            dsimp only [step]; field_simp; ring
          have h3 : step / 2 < R / 2 := by
            dsimp only [step]
            have h4 : (1 : ℝ) < 4 * (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have : R / (4 * (n + 1 : ℝ)) < R := div_lt_self hR h4
            linarith
          linarith
        have htri := abs_sub_le (y 0) (x₀ 0 + (i.1 : ℝ) * (2 * step)) (x₀ 0)
        have hdist2 : |(x₀ 0 + (i.1 : ℝ) * (2 * step)) - x₀ 0| = (i.1 : ℝ) * (2 * step) := by
          rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
        linarith
      · have hptsk : pts i k = x₀ k := Function.update_of_ne hk _ _
        rw [hptsk] at hyk
        have : step / 2 < R := by
          dsimp only [step]
          have h4 : (1 : ℝ) < 4 * (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have : R / (4 * (n + 1 : ℝ)) < R := div_lt_self hR h4
          linarith
        linarith
    have hdisj : ∀ i j : Fin n, i ≠ j → pts j ∉ Metric.closedBall (pts i) (step / 2) := by
      intro i j hij hmem
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)] at hmem
      have h0 := hmem 0
      simp only [pts, Function.update_self, Real.dist_eq] at h0
      have hdiff : |(x₀ 0 + (j.1 : ℝ) * (2 * step)) - (x₀ 0 + (i.1 : ℝ) * (2 * step))| =
          |(j.1 : ℝ) - (i.1 : ℝ)| * (2 * step) := by
        rw [show (x₀ 0 + (j.1 : ℝ) * (2 * step)) - (x₀ 0 + (i.1 : ℝ) * (2 * step)) =
            ((j.1 : ℝ) - (i.1 : ℝ)) * (2 * step) by ring, abs_mul,
          abs_of_pos (show (0 : ℝ) < 2 * step by positivity)]
      rw [hdiff] at h0
      have hge1 : 1 ≤ |(j.1 : ℝ) - (i.1 : ℝ)| := by
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_neg (by linarith)]; linarith
      nlinarith
    -- Build `χ_i(y) = bump_i(y) * (y 1 - pts i 1)^(2*D)`
    choose bumps hb_sm hb_cs hb_supp hb_one using fun i : Fin n =>
      exists_smooth_bump_4d (pts i) (show 0 < step / 2 by positivity)
    let χs : Fin n → (Fin 4 → ℝ) → ℝ := fun i y => bumps i y * (y 1 - pts i 1) ^ (2 * D)
    refine ⟨χs, fun i => ?_, ?_⟩
    · refine ⟨(hb_sm i).mul (((contDiff_coord 1).sub contDiff_const).pow (2 * D)),
        (hb_cs i).mul_right, ?_⟩
      exact (tsupport_mul_subset_left.trans (hb_supp i)).trans
        ((hpts_ball i).trans fun x hx => hx.1)
    · -- Linear independence from `L_G* (χs i) (pts i) ≠ 0` and `L_G* (χs i) (pts j) = 0` (`j ≠ i`)!
      have hdiag : ∀ i : Fin n, L_G.formalAdjoint (χs i) (pts i) ≠ 0 := by
        intro i
        have hval : L_G.formalAdjoint (χs i) (pts i) = Gcont (pts i) * ((2 * D).factorial : ℝ) := by
          unfold LinearPDO.formalAdjoint
          have hterm : ∀ α ∈ multiIndices (2 * D),
              ((-1 : ℝ) ^ ∑ k : Fin 4, α k) * partialDeriv α (fun y => L_G.coeff α y * χs i y) (pts i) =
              if α = ![0, 2 * D, 0, 0] then Gcont (pts i) * ((2 * D).factorial : ℝ) else 0 := by
            intro α hα
            have hle : ∑ k : Fin 4, α k ≤ 2 * D := (Finset.mem_filter.mp hα).2
            have hloc : (fun y => L_G.coeff α y * χs i y) =ᶠ[nhds (pts i)]
                (fun y => L_G.coeff α y * (y 1 - pts i 1) ^ (2 * D)) := by
              filter_upwards [hb_one i] with y hy
              simp [χs, hy]
            rw [partialDeriv_congr_eventuallyEq hloc,
              partialDeriv_mul_pow_coord1 (hLsm α hα) (pts i) hle]
            by_cases heq : α = ![0, 2 * D, 0, 0]
            · subst heq
              rw [ite_eq_left rfl, ite_eq_left rfl, annihilatorLG_coeff_top_pureV]
              have hsign : (-1 : ℝ) ^ (∑ k : Fin 4, (![0, 2 * D, 0, 0] : Fin 4 → ℕ) k) = 1 := by
                simp [Fin.sum_univ_four, pow_mul]
              rw [hsign, one_mul]
            · rw [ite_eq_right heq, ite_eq_right heq, mul_zero]
          rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single ![0, 2 * D, 0, 0]]
          · simp
          · intro α _ hne; exact ite_eq_right hne
          · intro h
            exfalso; apply h
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr ?_,
              by simp [Fin.sum_univ_four]⟩
            fin_cases k <;> simp
        rw [hval]
        have hGne_i : Gcont (pts i) ≠ 0 := (hpts_ball i (Metric.mem_closedBall_self (by positivity))).2
        exact mul_ne_zero hGne_i (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hoff : ∀ i j : Fin n, i ≠ j → L_G.formalAdjoint (χs i) (pts j) = 0 := by
        intro i j hij
        have hnot : pts j ∉ tsupport (χs i) := fun hmem =>
          hdisj i j hij ((tsupport_mul_subset_left.trans (hb_supp i)) hmem)
        have hzero : χs i =ᶠ[nhds (pts j)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        unfold LinearPDO.formalAdjoint
        refine Finset.sum_eq_zero fun α _ => ?_
        have hmul0 : (fun y => L_G.coeff α y * χs i y) =ᶠ[nhds (pts j)] 0 := by
          filter_upwards [hzero] with y hy; simp [hy]
        rw [partialDeriv_congr_eventuallyEq hmul0]
        have hz : partialDeriv α (0 : (Fin 4 → ℝ) → ℝ) (pts j) = 0 := by
          have : ∀ (k : Fin 4) (m : ℕ), coordIterDeriv k m (0 : (Fin 4 → ℝ) → ℝ) = 0 := fun k m => by
            funext y; simp [coordIterDeriv]
          simp [partialDeriv, this]
        rw [hz, mul_zero]
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have heval := congr_fun hc (pts j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [hoff i j hij, mul_zero])
        (fun h => absurd (Finset.mem_univ j) h)] at heval
      exact (mul_eq_zero.mp heval).resolve_right (hdiag j)

/-- Part (0) necessity: if a nonzero `G` vanishes on `S`, then distinct compact joint measures
produce identical recoil spectra on `S`. -/
lemma thm3_part0_necessity (lamMin lamMax V : ℝ) (S : Set Vec3)
    (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hV : 0 < V)
    (hinj : ∀ (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ),
      IsCompactJointMeasure lamMin lamMax V ρ₁ →
      IsCompactJointMeasure lamMin lamMax V ρ₂ →
      (∀ k : ℕ, 1 ≤ k → IntegrableOn (fun E => E ^ ((k : ℝ) - 1 / 2) * B₁ E) (Set.Ioi 0) volume) →
      (∀ k : ℕ, 1 ≤ k → IntegrableOn (fun E => E ^ ((k : ℝ) - 1 / 2) * B₂ E) (Set.Ioi 0) volume) →
      (∀ c ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioi 0)),
        recoilSpectrum B₁ ρ₁ E c = recoilSpectrum B₂ ρ₂ E c) →
      ρ₁ = ρ₂) :
    ∀ G : MvPolynomial (Fin 3) ℝ, VanishesOnSet G S → G = 0 := by
  intro G hGS
  by_contra hGne
  by_cases hSemp : S = ∅
  · -- Trivial `S = ∅` case: `0` vs `δ_{lamMin} ⊗ δ_0`
    let ρ₁ : Measure (ℝ × Vec3) := 0
    let ρ₂ : Measure (ℝ × Vec3) := (Measure.dirac lamMin).prod (Measure.dirac (0 : Vec3))
    have hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁ := ⟨inferInstance, by simp [ρ₁]⟩
    have hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂ := by
      refine ⟨inferInstance, ?_⟩
      rw [show ρ₂ = Measure.dirac (lamMin, (0 : Vec3)) from Measure.dirac_prod_dirac,
        Measure.dirac_apply' _ (isCompact_Icc.prod (isCompact_closedBall 0 V)).isClosed.measurableSet.compl]
      have hmem : (lamMin, (0 : Vec3)) ∈ Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V :=
        ⟨⟨le_rfl, hlam.le⟩, Metric.mem_closedBall_self hV.le⟩
      simp [hmem]
    have heq := hinj ρ₁ ρ₂ (fun _ => 0) (fun _ => 0) hρ₁ hρ₂
      (fun _ _ => by simp) (fun _ _ => by simp)
      (fun c hc => by simp [hSemp] at hc)
    have h1 := congr_arg (fun m : Measure (ℝ × Vec3) => m Set.univ) heq
    simp [ρ₁, ρ₂] at h1
  · -- `S ≠ ∅`: then `1 ≤ G.totalDegree`, so Part (1) gives nonzero `τ = L_G* χ` on an open box `B`!
    obtain ⟨c₀, hc₀⟩ := Set.nonempty_iff_ne_empty.mpr hSemp
    have hD1 : 1 ≤ G.totalDegree := by
      by_contra hlt
      have hd0 : G.totalDegree = 0 := by omega
      have hGC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hc0_val := hGS c₀ hc₀
      rw [hGC, MvPolynomial.eval_C] at hc0_val
      exact hGne (by rw [hGC, hc0_val, map_zero])
    -- Choose bounded open box `B = (lamMin, lamMax) × (-V/3, V/3)^3`
    let B : Set (Fin 4 → ℝ) :=
      { x | lamMin < x 0 ∧ x 0 < lamMax ∧ |x 1| < V / 3 ∧ |x 2| < V / 3 ∧ |x 3| < V / 3 }
    have hBopen : IsOpen B := by
      refine (isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt (continuous_apply 0) continuous_const).inter
          ((isOpen_lt (continuous_apply 1).abs continuous_const).inter
            ((isOpen_lt (continuous_apply 2).abs continuous_const).inter
              (isOpen_lt (continuous_apply 3).abs continuous_const))))
    have hBne : B.Nonempty := ⟨![(lamMin + lamMax) / 2, 0, 0, 0], by
      simp only [B, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, abs_zero]
      exact ⟨by linarith, by linarith, by positivity, by positivity, by positivity⟩⟩
    have hBsub : ∀ x ∈ B, lamMin < x 0 ∧ x 0 < lamMax ∧ ‖(fromFin4 x).2‖ < V := by
      intro x hx
      refine ⟨hx.1, hx.2.1, ?_⟩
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
    obtain ⟨L_G, hpoly, _, _, hadj, hind⟩ :=
      thm3_part1_annihilator lamMin lamMax V S G B hlamMin hlam hV hGne hD1 hGS hBopen hBne hBsub
    obtain ⟨χs, hχs, hlin⟩ := hind 1
    let χ := χs 0
    have hχ_sm : ContDiff ℝ (⊤ : ℕ∞) χ := (hχs 0).1
    have hχ_cs : HasCompactSupport χ := (hχs 0).2.1
    have hχ_sub : tsupport χ ⊆ B := (hχs 0).2.2
    let τ : (Fin 4 → ℝ) → ℝ := L_G.formalAdjoint χ
    have hτ_ne : τ ≠ 0 := hlin.ne_zero (0 : Fin 1)
    have hLsm : ∀ α ∈ multiIndices (2 * G.totalDegree), ContDiff ℝ (⊤ : ℕ∞) (L_G.coeff α) := by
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
    set M : ℝ := max M0 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hτ_le_M : ∀ x, |τ x| ≤ M := by
      intro x
      by_cases hx : x ∈ tsupport τ
      · exact (hM0 x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact hM_pos.le
    -- Define nonnegative densities `f₁ = M * 1_B` and `f₂ = (M + τ) * 1_B` on `Fin 4 → ℝ`
    let f₁ : (Fin 4 → ℝ) → ℝ := fun x => if x ∈ B then M else 0
    let f₂ : (Fin 4 → ℝ) → ℝ := fun x => if x ∈ B then M + τ x else 0
    have hf1_nn : ∀ x, 0 ≤ f₁ x := fun x => by dsimp only [f₁]; split_ifs <;> linarith
    have hf2_nn : ∀ x, 0 ≤ f₂ x := fun x => by
      dsimp only [f₂]; split_ifs
      · linarith [(abs_le.mp (hτ_le_M x)).1]
      · exact le_rfl
    have hf1_meas : Measurable f₁ := Measurable.ite hBopen.measurableSet measurable_const measurable_const
    have hf2_meas : Measurable f₂ :=
      Measurable.ite hBopen.measurableSet (measurable_const.add hτ_cont.measurable) measurable_const
    have hB_fin : volume B < ⊤ := by
      have hsub_box : B ⊆ Set.univ.pi (fun i : Fin 4 =>
          if i = 0 then Set.Icc lamMin lamMax else Set.Icc (-V / 3) (V / 3)) := by
        intro x hx i _
        fin_cases i
        · exact ⟨hx.1.le, hx.2.1.le⟩
        · have h1 := abs_lt.mp hx.2.2.1; change -V / 3 ≤ x 1 ∧ x 1 ≤ V / 3; exact ⟨by linarith, by linarith⟩
        · have h2 := abs_lt.mp hx.2.2.2.1; change -V / 3 ≤ x 2 ∧ x 2 ≤ V / 3; exact ⟨by linarith, by linarith⟩
        · have h3 := abs_lt.mp hx.2.2.2.2; change -V / 3 ≤ x 3 ∧ x 3 ≤ V / 3; exact ⟨by linarith, by linarith⟩
      refine lt_of_le_of_lt (measure_mono hsub_box) ?_
      rw [show (volume : Measure (Fin 4 → ℝ)) = Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)) from rfl,
        Measure.pi_pi]
      exact ENNReal.prod_lt_top fun i _ => by split_ifs <;> simp [Real.volume_Icc]
    have hf1_int : Integrable f₁ volume := by
      have hf1_eq : f₁ = B.indicator (fun _ => M) := by
        funext x; by_cases hx : x ∈ B <;> simp [f₁, hx]
      rw [hf1_eq]
      exact (integrableOn_const (C := M) (hs := hB_fin.ne)).integrable_indicator hBopen.measurableSet
    have hf2_int : Integrable f₂ volume := by
      have hsum : f₂ = fun x => f₁ x + τ x := by
        funext x; dsimp only [f₁, f₂]
        by_cases hx : x ∈ B <;> simp [hx, hτ_out]
      rw [hsum]
      exact hf1_int.add (hτ_cont.integrable_of_hasCompactSupport hτ_supp)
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
    let ρ₁ : Measure (ℝ × Vec3) := μ₁.map fromFin4
    let ρ₂ : Measure (ℝ × Vec3) := μ₂.map fromFin4
    have hcomp : ∀ (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ] (f : (Fin 4 → ℝ) → ℝ),
        Measurable f →
        μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) →
        (∀ x, x ∉ B → f x = 0) →
        IsCompactJointMeasure lamMin lamMax V (μ.map fromFin4) := by
      intro μ _ f hf_meas hμ hf0
      refine ⟨Measure.isFiniteMeasure_map μ fromFin4, ?_⟩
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
    have hρ₁ : IsCompactJointMeasure lamMin lamMax V ρ₁ :=
      hcomp μ₁ f₁ hf1_meas rfl fun x hx => by simp [f₁, hx]
    have hρ₂ : IsCompactJointMeasure lamMin lamMax V ρ₂ :=
      hcomp μ₂ f₂ hf2_meas rfl fun x hx => by simp [f₂, hx]
    -- Spectra agree for all `c ∈ S` and all `E > 0`!
    have hspec_eq : ∀ c ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioi 0)),
        recoilSpectrum (fun _ => 0) ρ₁ E c = recoilSpectrum (fun _ => 0) ρ₂ E c := by
      intro c hc
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      simp only [recoilSpectrum, zero_add]
      have hKmeas : Measurable (fun p : ℝ × Vec3 => recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2)) := by
        unfold recoilKernel
        have hq : Measurable (fun p : ℝ × Vec3 => p.1 * ‖p.2 - c‖ ^ 2) :=
          measurable_fst.mul ((measurable_snd.sub measurable_const).norm.pow_const 2)
        have hset : MeasurableSet {p : ℝ × Vec3 | 0 < p.1 * ‖p.2 - c‖ ^ 2 ∧ 0 < E ∧ E ≤ p.1 * ‖p.2 - c‖ ^ 2} := by
          have heq : {p : ℝ × Vec3 | 0 < p.1 * ‖p.2 - c‖ ^ 2 ∧ 0 < E ∧ E ≤ p.1 * ‖p.2 - c‖ ^ 2} =
              {p : ℝ × Vec3 | 0 < p.1 * ‖p.2 - c‖ ^ 2} ∩
                ({p : ℝ × Vec3 | 0 < E} ∩ {p : ℝ × Vec3 | E ≤ p.1 * ‖p.2 - c‖ ^ 2}) := rfl
          rw [heq]
          exact (measurableSet_lt measurable_const hq).inter
            ((measurableSet_lt measurable_const measurable_const).inter
              (measurableSet_le measurable_const hq))
        exact Measurable.ite hset (hq.sqrt.inv) measurable_const
      rw [integral_map hfrom_meas.aemeasurable hKmeas.aestronglyMeasurable,
        integral_map hfrom_meas.aemeasurable hKmeas.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hf1_meas.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul hf2_meas.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have h1 : ∫ x, (ENNReal.ofReal (f₁ x)).toReal • recoilKernel E ((fromFin4 x).1 * ‖(fromFin4 x).2 - c‖ ^ 2) =
          ∫ x, recoilKernel E (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * f₁ x :=
        integral_congr_ae (ae_of_all _ fun x => by
          dsimp only
          rw [ENNReal.toReal_ofReal (hf1_nn x), smul_eq_mul, mul_comm]; rfl)
      have h2 : ∫ x, (ENNReal.ofReal (f₂ x)).toReal • recoilKernel E ((fromFin4 x).1 * ‖(fromFin4 x).2 - c‖ ^ 2) =
          ∫ x, recoilKernel E (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * f₂ x :=
        integral_congr_ae (ae_of_all _ fun x => by
          dsimp only
          rw [ENNReal.toReal_ofReal (hf2_nn x), smul_eq_mul, mul_comm]; rfl)
      rw [h1, h2]
      have hK_bound : ∀ x : Fin 4 → ℝ, ‖recoilKernel E (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2)‖ ≤ (Real.sqrt E)⁻¹ := by
        intro x; unfold recoilKernel
        split_ifs with hcond
        · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          exact inv_anti₀ (Real.sqrt_pos.mpr hE) (Real.sqrt_le_sqrt hcond.2.2)
        · simp [inv_nonneg, Real.sqrt_nonneg]
      have hInt1 : Integrable (fun x => recoilKernel E (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * f₁ x) volume := by
        refine Integrable.mono' (hf1_int.const_mul (Real.sqrt E)⁻¹)
          ((hKmeas.comp hfrom_meas).aestronglyMeasurable.mul hf1_int.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [norm_mul, Real.norm_of_nonneg (hf1_nn x)]
        exact mul_le_mul_of_nonneg_right (hK_bound x) (hf1_nn x)
      have hInt2 : Integrable (fun x => recoilKernel E (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * τ x) volume := by
        refine Integrable.mono' ((hτ_cont.integrable_of_hasCompactSupport hτ_supp).norm.const_mul (Real.sqrt E)⁻¹)
          ((hKmeas.comp hfrom_meas).aestronglyMeasurable.mul hτ_cont.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK_bound x) (norm_nonneg _)
      have hrew : (fun x => recoilKernel E (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * f₂ x) =
          fun x => recoilKernel E (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * f₁ x +
            recoilKernel E (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * τ x := by
        funext x
        by_cases hx : x ∈ B <;> simp [f₁, f₂, hx, hτ_out, mul_add]
      rw [hrew, integral_add hInt1 hInt2, (hadj χ hχ_sm hχ_cs hχ_sub).2 c hc E hE, add_zero]
    have hρ_eq := hinj ρ₁ ρ₂ (fun _ => 0) (fun _ => 0) hρ₁ hρ₂
      (fun _ _ => by simp) (fun _ _ => by simp) hspec_eq
    -- Contradict `ρ₁ = ρ₂` using a point `x₀` where `τ x₀ ≠ 0`!
    have hex : ∃ x₀, τ x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hτ_ne (funext hall)
    obtain ⟨x₀, hτx₀⟩ := hex
    have hx₀B : x₀ ∈ B := by
      by_contra hnot; exact hτx₀ (hτ_out x₀ hnot)
    have hU_ex : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ B ∧
        ((∀ y ∈ U, 0 < τ y) ∨ (∀ y ∈ U, τ y < 0)) := by
      rcases lt_or_gt_of_ne hτx₀ with hneg | hpos
      · exact ⟨B ∩ τ ⁻¹' Set.Iio 0, hBopen.inter (isOpen_Iio.preimage hτ_cont), ⟨hx₀B, hneg⟩,
          Set.inter_subset_left, Or.inr fun y hy => hy.2⟩
      · exact ⟨B ∩ τ ⁻¹' Set.Ioi 0, hBopen.inter (isOpen_Ioi.preimage hτ_cont), ⟨hx₀B, hpos⟩,
          Set.inter_subset_left, Or.inl fun y hy => hy.2⟩
    have hto_from : ∀ x : Fin 4 → ℝ, toFin4 (fromFin4 x) = x := by
      intro x; ext i; fin_cases i <;> rfl
    have hto_meas : Measurable toFin4 :=
      Measurable.of_eval fun i => by
        fin_cases i
        · exact measurable_fst
        · exact ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_snd).measurable
        · exact ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_snd).measurable
        · exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_snd).measurable
    have hμ_eq : μ₁ = μ₂ := by
      have h1 : μ₁.map (toFin4 ∘ fromFin4) = μ₂.map (toFin4 ∘ fromFin4) := by
        rw [← Measure.map_map hto_meas hfrom_meas, ← Measure.map_map hto_meas hfrom_meas]
        change Measure.map toFin4 ρ₁ = Measure.map toFin4 ρ₂
        rw [hρ_eq]
      simpa [Function.comp_def, hto_from] using h1
    obtain ⟨U, hUopen, hx₀U, hUB, hsign⟩ := hU_ex
    have hμU := congr_arg (fun m : Measure (Fin 4 → ℝ) => (m U).toReal) hμ_eq
    have htoReal : ∀ (μ : Measure (Fin 4 → ℝ)) (f : (Fin 4 → ℝ) → ℝ),
        μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) →
        (∀ x, 0 ≤ f x) → Integrable f volume →
        (μ U).toReal = ∫ x in U, f x := by
      intro μ f hμ hfnn hfint
      rw [hμ, withDensity_apply _ hUopen.measurableSet,
        ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hfnn) hfint.aestronglyMeasurable.restrict]
    rw [htoReal μ₁ f₁ rfl hf1_nn hf1_int, htoReal μ₂ f₂ rfl hf2_nn hf2_int] at hμU
    have hτU_zero : ∫ x in U, τ x = 0 := by
      have hrew : ∀ x ∈ U, f₂ x = f₁ x + τ x := fun x hx => by simp [f₁, f₂, hUB hx]
      have h1 : ∫ x in U, f₂ x = ∫ x in U, (f₁ x + τ x) :=
        setIntegral_congr_fun hUopen.measurableSet hrew
      rw [h1, integral_add hf1_int.integrableOn
        (hτ_cont.integrable_of_hasCompactSupport hτ_supp).integrableOn] at hμU
      linarith
    have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨x₀, hx₀U⟩
    rcases hsign with hpos | hneg
    · have hpos_int : 0 < ∫ x in U, τ x :=
        (setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem hUopen.measurableSet fun y hy => (hpos y hy).le)
          (hτ_cont.integrable_of_hasCompactSupport hτ_supp).integrableOn).mpr (by
            have : Function.support τ ∩ U = U :=
              Set.inter_eq_right.mpr fun y hy => (hpos y hy).ne'
            rw [this]; exact hUpos)
      linarith
    · have hpos_int : 0 < ∫ x in U, (- τ) x :=
        (setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem hUopen.measurableSet fun y hy => by
            change 0 ≤ -τ y; linarith [hneg y hy])
          (hτ_cont.integrable_of_hasCompactSupport hτ_supp).neg.integrableOn).mpr (by
            have : Function.support (-τ) ∩ U = U :=
              Set.inter_eq_right.mpr fun y hy => by simp [(hneg y hy).ne]
            rw [this]; exact hUpos)
      change 0 < ∫ x in U, (- τ x) at hpos_int
      rw [integral_neg] at hpos_int
      linarith

/-- Theorem 3, algebraic surfaces and the order of local annihilators, threshold `T = 0`.
(0) For every set `S` of velocities: equal spectra at almost all energies and all `c ∈ S` force
equal joint measures (finite, compact support, backgrounds with finite moments of all orders
`k ≥ 1`), if and only if no nonzero real polynomial vanishes on `S`.
(1) If a nonzero polynomial `G` of degree `D ≥ 1` vanishes on `S`, then on every nonempty open set
of admissible `(λ, v)` there is an operator of exact order `2 D` with polynomial coefficients that
annihilates `h(λ ‖v - c‖²)` for all `c ∈ S` and smooth `h`. For test functions `χ` with support in this open set its adjoint
`L* χ` has integral zero and adds nothing to the spectrum at any `c ∈ S`, and these `L* χ` span a
space of infinite dimension.
(2) The polynomials that vanish on the two-cycle surface are the multiples of one quartic, and an
operator with continuous coefficients of exact order `N` that annihilates all `h(λ ‖v - c‖²)` on
this surface has `N ≥ 8`. By (1) with the quartic, order 8 occurs.
(3) On finitely many two-cycle surfaces together a nonzero polynomial vanishes. On the range of a
`C¹` map `ℝ³ → ℝ³` with an invertible derivative at one point none does. -/
theorem thm3_algebraic_surface_dichotomy :
    (∀ (lamMin lamMax V : ℝ) (S : Set Vec3),
      0 < lamMin → lamMin < lamMax → 0 < V →
      ((∀ (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ),
          IsCompactJointMeasure lamMin lamMax V ρ₁ →
          IsCompactJointMeasure lamMin lamMax V ρ₂ →
          (∀ k : ℕ, 1 ≤ k → IntegrableOn (fun E => E ^ ((k : ℝ) - 1 / 2) * B₁ E) (Set.Ioi 0) volume) →
          (∀ k : ℕ, 1 ≤ k → IntegrableOn (fun E => E ^ ((k : ℝ) - 1 / 2) * B₂ E) (Set.Ioi 0) volume) →
          (∀ c ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioi 0)),
            recoilSpectrum B₁ ρ₁ E c = recoilSpectrum B₂ ρ₂ E c) →
          ρ₁ = ρ₂) ↔
       (∀ G : MvPolynomial (Fin 3) ℝ, VanishesOnSet G S → G = 0))) ∧
    (∀ (lamMin lamMax V : ℝ) (S : Set Vec3) (G : MvPolynomial (Fin 3) ℝ)
        (B : Set (Fin 4 → ℝ)),
      0 < lamMin → lamMin < lamMax → 0 < V →
      G ≠ 0 → 1 ≤ G.totalDegree → VanishesOnSet G S →
      IsOpen B → B.Nonempty →
      (∀ x ∈ B, lamMin < x 0 ∧ x 0 < lamMax ∧ ‖(fromFin4 x).2‖ < V) →
      ∃ L_G : LinearPDO (2 * G.totalDegree),
        L_G.HasPolyCoeffs ∧
        L_G.HasExactOrderOn B ∧
        (∀ (h : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ c ∈ S, ∀ x ∈ B,
          L_G.apply (fun y => h (y 0 * ‖(fromFin4 y).2 - c‖ ^ 2)) x = 0) ∧
        (∀ χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ B →
          (∫ x, L_G.formalAdjoint χ x = 0) ∧
          (∀ c ∈ S, ∀ E : ℝ, 0 < E →
            ∫ x, recoilKernel E (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * L_G.formalAdjoint χ x = 0)) ∧
        (∀ n : ℕ, ∃ χs : Fin n → (Fin 4 → ℝ) → ℝ,
          (∀ i, ContDiff ℝ (⊤ : ℕ∞) (χs i) ∧ HasCompactSupport (χs i) ∧ tsupport (χs i) ⊆ B) ∧
          LinearIndependent ℝ (fun i => L_G.formalAdjoint (χs i)))) ∧
    (∀ (cfg : TwoCycleConfig),
      (twoCycleQuartic cfg).totalDegree = 4 ∧
      (twoCycleQuartic cfg) ≠ 0 ∧
      (∀ P : MvPolynomial (Fin 3) ℝ,
        VanishesOnSet P (Set.range fun p : ℝ × ℝ => twoCycleVel cfg p.1 p.2) ↔
          twoCycleQuartic cfg ∣ P) ∧
      (∀ (B : Set (Fin 4 → ℝ)) (N : ℕ) (L : LinearPDO N),
        IsOpen B → B.Nonempty → (∀ x ∈ B, 0 < x 0) →
        L.HasContinuousCoeffsOn B → L.HasExactOrderOn B →
        (∀ (h : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h →
          ∀ α δ : ℝ, ∀ x ∈ B,
            L.apply (fun y => h (y 0 * ‖(fromFin4 y).2 - twoCycleVel cfg α δ‖ ^ 2)) x = 0) →
        8 ≤ N)) ∧
    (∀ (m : ℕ) (cfgs : Fin m → TwoCycleConfig),
      ∃ G : MvPolynomial (Fin 3) ℝ, G ≠ 0 ∧
        VanishesOnSet G (⋃ i : Fin m, Set.range fun p : ℝ × ℝ => twoCycleVel (cfgs i) p.1 p.2)) ∧
    (∀ (φ : (Fin 3 → ℝ) → Vec3) (t0 : Fin 3 → ℝ),
      ContDiff ℝ 1 φ → (fderiv ℝ φ t0).IsInvertible →
      ∀ G : MvPolynomial (Fin 3) ℝ, VanishesOnSet G (Set.range φ) → G = 0) :=
  ⟨fun lamMin lamMax V S hlamMin hlam hV =>
      ⟨thm3_part0_necessity lamMin lamMax V S hlamMin hlam hV,
       thm3_part0_sufficiency lamMin lamMax V S hlamMin hlam hV⟩,
   thm3_part1_annihilator,
   fun cfg => ⟨twoCycleQuartic_totalDegree cfg, twoCycleQuartic_ne_zero cfg,
      twoCycleQuartic_ideal_gen cfg, thm3_part2_min_order cfg⟩,
   thm3_part3_finite_union,
   thm3_part3_three_cycle⟩

end DarkMatterRotation
