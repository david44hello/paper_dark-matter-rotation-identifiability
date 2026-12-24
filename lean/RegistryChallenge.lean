/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Earth's Rotation Breaks the Dark-Matter Mass–Velocity Degeneracy

The definitions and the ten compared theorems of the formalization of the paper
https://doi.org/10.5281/zenodo.25181465, with its numbers (version 4). The proofs are open here
and complete in the library `DarkMatterRotation`, which has the same definitions.

**The model.** A particle has the parameter `λ > 0` (an increasing function of its mass) and the
velocity `v ∈ ℝ³`, the detector has the velocity `c`. The recoil energies up to `q = λ ‖v - c‖²`
occur with the density `1/√q`. The spectrum at `c` is the integral of this density over a finite
measure `ρ` on pairs `(λ, v)` plus a background. The detector moves on two tilted circles, the
annual one of speed `a` with phase `α` and the daily one of speed `b` with phase `δ`. All measures
`ρ` have support in `[λ₋, λ₊] × {‖v‖ ≤ V}`, and the energy window ends above all recoil energies.

**The results.** What the exact spectra determine (Theorems 1 to 4, Proposition 1), two different
halos whose spectra, up to a stationary background, differ by at most a constant times `b^(2K)` (Lemma 1, Theorem 5), and the
minimax rates that follow for the estimation of `K` masses from a Poisson process of events
(Theorems 6 and 7).
No published theorem is a hypothesis. The numerical checks of Section 6 are not part of this file.
-/

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators
open MeasureTheory

/-! ## 1. Physical Model, Observables, and Recoil Moments (Section 2) -/
/-- Three-dimensional Euclidean velocity space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
/-- Kinematic recoil-energy endpoint scale `λ(m) = (2 / m_N) (m m_N / (m + m_N))²` for target
nuclear mass `m_N > 0` and dark-matter mass `m > 0` (Section 2). -/
noncomputable def lambdaOfMass (mN m : ℝ) : ℝ :=
  (2 / mN) * (m * mN / (m + mN)) ^ 2
/-- Dark-matter mass `m(λ)` for `0 < λ < 2 m_N` and `m_N > 0`, the inverse of `lambdaOfMass`. -/
noncomputable def massOfLambda (mN lam : ℝ) : ℝ :=
  let s := Real.sqrt (lam / (2 * mN))
  mN * s / (1 - s)
/-- Elastic contact-scattering divided recoil kernel `K(E, q) = 1_{0 < E ≤ q} / √q` (`q > 0`),
`0` (`q ≤ 0`) (Section 2). -/
noncomputable def recoilKernel (E q : ℝ) : ℝ :=
  if 0 < q ∧ 0 < E ∧ E ≤ q then (Real.sqrt q)⁻¹ else 0
/-- Divided differential recoil rate `R(E, c) = B(E) + ∫ K(E, λ ‖v - c‖²) dρ(λ, v)` with
stationary background `B` (Section 2). -/
noncomputable def recoilSpectrum (B : ℝ → ℝ) (ρ : Measure (ℝ × Vec3)) (E : ℝ) (c : Vec3) : ℝ :=
  B E + ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ
/-- Divided recoil rate `R(E, α, δ) = B(E, α, δ) + ∫ K(E, λ ‖v - c(α, δ)‖²) dρ` at a phase pair,
also for backgrounds that depend on the phases (Sections 2 and 3.2). -/
noncomputable def recoilSpectrumPhase (B : ℝ → ℝ → ℝ → ℝ) (ρ : Measure (ℝ × Vec3))
    (c : ℝ → ℝ → Vec3) (E α δ : ℝ) : ℝ :=
  B E α δ + ∫ p, recoilKernel E (p.1 * ‖p.2 - c α δ‖ ^ 2) ∂ρ
/-- Zero-threshold weighted recoil moment `Q_k = (k + 1/2) ∫_0^U E^{k - 1/2} R(E) dE` (Eq. (1)). -/
noncomputable def recoilMoment (U : ℝ) (k : ℕ) (R : ℝ → ℝ) : ℝ :=
  ((k : ℝ) + 1 / 2) * ∫ E in (0 : ℝ)..U, E ^ ((k : ℝ) - 1 / 2) * R E
/-- A finite positive Borel joint measure `ρ` supported in `[lamMin, lamMax] × {‖v‖ ≤ V}`. -/
structure IsCompactJointMeasure (lamMin lamMax V : ℝ) (ρ : Measure (ℝ × Vec3)) : Prop where
  isFinite : IsFiniteMeasure ρ
  support_subset : ρ ((Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V)ᶜ) = 0
/-- A finite-species mixture `ρ = ∑_{j=1}^K δ_{λ_j} ⊗ ρ_j`. -/
noncomputable def finiteMixture {K : ℕ} (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) :
    Measure (ℝ × Vec3) :=
  ∑ j : Fin K, (Measure.dirac (lam j)).prod (vel j)
/-- A valid finite-species mixture with strictly increasing masses in `[lamMin, lamMax]` and
nonzero compactly supported finite velocity measures in `{‖v‖ ≤ V}`. -/
structure IsFiniteMixtureSpec (lamMin lamMax V : ℝ) {K : ℕ}
    (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) : Prop where
  strictMono : StrictMono lam
  mem_Icc : ∀ j, lam j ∈ Set.Icc lamMin lamMax
  isFinite : ∀ j, IsFiniteMeasure (vel j)
  nonzero : ∀ j, vel j Set.univ ≠ 0
  support_vel : ∀ j, vel j (Metric.closedBall (0 : Vec3) V)ᶜ = 0
/-! ## 2. Two-Cycle Velocity Surface and Periodic Backgrounds (Sections 3.1--3.2) -/
/-- Two tilted circular velocity motions (Eq. (2)):
`c(α, δ) = a (e₁ cos α + e₂ sin α) + b (e₁ cos δ + e₃ sin δ)` with `a, b > 0`, unit vectors
`e₁, e₂, e₃`, `e₁ ⊥ e₂, e₃`, and `|e₂ · e₃| < 1`. -/
structure TwoCycleConfig where
  (a b : ℝ)
  (e1 e2 e3 : Vec3)
  ha : 0 < a
  hb : 0 < b
  he1 : ‖e1‖ = 1
  he2 : ‖e2‖ = 1
  he3 : ‖e3‖ = 1
  h12 : inner ℝ e1 e2 = 0
  h13 : inner ℝ e1 e3 = 0
  hd : |inner ℝ e2 e3| < 1
/-- Plane-tilt cosine `d = e₂ · e₃ ∈ (-1, 1)`. -/
noncomputable def TwoCycleConfig.d (cfg : TwoCycleConfig) : ℝ :=
  inner ℝ cfg.e2 cfg.e3
/-- Coupled difference-channel mixed harmonic coefficient `C_+ = a b (1 + d) / 2 > 0`. -/
noncomputable def TwoCycleConfig.Cplus (cfg : TwoCycleConfig) : ℝ :=
  cfg.a * cfg.b * (1 + cfg.d) / 2
/-- Coupled sum-channel (anti-solar) mixed harmonic coefficient `C_- = a b (1 - d) / 2 > 0`. -/
noncomputable def TwoCycleConfig.Cminus (cfg : TwoCycleConfig) : ℝ :=
  cfg.a * cfg.b * (1 - cfg.d) / 2
/-- Laboratory velocity on the two-cycle surface (Eq. (2)). -/
noncomputable def twoCycleVel (cfg : TwoCycleConfig) (α δ : ℝ) : Vec3 :=
  cfg.a • (Real.cos α • cfg.e1 + Real.sin α • cfg.e2) +
  cfg.b • (Real.cos δ • cfg.e1 + Real.sin δ • cfg.e3)
/-- A phase set `S ⊆ ℝ²` is a uniqueness set for finite bivariate trigonometric polynomials. -/
def IsBivariateTrigUniquenessSet (S : Set (ℝ × ℝ)) : Prop :=
  ∀ (N : ℕ) (c : ℤ × ℤ → ℂ),
    (∀ αδ ∈ S, ∑ p ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N,
      c p * Complex.exp (Complex.I * ((p.1 : ℂ) * (αδ.1 : ℂ) + (p.2 : ℂ) * (αδ.2 : ℂ))) = 0) →
    ∀ p ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N, c p = 0
/-- Smooth degree-one circle lift `M : ℝ → ℝ` with `M(α + 2π) = M(α) + 2π` and `M'(α) > 0`
(Theorem 2). -/
structure SmoothDegreeOneLift (M : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) M
  degOne : ∀ α, M (α + 2 * Real.pi) = M α + 2 * Real.pi
  derivPos : ∀ α, 0 < deriv M α
/-- Additive periodic background `B(E, α, δ) = B₀(E) + B_a(E, α) + B_s(E, δ) + B_m(E, δ - M(α))`
with `2π`-periodic integrable summands on `[T, U]` (Theorem 2). -/
structure AdditivePeriodicBg (M : ℝ → ℝ) (T U : ℝ) (B : ℝ → ℝ → ℝ → ℝ) : Prop where
  decomp : ∃ (B0 : ℝ → ℝ) (Ba Bs Bm : ℝ → ℝ → ℝ),
    (∀ E α δ, B E α δ = B0 E + Ba E α + Bs E δ + Bm E (δ - M α)) ∧
    (∀ E α, Ba E (α + 2 * Real.pi) = Ba E α) ∧
    (∀ E δ, Bs E (δ + 2 * Real.pi) = Bs E δ) ∧
    (∀ E φ, Bm E (φ + 2 * Real.pi) = Bm E φ) ∧
    IntegrableOn B0 (Set.Icc T U) volume ∧
    IntegrableOn (fun p : ℝ × ℝ => Ba p.1 p.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume ∧
    IntegrableOn (fun p : ℝ × ℝ => Bs p.1 p.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume ∧
    IntegrableOn (fun p : ℝ × ℝ => Bm p.1 p.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume
/-- Normalized `2π`-periodic Fourier coefficient `f̂(l) = (2π)⁻¹ ∫_0^{2π} f(α) e^{-i l α} dα`. -/
noncomputable def fourierCoeff2Pi (f : ℝ → ℂ) (l : ℤ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ α in (0 : ℝ)..(2 * Real.pi), f α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))
/-- Normalized `L²([0, 2π])` inner product `⟨u, v⟩ = (2π)⁻¹ ∫_0^{2π} conj(u(α)) v(α) dα`. -/
noncomputable def l2Inner2Pi (u v : ℝ → ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ α in (0 : ℝ)..(2 * Real.pi), starRingEnd ℂ (u α) * v α
/-- Normalized `L²([0, 2π])` squared norm `‖u‖₂² = (2π)⁻¹ ∫_0^{2π} ‖u(α)‖² dα`. -/
noncomputable def l2NormSq2Pi (u : ℝ → ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖u α‖ ^ 2
/-- Clock harmonic `g_κ(α) = e^{-i κ M(α)}` (Theorem 2). -/
noncomputable def clockHarmonic (M : ℝ → ℝ) (κ : ℕ) (α : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (κ : ℂ) * (M α : ℂ))
/-- Orthogonal residual `r_{k,κ} = (I - Π_k) g_κ` outside annual harmonics `|l| ≤ k` (Theorem 2). -/
noncomputable def clockResidual (M : ℝ → ℝ) (k κ : ℕ) (α : ℝ) : ℂ :=
  clockHarmonic M κ α -
    ∑ l ∈ Finset.Icc (-(k : ℤ)) k,
      fourierCoeff2Pi (clockHarmonic M κ) l * Complex.exp (Complex.I * (l : ℂ) * (α : ℂ))
/-- Bounded linear oblique projection functional `L_{k,κ,l}(Y)` (Eq. (4)). -/
noncomputable def keplerProj (M : ℝ → ℝ) (k κ : ℕ) (l : ℤ) (Y : ℝ → ℂ) : ℂ :=
  fourierCoeff2Pi Y l -
    fourierCoeff2Pi (clockHarmonic M κ) l *
      (l2Inner2Pi (clockResidual M k κ) Y / (l2NormSq2Pi (clockResidual M k κ) : ℂ))
/-- Mean squared clock rate `A(M) = (2π)⁻¹ ∫_0^{2π} (M'(α))² dα` (Theorem 2). -/
noncomputable def clockA (M : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), (deriv M α) ^ 2
/-- Clock regularity constant `D_M = (2π)⁻¹ ∫_0^{2π} ((M')⁴ + (M'')²) dα` (Theorem 2). -/
noncomputable def clockDM (M : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ α in (0 : ℝ)..(2 * Real.pi), ((deriv M α) ^ 4 + (deriv (deriv M) α) ^ 2)
/-! ## 3. Algebraic Surfaces and Linear Differential Operators (Section 3.3) -/
/-- A real polynomial `G ∈ ℝ[c₀, c₁, c₂]` vanishes identically on `S ⊆ ℝ³`. -/
def VanishesOnSet (G : MvPolynomial (Fin 3) ℝ) (S : Set Vec3) : Prop :=
  ∀ c ∈ S, MvPolynomial.eval (fun i : Fin 3 => c i) G = 0
/-- Coordinate embedding `ℝ × ℝ³ → (Fin 4 → ℝ)` sending `(λ, v)` to `![λ, v₀, v₁, v₂]`. -/
def toFin4 (p : ℝ × Vec3) : Fin 4 → ℝ :=
  ![p.1, p.2 0, p.2 1, p.2 2]
/-- Inverse coordinate map `(Fin 4 → ℝ) → ℝ × ℝ³`. -/
noncomputable def fromFin4 (x : Fin 4 → ℝ) : ℝ × Vec3 :=
  (x 0, WithLp.toLp 2 ![x 1, x 2, x 3])
/-- Iterated partial derivative of order `n` in coordinate `i : Fin 4`. -/
noncomputable def coordIterDeriv (i : Fin 4) (n : ℕ) (f : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ :=
  fun x => iteratedDeriv n (fun t : ℝ => f (Function.update x i t)) (x i)
/-- Multi-index partial derivative `∂^α f` on `ℝ⁴`. -/
noncomputable def partialDeriv (α : Fin 4 → ℕ) (f : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ :=
  coordIterDeriv 0 (α 0)
    (coordIterDeriv 1 (α 1)
      (coordIterDeriv 2 (α 2)
        (coordIterDeriv 3 (α 3) f)))
/-- Finite set of all 4-dimensional multi-indices of total order at most `N`. -/
def multiIndices (N : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.range (N + 1)).filter
    (fun α => (∑ i : Fin 4, α i) ≤ N)
/-- Linear partial differential operator of order at most `N` on `ℝ⁴`. -/
structure LinearPDO (N : ℕ) where
  coeff : (Fin 4 → ℕ) → (Fin 4 → ℝ) → ℝ
  support_order : ∀ α, N < ∑ i : Fin 4, α i → ∀ x, coeff α x = 0
/-- Action `L f` of a linear partial differential operator. -/
noncomputable def LinearPDO.apply {N : ℕ} (L : LinearPDO N) (f : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  ∑ α ∈ multiIndices N, L.coeff α x * partialDeriv α f x
/-- Formal `L²` adjoint `(L* χ)(x) = ∑_α (-1)^{|α|} ∂^α (a_α χ)(x)`. -/
noncomputable def LinearPDO.formalAdjoint {N : ℕ} (L : LinearPDO N) (χ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  ∑ α ∈ multiIndices N,
    ((-1 : ℝ) ^ (∑ i : Fin 4, α i)) * partialDeriv α (fun y => L.coeff α y * χ y) x
/-- Predicate that `L` has exact order `N` on an open set `B` (at least one top-order coefficient
is nonzero somewhere on `B`). -/
def LinearPDO.HasExactOrderOn {N : ℕ} (L : LinearPDO N) (B : Set (Fin 4 → ℝ)) : Prop :=
  ∃ α ∈ multiIndices N, (∑ i : Fin 4, α i) = N ∧ ∃ x ∈ B, L.coeff α x ≠ 0
/-- Predicate that all coefficients of `L` are polynomials on `ℝ⁴`. -/
def LinearPDO.HasPolyCoeffs {N : ℕ} (L : LinearPDO N) : Prop :=
  ∀ α ∈ multiIndices N, ∃ p : MvPolynomial (Fin 4) ℝ, ∀ x, L.coeff α x = MvPolynomial.eval x p
/-- Predicate that all coefficients of `L` are continuous on `B`. -/
def LinearPDO.HasContinuousCoeffsOn {N : ℕ} (L : LinearPDO N) (B : Set (Fin 4 → ℝ)) : Prop :=
  ∀ α ∈ multiIndices N, ContinuousOn (L.coeff α) B
/-- Linear functional extracting the oblique coordinate `(x, y, z')` of `c = x e₁ + y e₂ + z' e₃`
as linear polynomials in `c = (c₀, c₁, c₂)` for a `TwoCycleConfig`. -/
noncomputable def obliqueCoordPoly (cfg : TwoCycleConfig) (k : Fin 3) : MvPolynomial (Fin 3) ℝ :=
  let d := cfg.d
  let s := 1 - d ^ 2
  let dualVec : Vec3 :=
    match k with
    | 0 => cfg.e1
    | 1 => s⁻¹ • (cfg.e2 - d • cfg.e3)
    | 2 => s⁻¹ • (cfg.e3 - d • cfg.e2)
  ∑ i : Fin 3, MvPolynomial.C (dualVec i) * MvPolynomial.X i
/-- The monic oblique quartic polynomial
`G(c) = (x² - a² - b² + y² + z'²)² - 4 (a² - y²)(b² - z'²)` vanishing on the two-cycle surface
(Theorem 3(2)). -/
noncomputable def twoCycleQuartic (cfg : TwoCycleConfig) : MvPolynomial (Fin 3) ℝ :=
  let px := obliqueCoordPoly cfg 0
  let py := obliqueCoordPoly cfg 1
  let pz := obliqueCoordPoly cfg 2
  let a2 := MvPolynomial.C (cfg.a ^ 2)
  let b2 := MvPolynomial.C (cfg.b ^ 2)
  (px ^ 2 - a2 - b2 + py ^ 2 + pz ^ 2) ^ 2 - MvPolynomial.C 4 * (a2 - py ^ 2) * (b2 - pz ^ 2)
/-! ## 4. Harish-Chandra `SO(2N+1)` Orbital Function and Radial Marginals (Section 4) -/
/-- Unnormalized spherical sinc function `j₀(u) = sin(u) / u` (`j₀(0) = 1`). -/
noncomputable def sincJ0 (u : ℝ) : ℝ :=
  if u = 0 then 1 else Real.sin u / u
/-- Vandermonde product `V(X) = ∏_{i < j} (X_j - X_i)`. -/
def vandermondeProd (N : ℕ) (X : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (X j - X i)
/-- Complete homogeneous symmetric polynomial `h_k(X)` in `N` variables. -/
def completeHomogSymm (N : ℕ) (k : ℕ) (X : Fin N → ℝ) : ℝ :=
  ∑ α ∈ (Fintype.piFinset fun _ : Fin N => Finset.range (k + 1)).filter
    (fun α => (∑ i : Fin N, α i) = k), ∏ i : Fin N, (X i) ^ (α i)
/-- Schur polynomial `s_μ(X)` via the Jacobi--Trudi determinant `det [h_{μ_i - i + j}(X)]`. -/
def schurPoly (N : ℕ) (μ : Fin N → ℕ) (X : Fin N → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin N =>
    let idx : ℤ := (μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
    if 0 ≤ idx then completeHomogSymm N idx.toNat X else 0)
/-- Type of weakly decreasing integer partitions of length `N`. -/
abbrev Partition (N : ℕ) := { μ : Fin N → ℕ // Antitone μ }
/-- Entire normalized spherical-sinc Harish-Chandra function `H_N(X, Y; t)` defined globally
(also for repeated entries and `t = 0`) by its convergent Cauchy--Binet Schur series
(Section 4.1, analytic continuation of Eq. (10)). -/
noncomputable def harishChandraH (N : ℕ) (X Y : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑' μ : Partition N,
    (∏ r : Fin N,
      ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
        (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ))) *
    ((-t ^ 2) ^ (∑ r : Fin N, μ.1 r)) *
    schurPoly N μ.1 X * schurPoly N μ.1 Y
/-- Invariant inner product `⟨B, D⟩ = -(1/2) tr(B D)` on real skew-symmetric matrices `𝔰𝔬(d)`. -/
noncomputable def skewInner {d : ℕ} (B D : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Matrix.trace (B * D)
/-- Block-diagonal skew-symmetric matrix `B_x ∈ 𝔰𝔬(2N+1)` with `N` planar `2×2` skew blocks
`[[0, -x_i], [x_i, 0]]` and one zero axis (Section 4.1). -/
def blockSkew (N : ℕ) (x : Fin N → ℝ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun i j =>
    if h : i.1 / 2 < N then
      if j.1 = 2 * (i.1 / 2) + 1 ∧ i.1 = 2 * (i.1 / 2) then -(x ⟨i.1 / 2, h⟩)
      else if i.1 = 2 * (i.1 / 2) + 1 ∧ j.1 = 2 * (i.1 / 2) then x ⟨i.1 / 2, h⟩
      else 0
    else 0
/-- `SO(d)` is a topological group under the subtype topology from `Matrix (Fin d) (Fin d) ℝ`. -/
instance instIsTopologicalGroupSO (d : ℕ) :
    IsTopologicalGroup (Matrix.specialOrthogonalGroup (Fin d) ℝ) where
  continuous_mul :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).matrix_mul
        (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv :=
    Continuous.subtype_mk (continuous_star.comp continuous_subtype_val) _
/-- `SO(d)` is compact: a closed set of matrices with entries in `[-1, 1]`. -/
instance instCompactSpaceSO (d : ℕ) : CompactSpace (Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  isCompact_iff_compactSpace.mp <|
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      ((isClosed_unitary (R := Matrix (Fin d) (Fin d) ℝ)).inter
        (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const))
      fun _ hA i _ j _ => abs_le.mp (entry_norm_bound_of_unitary hA.1 i j)
/-- Haar probability measure on `SO(d)` (Section 4.1). -/
noncomputable def haarSO (d : ℕ) : Measure (Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, ⟨1, isOpen_univ.interior_eq.ge (Set.mem_univ 1)⟩⟩
/-- Confluent Lagrange weight `d_i = ∏_{j ≠ i} (X_i - X_j)⁻¹` (Section 4.2, Eq. (13)). -/
noncomputable def confluentWeight {m : ℕ} (X : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  (∏ j ∈ Finset.univ.erase i, (X i - X j))⁻¹
/-- Positive-weight physical node index `2 i + 2` in `Fin (2 K + 1)` (`sgn(d_{2i+2}) = +1`). -/
def evenPosIdx {K : ℕ} (i : Fin K) : Fin (2 * K + 1) :=
  ⟨2 * i.1 + 2, Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 i.2)⟩
/-- Negative-weight physical node index `2 i + 1` in `Fin (2 K + 1)` (`sgn(d_{2i+1}) = -1`). -/
def oddNegIdx {K : ℕ} (i : Fin K) : Fin (2 * K + 1) :=
  ⟨2 * i.1 + 1, Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left i.2 Nat.two_pos)⟩
/-- One-coordinate marginal `p_η(s) = 2π ∫_{|s|}^∞ u η₀(u) du` of a radial 3D density
`η(v) = η₀(‖v‖)` (Theorem 5). -/
noncomputable def radialMarginal1D (η0 : ℝ → ℝ) (s : ℝ) : ℝ :=
  (2 * Real.pi) * ∫ u in Set.Ioi |s|, u * η0 u
/-! ## 5. Poisson Point Process Experiment and Minimax Framework (Section 5) -/
/-- Configuration space of finite event lists `(k, (E_1, α_1, δ_1), ..., (E_k, α_k, δ_k))`
for an inhomogeneous Poisson point process on `[T, U] × T²`. -/
abbrev PPPConfig := Σ k : ℕ, (Fin k → ℝ × ℝ × ℝ)
/-- Law of the Poisson point process with a finite intensity measure `Λ`: the event list has
length `k` with density `exp(-Λ(univ)) / k!` times the product measure `Λ^k`. -/
noncomputable def poissonLaw (Λ : Measure (ℝ × ℝ × ℝ)) : Measure PPPConfig :=
  ENNReal.ofReal (Real.exp (-(Λ Set.univ).toReal)) •
    Measure.sum (fun k : ℕ =>
      (ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹)) •
        Measure.map (fun x : Fin k → ℝ × ℝ × ℝ => (⟨k, x⟩ : PPPConfig))
          (Measure.pi fun _ : Fin k => Λ))
/-- Reference measure `dE ⊗ (dα / 2π) ⊗ (dδ / 2π)` on `[T, U] × [0, 2π]²`. -/
noncomputable def baseObsMeasure (T U : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Set.Icc T U)).prod
    ((ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc 0 (2 * Real.pi))).prod
      (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc 0 (2 * Real.pi))))
/-- Admissible uniformly bounded background class `ℬ` (stationary or additive periodic) containing
an interior positive constant plus all sufficiently small nonnegative stationary `L∞` increments
(Section 5). -/
structure BackgroundClass (M : ℝ → ℝ) (T U : ℝ) where
  carrier : Set (ℝ → ℝ → ℝ → ℝ)
  (Bmax Bbase δbg : ℝ)
  hBmax : 0 < Bmax
  hBbase : 0 < Bbase
  hδbg : 0 < δbg
  nonneg : ∀ B ∈ carrier, ∀ E α δ, 0 ≤ B E α δ ∧ B E α δ ≤ Bmax
  periodic : ∀ B ∈ carrier, AdditivePeriodicBg M T U B
  has_room : ∀ δB : ℝ → ℝ, Measurable δB →
    (∀ E, 0 ≤ δB E ∧ δB E ≤ δbg) →
    (fun E _ _ => Bbase + δB E) ∈ carrier
/-- Shared experimental setup for the separated and merging minimax theorems (Section 5). -/
structure MinimaxSetup where
  (a b0 : ℝ)
  (e1 e2 e3 : Vec3)
  (mN lamMin lamMax T U V : ℝ)
  p : ℝ × ℝ → ℝ
  A : ℝ × ℝ × ℝ → ℝ
  (pMin pMax AMin AMax : ℝ)
  Mclock : ℝ → ℝ
  bg : BackgroundClass Mclock T U
  ha : 0 < a
  hb0 : 0 < b0
  hb0_le : b0 ≤ 1
  he1 : ‖e1‖ = 1
  he2 : ‖e2‖ = 1
  he3 : ‖e3‖ = 1
  h12 : inner ℝ e1 e2 = 0
  h13 : inner ℝ e1 e3 = 0
  hd : |inner ℝ e2 e3| < 1
  hmN : 0 < mN
  hlamMin : 0 < lamMin
  hlam : lamMin < lamMax
  hlamMax : lamMax < 2 * mN
  hT : 0 ≤ T
  hTU : T < U
  hV : 0 < V
  hU_cover : lamMax * (V + a + b0) ^ 2 ≤ U
  hp_meas : Measurable p
  hpMin : 0 < pMin
  hp_bounds : ∀ α δ, pMin ≤ p (α, δ) ∧ p (α, δ) ≤ pMax
  hp_prob : (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
    ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ δ in (0 : ℝ)..(2 * Real.pi), p (α, δ) = 1
  hA_meas : Measurable A
  hAMin : 0 < AMin
  hA_bounds : ∀ E α δ, AMin ≤ A (E, α, δ) ∧ A (E, α, δ) ≤ AMax
  hMclock : SmoothDegreeOneLift Mclock
/-- Two-cycle configuration extracted from `MinimaxSetup` at daily speed `b > 0`. -/
def MinimaxSetup.toTwoCycle (S : MinimaxSetup) (b : ℝ) (hb : 0 < b) : TwoCycleConfig :=
  ⟨S.a, b, S.e1, S.e2, S.e3, S.ha, hb, S.he1, S.he2, S.he3, S.h12, S.h13, S.hd⟩
/-- Intensity measure `n p(α, δ) A(E, α, δ) R(E, α, δ) dE dα/(2π) dδ/(2π)` of the Poisson
experiment (Section 5). -/
noncomputable def poissonIntensity (S : MinimaxSetup) (b : ℝ) (hb : 0 < b) (n : ℝ)
    (ρ : Measure (ℝ × Vec3)) (B : ℝ → ℝ → ℝ → ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (baseObsMeasure S.T S.U).withDensity fun x =>
    ENNReal.ofReal (n * S.p (x.2.1, x.2.2) * S.A x *
      recoilSpectrumPhase B ρ (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2)
/-- Poisson point process probability measure `ℙ_{ρ, B}` for exposure `n` and daily speed `b`. -/
noncomputable def poissonObsMeasure (S : MinimaxSetup) (b : ℝ) (hb : 0 < b) (n : ℝ)
    (ρ : Measure (ℝ × Vec3)) (B : ℝ → ℝ → ℝ → ℝ) : Measure PPPConfig :=
  poissonLaw (poissonIntensity S b hb n ρ B)
/-- Always-visible support predicate (`q ≥ T` everywhere on support when `T > 0`). -/
def IsAlwaysVisible (S : MinimaxSetup) (b : ℝ) (hb : 0 < b) (ρ : Measure (ℝ × Vec3)) : Prop :=
  S.T = 0 ∨ ∀ᵐ p ∂ρ, ∀ α δ, S.T ≤ p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2
/-- Separated parameter class `𝒫_sep(K, γ, w_-, w_+)` (Section 5): exactly `K` distinct masses
with gap `≥ γ`, weights in `[w_-, w_+]`, compact velocity support in `{‖v‖ ≤ V}`, and
always-visible support when `T > 0`. -/
def SeparatedClass (S : MinimaxSetup) (K : ℕ) (γ wMin wMax b : ℝ) (hb : 0 < b) :
    Set (Measure (ℝ × Vec3)) :=
  { ρ | ∃ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3),
    ρ = finiteMixture lam vel ∧
    IsFiniteMixtureSpec S.lamMin S.lamMax S.V lam vel ∧
    (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) ∧
    (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) ∧
    IsAlwaysVisible S b hb ρ }
/-- Merging parameter class `𝒫_mrg(K, s_-, s_+)` (Section 5): at most `K` distinct masses in `I`,
total `ρ`-weight in `[s_-, s_+]`, compact velocity support, and always-visible when `T > 0`. -/
def MergingClass (S : MinimaxSetup) (K : ℕ) (sMin sMax b : ℝ) (hb : 0 < b) :
    Set (Measure (ℝ × Vec3)) :=
  { ρ | ∃ (k : ℕ) (_ : k ≤ K) (lam : Fin k → ℝ) (vel : Fin k → Measure Vec3),
    ρ = finiteMixture lam vel ∧
    IsFiniteMixtureSpec S.lamMin S.lamMax S.V lam vel ∧
    (ρ Set.univ).toReal ∈ Set.Icc sMin sMax ∧
    IsAlwaysVisible S b hb ρ }
/-- Normalized mass marginal `M / M(I)` of a finite nonzero joint measure `ρ` (Theorem 7). -/
noncomputable def normalizedMarginal (ρ : Measure (ℝ × Vec3)) : Measure ℝ :=
  (ρ Set.univ)⁻¹ • (ρ.map Prod.fst)
/-- Wasserstein-1 distance of probability measures on `ℝ` with finite first moment, in the dual
form of Kantorovich and Rubinstein (Theorem 7). -/
noncomputable def wasserstein1 (μ ν : Measure ℝ) : ℝ :=
  sSup { r : ℝ | ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| }
/-- Outer-shell envelope condition (Eq. (15)) guaranteeing room inside `V` and `U` for the
Harish-Chandra lower-bound constructions of Theorems 5--7. -/
def HasOuterShellRoom (S : MinimaxSetup) (K : ℕ) : Prop :=
  ∃ δ0 : ℝ, 0 < δ0 ∧
    let m : ℕ := 2 * K
    let H : ℝ := (m : ℝ) * Real.sqrt S.lamMax * Real.sqrt (S.a ^ 2 + S.b0 ^ 2)
    let J : ℝ := Real.sqrt S.lamMax * (S.a + S.b0)
    let L : ℝ := Real.sqrt S.T + H + J + δ0
    (L + δ0 + H) / Real.sqrt S.lamMin ≤ S.V ∧
    (L + δ0 + H + J) ^ 2 ≤ S.U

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
      0 < lamMin → lamMin < lamMax → 0 < V → 1 ≤ k → lamMax * (V + ‖c‖) ^ 2 ≤ U →
      IsCompactJointMeasure lamMin lamMax V ρ → IntegrableOn B (Set.Icc 0 U) volume →
      recoilMoment U k (fun E => recoilSpectrum B ρ E c) =
        recoilMoment U k B + ∫ p, (p.1 * ‖p.2 - c‖ ^ 2) ^ k ∂ρ) := by
  sorry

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
      0 < lamMin → lamMin < lamMax → 0 < V → lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      IsBivariateTrigUniquenessSet S → IsCompactJointMeasure lamMin lamMax V ρ₁ →
      IsCompactJointMeasure lamMin lamMax V ρ₂ → IntegrableOn B₁ (Set.Icc 0 U) volume →
      IntegrableOn B₂ (Set.Icc 0 U) volume →
      (∀ αδ ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioc 0 U)),
        recoilSpectrum B₁ ρ₁ E (twoCycleVel cfg αδ.1 αδ.2) =
        recoilSpectrum B₂ ρ₂ E (twoCycleVel cfg αδ.1 αδ.2)) →
      ρ₁.map Prod.fst = ρ₂.map Prod.fst) ∧
    (∀ (cfg : TwoCycleConfig) (lamMin lamMax V U : ℝ) (S : Set (ℝ × ℝ))
        (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
        (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3) (B₁ B₂ : ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      IsBivariateTrigUniquenessSet S → IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁ →
      IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂ → IntegrableOn B₁ (Set.Icc 0 U) volume →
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
        ν₁ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 ∧ ν₂ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 ∧
        ∀ (E α : ℝ), 0 < E →
          recoilSpectrum (fun _ => 0) ((Measure.dirac lam₁).prod ν₁) E
            (a • (Real.cos α • e1 + Real.sin α • e2)) =
          recoilSpectrum (fun _ => 0) ((Measure.dirac lam₂).prod ν₂) E
            (a • (Real.cos α • e1 + Real.sin α • e2))) := by
  sorry

/-- Theorem 2, additive periodic backgrounds with a smooth clock `M`, `M' > 0`, threshold `T = 0`. The
spectra are equal for almost every energy and phase pair.
(1) For finite joint measures with compact support the `λ`-marginals are equal.
(2) For finite mixtures the measures are equal, and so are the sums of the background terms, almost
everywhere in energy and phase.
(3) If `M'` is not constant: `A(M) > 1`, `D_M > 0`, for `k, κ ≥ 1` the residual is not zero and has the printed
lower bound, the functional of Eq. (4) returns each coefficient `0 < |l| ≤ k` of a trigonometric
polynomial of degree at most `k` and does not see `c + d g_κ`, and along `κ = k - q'` its operator
norm on continuous periodic functions is bounded by one constant for all large `k`. -/
theorem thm2_kepler_periodic_identifiability :
    (∀ (cfg : TwoCycleConfig) (M : ℝ → ℝ) (lamMin lamMax V U : ℝ)
        (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift M → IsCompactJointMeasure lamMin lamMax V ρ₁ →
      IsCompactJointMeasure lamMin lamMax V ρ₂ → AdditivePeriodicBg M 0 U B₁ →
      AdditivePeriodicBg M 0 U B₂ →
      (∀ᵐ p ∂(baseObsMeasure 0 U),
        recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      ρ₁.map Prod.fst = ρ₂.map Prod.fst) ∧
    (∀ (cfg : TwoCycleConfig) (M : ℝ → ℝ) (lamMin lamMax V U : ℝ)
        (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
        (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3)
        (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift M → IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁ →
      IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂ → AdditivePeriodicBg M 0 U B₁ →
      AdditivePeriodicBg M 0 U B₂ →
      (∀ᵐ p ∂(baseObsMeasure 0 U),
        recoilSpectrumPhase B₁ (finiteMixture lam₁ vel₁) (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ (finiteMixture lam₂ vel₂) (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂ ∧
      (∀ᵐ p ∂(baseObsMeasure 0 U), B₁ p.1 p.2.1 p.2.2 = B₂ p.1 p.2.1 p.2.2)) ∧
    (∀ (M : ℝ → ℝ), SmoothDegreeOneLift M → (∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂) →
      1 < clockA M ∧ 0 < clockDM M ∧ (∀ k κ : ℕ, 1 ≤ k → 1 ≤ κ →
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
  sorry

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
          IsCompactJointMeasure lamMin lamMax V ρ₁ → IsCompactJointMeasure lamMin lamMax V ρ₂ →
          (∀ k : ℕ, 1 ≤ k → IntegrableOn (fun E => E ^ ((k : ℝ) - 1 / 2) * B₁ E) (Set.Ioi 0) volume) →
          (∀ k : ℕ, 1 ≤ k → IntegrableOn (fun E => E ^ ((k : ℝ) - 1 / 2) * B₂ E) (Set.Ioi 0) volume) →
          (∀ c ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioi 0)),
            recoilSpectrum B₁ ρ₁ E c = recoilSpectrum B₂ ρ₂ E c) →
          ρ₁ = ρ₂) ↔
       (∀ G : MvPolynomial (Fin 3) ℝ, VanishesOnSet G S → G = 0))) ∧
    (∀ (lamMin lamMax V : ℝ) (S : Set Vec3) (G : MvPolynomial (Fin 3) ℝ)
        (B : Set (Fin 4 → ℝ)),
      0 < lamMin → lamMin < lamMax → 0 < V → G ≠ 0 → 1 ≤ G.totalDegree → VanishesOnSet G S →
      IsOpen B → B.Nonempty → (∀ x ∈ B, lamMin < x 0 ∧ x 0 < lamMax ∧ ‖(fromFin4 x).2‖ < V) →
      ∃ L_G : LinearPDO (2 * G.totalDegree),
        L_G.HasPolyCoeffs ∧ L_G.HasExactOrderOn B ∧
        (∀ (h : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ c ∈ S, ∀ x ∈ B,
          L_G.apply (fun y => h (y 0 * ‖(fromFin4 y).2 - c‖ ^ 2)) x = 0) ∧
        (∀ χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ B →
          (∫ x, L_G.formalAdjoint χ x = 0) ∧ (∀ c ∈ S, ∀ E : ℝ, 0 < E →
            ∫ x, recoilKernel E (x 0 * ‖(fromFin4 x).2 - c‖ ^ 2) * L_G.formalAdjoint χ x = 0)) ∧
        (∀ n : ℕ, ∃ χs : Fin n → (Fin 4 → ℝ) → ℝ,
          (∀ i, ContDiff ℝ (⊤ : ℕ∞) (χs i) ∧ HasCompactSupport (χs i) ∧ tsupport (χs i) ⊆ B) ∧
          LinearIndependent ℝ (fun i => L_G.formalAdjoint (χs i)))) ∧
    (∀ (cfg : TwoCycleConfig),
      (twoCycleQuartic cfg).totalDegree = 4 ∧ (twoCycleQuartic cfg) ≠ 0 ∧
      (∀ P : MvPolynomial (Fin 3) ℝ,
        VanishesOnSet P (Set.range fun p : ℝ × ℝ => twoCycleVel cfg p.1 p.2) ↔
          twoCycleQuartic cfg ∣ P) ∧
      (∀ (B : Set (Fin 4 → ℝ)) (N : ℕ) (L : LinearPDO N),
        IsOpen B → B.Nonempty → (∀ x ∈ B, 0 < x 0) →
        L.HasContinuousCoeffsOn B → L.HasExactOrderOn B → (∀ (h : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h →
          ∀ α δ : ℝ, ∀ x ∈ B,
            L.apply (fun y => h (y 0 * ‖(fromFin4 y).2 - twoCycleVel cfg α δ‖ ^ 2)) x = 0) →
        8 ≤ N)) ∧
    (∀ (m : ℕ) (cfgs : Fin m → TwoCycleConfig),
      ∃ G : MvPolynomial (Fin 3) ℝ, G ≠ 0 ∧
        VanishesOnSet G (⋃ i : Fin m, Set.range fun p : ℝ × ℝ => twoCycleVel (cfgs i) p.1 p.2)) ∧
    (∀ (φ : (Fin 3 → ℝ) → Vec3) (t0 : Fin 3 → ℝ),
      ContDiff ℝ 1 φ → (fderiv ℝ φ t0).IsInvertible →
      ∀ G : MvPolynomial (Fin 3) ℝ, VanishesOnSet G (Set.range φ) → G = 0) := by
  sorry

/-- Proposition 1, two-cycle model with additive periodic background, threshold `T = 0`.
(1) For finite joint measures with compact support equal spectra force equal `λ`-marginals and
equal background sums, almost everywhere in energy and phase.
(2) Fix a finite measure `M` on `[λ₋, λ₊]`. Equal spectra force equal joint measures among those
with marginal `M`, if and only if `M` does not dominate a positive multiple of Lebesgue measure on
any nonempty open interval in `[λ₋, λ₊]`, Eq. (7). -/
theorem prop1_fixed_marginal_fiber_dichotomy :
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V U : ℝ)
        (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock → IsCompactJointMeasure lamMin lamMax V ρ₁ →
      IsCompactJointMeasure lamMin lamMax V ρ₂ → AdditivePeriodicBg Mclock 0 U B₁ →
      AdditivePeriodicBg Mclock 0 U B₂ →
      (∀ᵐ p ∂(baseObsMeasure 0 U),
        recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      ρ₁.map Prod.fst = ρ₂.map Prod.fst ∧
      (∀ᵐ p ∂(baseObsMeasure 0 U), B₁ p.1 p.2.1 p.2.2 = B₂ p.1 p.2.1 p.2.2)) ∧
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V U : ℝ) (M : Measure ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock → IsFiniteMeasure M → M (Set.Icc lamMin lamMax)ᶜ = 0 →
      ((∀ (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
          IsCompactJointMeasure lamMin lamMax V ρ₁ → IsCompactJointMeasure lamMin lamMax V ρ₂ →
          ρ₁.map Prod.fst = M → ρ₂.map Prod.fst = M → AdditivePeriodicBg Mclock 0 U B₁ →
          AdditivePeriodicBg Mclock 0 U B₂ →
          (∀ᵐ p ∂(baseObsMeasure 0 U),
            recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
            recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
          ρ₁ = ρ₂) ↔
       ¬ ∃ (u v ε : ℝ), lamMin ≤ u ∧ u < v ∧ v ≤ lamMax ∧ 0 < ε ∧
          ENNReal.ofReal ε • volume.restrict (Set.Ioo u v) ≤ M)) := by
  sorry

/-- Theorem 4, energy window `[T, U]` with threshold `T > 0`, additive periodic backgrounds.
(1), (2) If all recoil endpoints `λ ‖v - c(α, δ)‖²` on the support are at least `T`, the
conclusions of Theorem 2 hold on `[T, U]`: equal `λ`-marginals, and for finite mixtures equal
measures and equal background sums.
(3), (4) Without this visibility: the marginals agree on `λ > T/(4C)`, and finite mixtures agree in
all species with `λ > T/(4C)`. Here `C = C₋`, or `C = C₊` if `M'` is not constant or both
backgrounds do not depend on the phases.
(5) If `λ (a + b)² < T`, a ball of velocities around zero gives no signal in `[T, U]` at any phase.
If `λ (a + b)² = T`, the velocity zero gives none in `(T, U]`. -/
theorem thm4_positive_threshold_recovery :
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U : ℝ)
        (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → 0 < T → T < U → lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock → IsCompactJointMeasure lamMin lamMax V ρ₁ →
      IsCompactJointMeasure lamMin lamMax V ρ₂ →
      (∀ᵐ p ∂ρ₁, ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) →
      (∀ᵐ p ∂ρ₂, ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) →
      AdditivePeriodicBg Mclock T U B₁ → AdditivePeriodicBg Mclock T U B₂ →
      (∀ᵐ p ∂(baseObsMeasure T U),
        recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      ρ₁.map Prod.fst = ρ₂.map Prod.fst) ∧
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U : ℝ)
        (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
        (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3)
        (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → 0 < T → T < U → lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock → IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁ →
      IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂ →
      (∀ᵐ p ∂(finiteMixture lam₁ vel₁), ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) →
      (∀ᵐ p ∂(finiteMixture lam₂ vel₂), ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) →
      AdditivePeriodicBg Mclock T U B₁ → AdditivePeriodicBg Mclock T U B₂ →
      (∀ᵐ p ∂(baseObsMeasure T U),
        recoilSpectrumPhase B₁ (finiteMixture lam₁ vel₁) (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ (finiteMixture lam₂ vel₂) (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      finiteMixture lam₁ vel₁ = finiteMixture lam₂ vel₂ ∧
      (∀ᵐ p ∂(baseObsMeasure T U), B₁ p.1 p.2.1 p.2.2 = B₂ p.1 p.2.1 p.2.2)) ∧
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U C : ℝ)
        (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → 0 < T → T < U → lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock →
      (C = cfg.Cminus ∨
        (C = cfg.Cplus ∧ (∃ α₁ α₂, deriv Mclock α₁ ≠ deriv Mclock α₂)) ∨
        (C = cfg.Cplus ∧ (∀ E α δ, B₁ E α δ = B₁ E 0 0 ∧ B₂ E α δ = B₂ E 0 0))) →
      IsCompactJointMeasure lamMin lamMax V ρ₁ → IsCompactJointMeasure lamMin lamMax V ρ₂ →
      AdditivePeriodicBg Mclock T U B₁ → AdditivePeriodicBg Mclock T U B₂ →
      (∀ᵐ p ∂(baseObsMeasure T U),
        recoilSpectrumPhase B₁ ρ₁ (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ ρ₂ (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      (ρ₁.map Prod.fst).restrict (Set.Ioi (T / (4 * C))) =
        (ρ₂.map Prod.fst).restrict (Set.Ioi (T / (4 * C)))) ∧
    (∀ (cfg : TwoCycleConfig) (Mclock : ℝ → ℝ) (lamMin lamMax V T U C : ℝ)
        (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
        (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3)
        (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
      0 < lamMin → lamMin < lamMax → 0 < V → 0 < T → T < U → lamMax * (V + cfg.a + cfg.b) ^ 2 ≤ U →
      SmoothDegreeOneLift Mclock →
      (C = cfg.Cminus ∨
        (C = cfg.Cplus ∧ (∃ α₁ α₂, deriv Mclock α₁ ≠ deriv Mclock α₂)) ∨
        (C = cfg.Cplus ∧ (∀ E α δ, B₁ E α δ = B₁ E 0 0 ∧ B₂ E α δ = B₂ E 0 0))) →
      IsFiniteMixtureSpec lamMin lamMax V lam₁ vel₁ →
      IsFiniteMixtureSpec lamMin lamMax V lam₂ vel₂ → AdditivePeriodicBg Mclock T U B₁ →
      AdditivePeriodicBg Mclock T U B₂ →
      (∀ᵐ p ∂(baseObsMeasure T U),
        recoilSpectrumPhase B₁ (finiteMixture lam₁ vel₁) (twoCycleVel cfg) p.1 p.2.1 p.2.2 =
        recoilSpectrumPhase B₂ (finiteMixture lam₂ vel₂) (twoCycleVel cfg) p.1 p.2.1 p.2.2) →
      (finiteMixture lam₁ vel₁).restrict { p : ℝ × Vec3 | T / (4 * C) < p.1 } =
        (finiteMixture lam₂ vel₂).restrict { p : ℝ × Vec3 | T / (4 * C) < p.1 }) ∧
    (∀ (cfg : TwoCycleConfig) (lam T U : ℝ),
      0 < lam → 0 < T → T < U → (lam * (cfg.a + cfg.b) ^ 2 < T →
        ∃ r : ℝ, 0 < r ∧ ∀ v ∈ Metric.ball (0 : Vec3) r, ∀ α δ : ℝ, ∀ E ∈ Set.Icc T U,
          recoilKernel E (lam * ‖v - twoCycleVel cfg α δ‖ ^ 2) = 0) ∧
      (T = lam * (cfg.a + cfg.b) ^ 2 →
        ∀ α δ : ℝ, ∀ E ∈ Set.Ioc T U,
          recoilKernel E (lam * ‖(0 : Vec3) - twoCycleVel cfg α δ‖ ^ 2) = 0)) := by
  sorry

/-- Section 4.1 and Lemma 1, orbital integral on `SO(2N+1)`, for nonnegative entries of `X` and `Y`.
(1) `H_N(X, Y; 0) = 1`, and for distinct entries and `t ≠ 0` the series `H_N` is the determinant
quotient of Eq. (10).
(2) `H_N(X, Y; t)` is the Haar integral of Eq. (11).
(3) For `N = 2K` with `Y = (A₀, …, A₀)` and for `N = 2K + 1` with `Y = (A₀, …, A₀, r²)` the
function `k ↦ H_N(X, Y; ‖k‖)` on `ℝ³` is the characteristic function of a rotation invariant
probability measure with the support bound of Eq. (12). -/
theorem lem1_harish_chandra_quaternionic_pencil :
    (∀ (N : ℕ) (X Y : Fin N → ℝ) (t : ℝ),
      1 ≤ N → (∀ i, 0 ≤ X i) → (∀ j, 0 ≤ Y j) → harishChandraH N X Y 0 = 1 ∧
      (Function.Injective X → Function.Injective Y → t ≠ 0 →
        harishChandraH N X Y t =
          Matrix.det (Matrix.of fun i j : Fin N => sincJ0 (t * Real.sqrt (X i * Y j))) /
            (vandermondeProd N X * vandermondeProd N Y *
              ∏ l : Fin N, ((-t ^ 2) ^ l.1 / (Nat.factorial (2 * l.1 + 1) : ℝ))))) ∧
    (∀ (N : ℕ) (X Y : Fin N → ℝ) (t : ℝ),
      1 ≤ N → (∀ i, 0 ≤ X i) → (∀ j, 0 ≤ Y j) →
      ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        Complex.exp (Complex.I * (t : ℂ) *
          (skewInner (O.1 * blockSkew N (fun i => Real.sqrt (X i)) * O.1.transpose)
            (blockSkew N (fun j => Real.sqrt (Y j))) : ℂ)) ∂(haarSO (2 * N + 1)) =
        (harishChandraH N X Y t : ℂ)) ∧
    (∀ (K : ℕ) (A0 r : ℝ), 1 ≤ K → 0 < A0 → 0 ≤ r →
      (∀ X : Fin (2 * K) → ℝ, (∀ i, 0 ≤ X i) →
        ∃ μ : Measure Vec3,
          IsProbabilityMeasure μ ∧
          (∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
            μ.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = μ) ∧
          μ (Metric.closedBall (0 : Vec3) (Real.sqrt A0 * ∑ i, Real.sqrt (X i)))ᶜ = 0 ∧
          ∀ k : Vec3,
            ∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂μ =
              (harishChandraH (2 * K) X (fun _ => A0) ‖k‖ : ℂ)) ∧
      (∀ X : Fin (2 * K + 1) → ℝ, (∀ i, 0 ≤ X i) →
        ∃ μ : Measure Vec3,
          IsProbabilityMeasure μ ∧
          (∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
            μ.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = μ) ∧
          μ (Metric.closedBall (0 : Vec3) (max (Real.sqrt A0) r * ∑ i, Real.sqrt (X i)))ᶜ = 0 ∧
          ∀ k : Vec3,
            ∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂μ =
              (harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) ‖k‖ : ℂ))) := by
  sorry

/-- Theorem 5, two nonnegative halos with `K` species each whose spectra almost agree.
(1) The alternating identity Eq. (13).
(2) For increasing nodes `0 = X₀ < X₁ < … < X_{2K}` with `X₁, …, X_{2K}` in `[λ₋, λ₊]`, and a
radial probability density `η₀(‖v‖)` of class `C^{2m+2}`, `m = 2K`, that vanishes outside the shell
`L < ‖v‖ < L + δ₀`, there are velocity measures with densities for both halos and a bounded
stationary background `B₀ ≥ 0`. Let `h > 0` and let `b₀` be at least the daily speed `b`. The weights
are `h |d_i|`, the supports obey Eq. (15). `D` is the
spectrum of the first halo with `B₀` minus the one of the second halo without background. It has
the form and the bound of Eq. (14), its moments of the orders below `m` vanish, and the one of
order `m` is `h (‖c‖² - a² - b²)^m`. For `T > 0` the same holds for the moments of the
orders 1 to `m` that are adjusted to `T`. The paper states Eq. (14) for every radial density with compact support, here it is in this
shell. -/
theorem thm5_almost_coincident_halos :
    (∀ (K : ℕ) (X : Fin (2 * K + 1) → ℝ) (A0 r t : ℝ),
      1 ≤ K → StrictMono X → (∀ i, 0 ≤ X i) → 0 < A0 → 0 ≤ r →
      ∑ i : Fin (2 * K + 1),
        confluentWeight X i *
          harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) t *
          sincJ0 (t * Real.sqrt (X i) * r) =
      ((-t ^ 2) ^ (2 * K) * (r ^ 2 - A0) ^ (2 * K) / (Nat.factorial (4 * K + 1) : ℝ)) *
        harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) t) ∧
    (∀ (K : ℕ) (cfg : TwoCycleConfig) (b0 lamMin lamMax h T δ0 U : ℝ)
        (X : Fin (2 * K + 1) → ℝ) (η0 : ℝ → ℝ),
      1 ≤ K → cfg.b ≤ b0 → 0 < lamMin → lamMin < lamMax → 0 < h → 0 ≤ T → 0 < δ0 →
      StrictMono X → X 0 = 0 → (∀ i : Fin (2 * K + 1), i ≠ 0 → X i ∈ Set.Icc lamMin lamMax) →
      let m : ℕ := 2 * K
      let A0 : ℝ := cfg.a ^ 2 + cfg.b ^ 2
      let H : ℝ := (m : ℝ) * Real.sqrt lamMax * Real.sqrt (cfg.a ^ 2 + b0 ^ 2)
      let J : ℝ := Real.sqrt lamMax * (cfg.a + b0)
      let L : ℝ := Real.sqrt T + H + J + δ0
      (L + δ0 + H + J) ^ 2 ≤ U → ContDiff ℝ (2 * m + 2) (fun v : Vec3 => η0 ‖v‖) → (∀ u, 0 ≤ η0 u) →
      (∀ u, u ≤ L ∨ L + δ0 ≤ u → η0 u = 0) → (∫ v : Vec3, η0 ‖v‖ = 1) →
      ∃ (velPos velNeg : Fin K → Measure Vec3)
          (B0 : ℝ → ℝ) (μRhs : ℝ → Measure Vec3),
        let lamPos : Fin K → ℝ := fun i => X (evenPosIdx i)
        let lamNeg : Fin K → ℝ := fun i => X (oddNegIdx i)
        (∀ i : Fin K, (velPos i Set.univ).toReal = h * |confluentWeight X (evenPosIdx i)| ∧
          (velNeg i Set.univ).toReal = h * |confluentWeight X (oddNegIdx i)|) ∧
        (∀ i : Fin K, velPos i ≪ (volume : Measure Vec3) ∧ velNeg i ≪ (volume : Measure Vec3)) ∧
        (∀ i : Fin K,
          velPos i (Metric.closedBall (0 : Vec3) ((L + δ0 + H) / Real.sqrt lamMin))ᶜ = 0 ∧
          velNeg i (Metric.closedBall (0 : Vec3) ((L + δ0 + H) / Real.sqrt lamMin))ᶜ = 0) ∧
        (∀ᵐ p ∂(finiteMixture lamPos velPos), ∀ α δ,
          Real.sqrt T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ∧
          Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ≤ L + δ0 + H + J) ∧
        (∀ᵐ p ∂(finiteMixture lamNeg velNeg), ∀ α δ,
          Real.sqrt T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ∧
          Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ≤ L + δ0 + H + J) ∧
        (∀ E, 0 ≤ B0 E ∧ B0 E ≤ h * lamMin⁻¹ ^ m * (2 * sSup (Set.range (radialMarginal1D η0)))) ∧
        (∀ r ≥ 0, IsProbabilityMeasure (μRhs r) ∧
          ∀ k : Vec3, ∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂(μRhs r) =
            (harishChandraH (m + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) ‖k‖ : ℂ)) ∧
        (∀ α δ : ℝ,
          let c := twoCycleVel cfg α δ
          let r := ‖c‖
          let D : ℝ → ℝ := fun E =>
            recoilSpectrum B0 (finiteMixture lamPos velPos) E c -
            recoilSpectrum (fun _ => 0) (finiteMixture lamNeg velNeg) E c
          (∀ E : ℝ, 0 < E →
            D E = (2 * h * (r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
              ∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r) ∧
            |D E| ≤ 2 * h * (2 * cfg.a * cfg.b) ^ m *
              sSup (Set.range fun s => |iteratedDeriv (2 * m) (radialMarginal1D η0) s|) /
                (Nat.factorial (2 * m + 1) : ℝ)) ∧
          (∀ j : ℕ, j < m → recoilMoment U j D = 0) ∧ recoilMoment U m D = h * (r ^ 2 - A0) ^ m ∧
          (0 < T →
            (∀ j : ℕ, 1 ≤ j → j < m →
              recoilMoment U j D - T * recoilMoment U (j - 1) D = 0) ∧
            recoilMoment U m D - T * recoilMoment U (m - 1) D = h * (r ^ 2 - A0) ^ m))) := by
  sorry

/-- Theorem 6, minimax rate for `K` masses with gap at least `γ` and weights in `[w₋, w₊]`, for the
Poisson experiment with exposure `n`, phase density `p`, efficiency `A` and background class `ℬ`.
For `T > 0` all species are always visible. The constants do not depend on `n > 0` and
`0 < b ≤ b₀`.
(1) There are estimators of `(λ₁, …, λ_K)` and of the masses `(m₁, …, m_K)` with expected maximum
error at most `C_up min(1, n^(-1/2) b^(-2K))`, for all halos and backgrounds of the class.
(2) If `K` interior points with gaps larger than `γ` exist and the envelope condition Eq. (15)
holds, every measurable estimator of either vector has expected error at least
`c_lo min(1, n^(-1/2) b^(-2K))` for some halo and background of the class. -/
theorem thm6_minimax_separated_masses
    (S : MinimaxSetup) (K : ℕ) (γ wMin wMax : ℝ)
    (hK : 1 ≤ K) (hγ : 0 < γ) (hwMin : 0 < wMin) (hw : wMin < wMax) :
    (∃ C_up : ℝ, 0 < C_up ∧
      ∀ (n b : ℝ) (hn : 0 < n) (hb : 0 < b) (hb_le : b ≤ S.b0),
        ∃ (lamHat mHat : PPPConfig → (Fin K → ℝ)),
          Measurable lamHat ∧ Measurable mHat ∧
          ∀ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
            IsFiniteMixtureSpec S.lamMin S.lamMax S.V lam vel →
            (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) →
            (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) →
            IsAlwaysVisible S b hb (finiteMixture lam vel) → B ∈ S.bg.carrier →
            let rate := min 1 (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)
            (∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam)
              ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B) ≤
                ENNReal.ofReal (C_up * rate)) ∧
            (∫⁻ ω, ENNReal.ofReal (dist (mHat ω) (fun i => massOfLambda S.mN (lam i)))
              ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B) ≤
                ENNReal.ofReal (C_up * rate))) ∧
    ((∃ x : Fin K → ℝ,
        (∀ i, S.lamMin < x i ∧ x i < S.lamMax) ∧ (∀ i j : Fin K, i < j → x i + γ < x j)) →
      HasOuterShellRoom S K → ∃ c_lo : ℝ, 0 < c_lo ∧
        ∀ (n b : ℝ) (hn : 0 < n) (hb : 0 < b) (hb_le : b ≤ S.b0),
          let rate := min 1 (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)
          (∀ lamHat : PPPConfig → (Fin K → ℝ), Measurable lamHat →
            ∃ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
              IsFiniteMixtureSpec S.lamMin S.lamMax S.V lam vel ∧
              (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) ∧
              (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) ∧
              IsAlwaysVisible S b hb (finiteMixture lam vel) ∧ B ∈ S.bg.carrier ∧
              ENNReal.ofReal (c_lo * rate) ≤
                ∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam)
                  ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B)) ∧
          (∀ mHat : PPPConfig → (Fin K → ℝ), Measurable mHat →
            ∃ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
              IsFiniteMixtureSpec S.lamMin S.lamMax S.V lam vel ∧
              (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) ∧
              (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) ∧
              IsAlwaysVisible S b hb (finiteMixture lam vel) ∧ B ∈ S.bg.carrier ∧
              ENNReal.ofReal (c_lo * rate) ≤
                ∫⁻ ω, ENNReal.ofReal (dist (mHat ω) (fun i => massOfLambda S.mN (lam i)))
                  ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B))) := by
  sorry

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
      ∀ (n b : ℝ) (hn : 0 < n) (hb : 0 < b) (hb_le : b ≤ S.b0),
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
        ∀ (n b : ℝ) (hn : 0 < n) (hb : 0 < b) (hb_le : b ≤ S.b0),
          let rate := min 1 ((n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) ^
            ((1 : ℝ) / (2 * (K : ℝ) - 1)))
          ∀ MBarHat : PPPConfig → Measure ℝ,
            (∀ ω, IsProbabilityMeasure (MBarHat ω) ∧ Integrable (fun x : ℝ => x) (MBarHat ω)) →
            (∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x : ℝ => x) μ →
              Measurable (fun ω => wasserstein1 (MBarHat ω) μ)) →
            ∃ ρ ∈ MergingClass S K sMin sMax b hb, ∃ B ∈ S.bg.carrier,
              ENNReal.ofReal (c_lo * rate) ≤
                ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) (normalizedMarginal ρ))
                  ∂(poissonObsMeasure S b hb n ρ B)) := by
  sorry

end DarkMatterRotation
