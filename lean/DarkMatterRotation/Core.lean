/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Core Definitions for `DarkMatterRotation`

Shared definitions for the Lean 4 formalization of
*Earth's Rotation Breaks the Dark-Matter Mass--Velocity Degeneracy* (`v1.12`):

- Section 2: Physical mass-to-kinematic-scale map `lambdaOfMass`, inverse `massOfLambda`,
  recoil kernel `recoilKernel`, divided recoil spectrum `recoilSpectrum` / `recoilSpectrumPhase`,
  weighted recoil moment `recoilMoment`, compact joint measures `IsCompactJointMeasure`,
  and finite mass mixtures `finiteMixture`;
- Section 3.1--3.2: Two-cycle velocity locus `TwoCycleConfig`, `twoCycleVel`, bivariate
  trigonometric uniqueness sets `IsBivariateTrigUniquenessSet`, smooth degree-one orbital clocks
  `SmoothDegreeOneLift`, additive periodic backgrounds `AdditivePeriodicBg`, and oblique Keplerian
  Fourier projection `keplerProj`;
- Section 3.3: Coordinate partial derivatives `partialDeriv`, finite-order linear PDE operators
  `LinearPDO` and formal adjoints `LinearPDO.formalAdjoint`, and the oblique two-cycle vanishing
  quartic `twoCycleQuartic`;
- Section 4: Complete homogeneous symmetric polynomials `completeHomogSymm`, Jacobi--Trudi Schur
  polynomials `schurPoly`, entire normalized spherical-sinc Harish-Chandra function
  `harishChandraH`, skew-symmetric Lie algebra inner product `skewInner` and block-diagonal normal
  form `blockSkew`, normalized Haar measure `haarSO` on `SO(d)`, and 1D radial marginal `radialMarginal1D`;
- Section 5: Inhomogeneous Poisson point process configuration space `PPPConfig`, law `poissonLaw`,
  background class `BackgroundClass`, separated and merging parameter classes `SeparatedClass` and
  `MergingClass`, and Kantorovich--Rubinstein 1-Wasserstein distance `wasserstein1`.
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

/-- Inverse map `m(λ)` recovering dark-matter mass from `λ ∈ (0, 2 m_N)` for known target
nuclear mass `m_N > 0`. -/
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

/-- Phase-indexed divided differential recoil rate `R(E, α, δ) = B(E, α, δ) + ∫ K(E, λ ‖v - c(α, δ)‖²) dρ`
allowing phase-dependent backgrounds on self-intersecting velocity surfaces (Section 2 & 3.2). -/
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
  a : ℝ
  b : ℝ
  e1 : Vec3
  e2 : Vec3
  e3 : Vec3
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

/-- Fourth-order clock regularity constant `D_M = (2π)⁻¹ ∫_0^{2π} ((M')⁴ + (M'')²) dα` (Theorem 2). -/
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
(including speed collisions and `t = 0`) by its absolutely convergent Cauchy--Binet Schur
series (Section 4.1, Eq. (6)). -/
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

/-- `SO(d)` is compact (closed and bounded inside `Matrix (Fin d) (Fin d) ℝ`). -/
instance instCompactSpaceSO (d : ℕ) :
    CompactSpace (Matrix.specialOrthogonalGroup (Fin d) ℝ) := by
  have hClosed : IsClosed (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) := by
    have h1 : IsClosed {A : Matrix (Fin d) (Fin d) ℝ | A * A.transpose = 1} :=
      isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
    have h2 : IsClosed {A : Matrix (Fin d) (Fin d) ℝ | A.det = 1} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    convert h1.inter h2 using 1
    ext A
    simp [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have hSub : (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ⊆
      Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)) := by
    intro A hA i _ j _
    have hRow : (A * star A) i i = 1 := by
      have hMul : A * star A = 1 := hA.1.2
      rw [hMul, Matrix.one_apply_eq]
    have hSq : (A i j) ^ 2 ≤ 1 := by
      rw [← hRow, Matrix.mul_apply]
      have hterm : (A i j) ^ 2 = A i j * (star A) j i := by
        simp [sq, Matrix.star_apply]
      rw [hterm]
      exact Finset.single_le_sum (f := fun k => A i k * (star A) k i)
        (fun k _ => by simp only [Matrix.star_apply, star_trivial]; exact mul_self_nonneg _)
        (Finset.mem_univ j)
    exact ⟨by nlinarith, by nlinarith⟩
  have hCompactSet : IsCompact (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hClosed hSub
  exact isCompact_iff_compactSpace.mp hCompactSet

/-- Normalized Haar probability measure on `SO(d)` (Section 4.1). -/
noncomputable def haarSO (d : ℕ) : Measure (Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Confluent Lagrange weight `d_i = ∏_{j ≠ i} (X_i - X_j)⁻¹` (Section 4.2, Eq. (9)). -/
noncomputable def confluentWeight {m : ℕ} (X : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  (∏ j ∈ Finset.univ.erase i, (X i - X j))⁻¹

/-- Positive-weight physical node index `2 i + 2` in `Fin (2 K + 1)` (`sgn(d_{2i+2}) = +1`). -/
def evenPosIdx {K : ℕ} (i : Fin K) : Fin (2 * K + 1) :=
  ⟨2 * i.1 + 2, by omega⟩

/-- Negative-weight physical node index `2 i + 1` in `Fin (2 K + 1)` (`sgn(d_{2i+1}) = -1`). -/
def oddNegIdx {K : ℕ} (i : Fin K) : Fin (2 * K + 1) :=
  ⟨2 * i.1 + 1, by omega⟩

/-- One-coordinate marginal `p_η(s) = 2π ∫_{|s|}^∞ u η₀(u) du` of a radial 3D density
`η(v) = η₀(‖v‖)` (Theorem 5). -/
noncomputable def radialMarginal1D (η0 : ℝ → ℝ) (s : ℝ) : ℝ :=
  (2 * Real.pi) * ∫ u in Set.Ioi |s|, u * η0 u

/-! ## 5. Poisson Point Process Experiment and Minimax Framework (Section 5) -/

/-- Configuration space of finite event lists `(k, (E_1, α_1, δ_1), ..., (E_k, α_k, δ_k))`
for an inhomogeneous Poisson point process on `[T, U] × T²`. -/
abbrev PPPConfig := Σ k : ℕ, (Fin k → ℝ × ℝ × ℝ)

/-- Inhomogeneous Poisson point process probability law with finite intensity measure `Λ`. -/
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
  Bmax : ℝ
  Bbase : ℝ
  δbg : ℝ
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
  a : ℝ
  b0 : ℝ
  e1 : Vec3
  e2 : Vec3
  e3 : Vec3
  mN : ℝ
  lamMin : ℝ
  lamMax : ℝ
  T : ℝ
  U : ℝ
  V : ℝ
  p : ℝ × ℝ → ℝ
  A : ℝ × ℝ × ℝ → ℝ
  pMin : ℝ
  pMax : ℝ
  AMin : ℝ
  AMax : ℝ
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
def MinimaxSetup.toTwoCycle (S : MinimaxSetup) (b : ℝ) (hb : 0 < b) : TwoCycleConfig where
  a := S.a
  b := b
  e1 := S.e1
  e2 := S.e2
  e3 := S.e3
  ha := S.ha
  hb := hb
  he1 := S.he1
  he2 := S.he2
  he3 := S.he3
  h12 := S.h12
  h13 := S.h13
  hd := S.hd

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

/-- Normalized mass marginal `M̄ = M / M(I)` of a joint measure `ρ` (Theorem 7). -/
noncomputable def normalizedMarginal (ρ : Measure (ℝ × Vec3)) : Measure ℝ :=
  (ρ Set.univ)⁻¹ • (ρ.map Prod.fst)

/-- One-dimensional Kantorovich--Rubinstein Wasserstein-1 distance between probability measures
on `ℝ` (Theorem 7). -/
noncomputable def wasserstein1 (μ ν : Measure ℝ) : ℝ :=
  sSup { r : ℝ | ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| }

/-- Outer-shell envelope condition (Eq. (11)) guaranteeing room inside `V` and `U` for the
Harish-Chandra lower-bound constructions of Theorems 5--7. -/
def HasOuterShellRoom (S : MinimaxSetup) (K : ℕ) : Prop :=
  ∃ δ0 : ℝ, 0 < δ0 ∧
    let m : ℕ := 2 * K
    let H : ℝ := (m : ℝ) * Real.sqrt S.lamMax * Real.sqrt (S.a ^ 2 + S.b0 ^ 2)
    let J : ℝ := Real.sqrt S.lamMax * (S.a + S.b0)
    let L : ℝ := Real.sqrt S.T + H + J + δ0
    (L + δ0 + H) / Real.sqrt S.lamMin ≤ S.V ∧
    (L + δ0 + H + J) ^ 2 ≤ S.U

end DarkMatterRotation
