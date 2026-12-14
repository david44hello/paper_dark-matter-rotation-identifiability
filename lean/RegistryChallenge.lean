/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Earth's Rotation Breaks the Dark-Matter Mass–Velocity Degeneracy

Zero-custom-definition (`definition_names: []`) standalone pure-Mathlib specification of all core
analytical theorems of *Earth's Rotation Breaks the Dark-Matter Mass–Velocity Degeneracy*
(Zenodo Concept DOI `10.5281/zenodo.25181465`):

1. **Theorems 1 & 2 (Two-Cycle Identifiability, Annual-Only Negative Control & Keplerian Periodic
   Backgrounds):** Full `K`-species mass, 3D velocity-measure, and stationary background recovery
   on any bivariate trigonometric uniqueness set `S ⊆ ℝ²`; annual-only (`b = 0`) negative control
   (Remark 1); full finite-mixture and additive periodic background recovery under arbitrary smooth
   degree-one orbital clocks `M`; and oblique projection `L_{k,κ,l}` recovery, Parseval tail lower
   bound, and uniform `O_M(1)` fixed-deficit operator norm.
2. **Theorem 3 & Proposition 1 (Algebraic-Surface & Fixed-Marginal Fiber Dichotomies):** Exact
   moment-identifiability dichotomy iff no nonzero `G ∈ ℝ[c₀, c₁, c₂]` vanishes on `S`, quartic
   ideal generation on the two-cycle surface, `C¹` 3-cycle escape, and fixed-marginal fiber
   injectivity dichotomy (`M` dominates no `ε · 1_J dλ`).
3. **Theorem 4 (Positive Energy Thresholds):** Unrestricted Chebyshev–Stieltjes recovery of the
   mass marginal above `λ > T / (4 C)` and the hidden-origin zero-signal barrier for `T > λ(a+b)²`.
4. **Lemma 1 & Theorem 5 (`SO(2N+1)` Harish-Chandra Orbital Integral & `O(h b^{2K})` Twins):**
   Cauchy–Binet determinant identity for `H_N`, unconditional type-`B_N` `SO(2N+1)` Harish-Chandra
   orbital integral, confluent alternating identity, and physically nonnegative `K`-species halo
   pairs with `O(h b^{2K})` uniform spectrum agreement and `2K`-th leading moment cancellation.
5. **Theorems 6 & 7 (Sharp Minimax Rates):** Matching `ℓ_∞` rates `Θ(min(1, n^{-1/2} b^{-2K}))`
   over separated mixtures `𝒫_sep` and Wasserstein-1 rates
   `Θ(min(1, (n^{-1/2} b^{-2K})^{1/(2K-1)}))` over merging mixtures `𝒫_mrg` (uniform `p = A = 1`).

Scope boundary: companion offline CPU numerical replay tables remain outside this target.
-/

@[expose] public section

namespace DarkMatterRotationTarget

open scoped InnerProductSpace BigOperators
open MeasureTheory

theorem dark_matter_rotation_core_theorems :
    let Vec3 : Type := EuclideanSpace ℝ (Fin 3)
    let massOfLambda : ℝ → ℝ → ℝ := fun mN lam => let s := Real.sqrt (lam / (2 * mN)); mN * s / (1 - s)
    let recoilKernel : ℝ → ℝ → ℝ := fun E q => if 0 < q ∧ 0 < E ∧ E ≤ q then (Real.sqrt q)⁻¹ else 0
    let recoilSpec : (ℝ → ℝ) → Measure (ℝ × Vec3) → ℝ → Vec3 → ℝ :=
      fun B ρ E c => B E + ∫ p, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2) ∂ρ
    let recoilSpecPh : (ℝ → ℝ → ℝ → ℝ) → Measure (ℝ × Vec3) → (ℝ → ℝ → Vec3) → ℝ → ℝ → ℝ → ℝ :=
      fun B ρ c E α δ => B E α δ + ∫ p, recoilKernel E (p.1 * ‖p.2 - c α δ‖ ^ 2) ∂ρ
    let recoilMoment : ℝ → ℕ → (ℝ → ℝ) → ℝ :=
      fun U k R => ((k : ℝ) + 1 / 2) * ∫ E in (0 : ℝ)..U, E ^ ((k : ℝ) - 1 / 2) * R E
    let twoCycleVel : ℝ → ℝ → Vec3 → Vec3 → Vec3 → ℝ → ℝ → Vec3 :=
      fun a b e1 e2 e3 α δ => a • (Real.cos α • e1 + Real.sin α • e2) + b • (Real.cos δ • e1 + Real.sin δ • e3)
    let baseObs : ℝ → ℝ → Measure (ℝ × ℝ × ℝ) := fun T U => (volume.restrict (Set.Icc T U)).prod
      ((ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc 0 (2 * Real.pi))).prod
        (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc 0 (2 * Real.pi))))
    let finiteMix : ∀ {K : ℕ}, (Fin K → ℝ) → (Fin K → Measure Vec3) → Measure (ℝ × Vec3) :=
      fun {_} lam vel => ∑ j, (Measure.dirac (lam j)).prod (vel j)
    let isCompact : ℝ → ℝ → ℝ → Measure (ℝ × Vec3) → Prop :=
      fun lamMin lamMax V ρ => IsFiniteMeasure ρ ∧ ρ ((Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V)ᶜ) = 0
    let isFinMix : ℝ → ℝ → ℝ → ∀ {K : ℕ}, (Fin K → ℝ) → (Fin K → Measure Vec3) → Prop :=
      fun lamMin lamMax V {_} lam vel => StrictMono lam ∧ (∀ j, lam j ∈ Set.Icc lamMin lamMax) ∧
        (∀ j, IsFiniteMeasure (vel j)) ∧ (∀ j, vel j Set.univ ≠ 0) ∧ (∀ j, vel j (Metric.closedBall (0 : Vec3) V)ᶜ = 0)
    let isTwoCycle : ℝ → ℝ → Vec3 → Vec3 → Vec3 → Prop :=
      fun a b e1 e2 e3 => 0 < a ∧ 0 < b ∧ ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ ‖e3‖ = 1 ∧
        inner ℝ e1 e2 = 0 ∧ inner ℝ e1 e3 = 0 ∧ |inner ℝ e2 e3| < 1
    let isSmoothLift : (ℝ → ℝ) → Prop :=
      fun M => ContDiff ℝ (⊤ : ℕ∞) M ∧ (∀ α, M (α + 2 * Real.pi) = M α + 2 * Real.pi) ∧ (∀ α, 0 < deriv M α)
    let isAddPerBg : (ℝ → ℝ) → ℝ → ℝ → (ℝ → ℝ → ℝ → ℝ) → Prop := fun M T U B =>
      ∃ (B0 : ℝ → ℝ) (Ba Bs Bm : ℝ → ℝ → ℝ), (∀ E α δ, B E α δ = B0 E + Ba E α + Bs E δ + Bm E (δ - M α)) ∧
        (∀ E α, Ba E (α + 2 * Real.pi) = Ba E α) ∧ (∀ E δ, Bs E (δ + 2 * Real.pi) = Bs E δ) ∧
        (∀ E φ, Bm E (φ + 2 * Real.pi) = Bm E φ) ∧ IntegrableOn B0 (Set.Icc T U) volume ∧
        IntegrableOn (fun p : ℝ × ℝ => Ba p.1 p.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume ∧
        IntegrableOn (fun p : ℝ × ℝ => Bs p.1 p.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume ∧
        IntegrableOn (fun p : ℝ × ℝ => Bm p.1 p.2) (Set.Icc T U ×ˢ Set.Icc 0 (2 * Real.pi)) volume
    let fCoeff : (ℝ → ℂ) → ℤ → ℂ := fun f l =>
      (2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), f α * Complex.exp (-Complex.I * (l : ℂ) * (α : ℂ))
    let l2NormSq : (ℝ → ℂ) → ℝ := fun u => (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), ‖u α‖ ^ 2
    let clockHarm : (ℝ → ℝ) → ℕ → ℝ → ℂ := fun M κ α => Complex.exp (-Complex.I * (κ : ℂ) * (M α : ℂ))
    let clockRes : (ℝ → ℝ) → ℕ → ℕ → ℝ → ℂ := fun M k κ α => clockHarm M κ α -
      ∑ l ∈ Finset.Icc (-(k : ℤ)) k, fCoeff (clockHarm M κ) l * Complex.exp (Complex.I * (l : ℂ) * (α : ℂ))
    let keplerProj : (ℝ → ℝ) → ℕ → ℕ → ℤ → (ℝ → ℂ) → ℂ := fun M k κ l Y => fCoeff Y l -
      fCoeff (clockHarm M κ) l * (((2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (clockRes M k κ α) * Y α) / (l2NormSq (clockRes M k κ) : ℂ))
    let vanishesOn : MvPolynomial (Fin 3) ℝ → Set Vec3 → Prop :=
      fun G S => ∀ c ∈ S, MvPolynomial.eval (fun i : Fin 3 => c i) G = 0
    let sincJ0 : ℝ → ℝ := fun u => if u = 0 then 1 else Real.sin u / u
    let hSymm : (N : ℕ) → ℕ → (Fin N → ℝ) → ℝ := fun N k X =>
      ∑ α ∈ (Fintype.piFinset fun _ : Fin N => Finset.range (k + 1)).filter (fun α => (∑ i : Fin N, α i) = k),
        ∏ i : Fin N, (X i) ^ (α i)
    let schur : (N : ℕ) → (Fin N → ℕ) → (Fin N → ℝ) → ℝ := fun N μ X => Matrix.det (Matrix.of fun i j : Fin N =>
      let idx : ℤ := (μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ); if 0 ≤ idx then hSymm N idx.toNat X else 0)
    let harishH : (N : ℕ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ := fun N X Y t =>
      ∑' μ : { μ : Fin N → ℕ // Antitone μ }, (∏ r : Fin N, ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
        (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ))) *
        ((-t ^ 2) ^ (∑ r : Fin N, μ.1 r)) * schur N μ.1 X * schur N μ.1 Y
    let blockSkew : (N : ℕ) → (Fin N → ℝ) → Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ := fun N x =>
      Matrix.of fun i j => if h : i.1 / 2 < N then
        if j.1 = 2 * (i.1 / 2) + 1 ∧ i.1 = 2 * (i.1 / 2) then -(x ⟨i.1 / 2, h⟩)
        else if i.1 = 2 * (i.1 / 2) + 1 ∧ j.1 = 2 * (i.1 / 2) then x ⟨i.1 / 2, h⟩ else 0 else 0
    let radialMarg : (ℝ → ℝ) → ℝ → ℝ := fun η0 s => (2 * Real.pi) * ∫ u in Set.Ioi |s|, u * η0 u
    let poissonLaw : Measure (ℝ × ℝ × ℝ) → Measure (Σ k : ℕ, Fin k → ℝ × ℝ × ℝ) := fun Λ =>
      ENNReal.ofReal (Real.exp (-(Λ Set.univ).toReal)) • Measure.sum (fun k : ℕ =>
        (ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹)) •
          Measure.map (fun x : Fin k → ℝ × ℝ × ℝ => (⟨k, x⟩ : Σ k : ℕ, Fin k → ℝ × ℝ × ℝ)) (Measure.pi fun _ : Fin k => Λ))
    let wasserstein1 : Measure ℝ → Measure ℝ → ℝ := fun μ ν =>
      sSup { r : ℝ | ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| }
    -- (1) Theorems 1 & 2: Two-cycle K-species identifiability, b = 0 negative control,
    --     additive periodic background elimination, and oblique Keplerian projection L_{k,κ,l}
    ((∀ (a b lamMin lamMax V U : ℝ) (e1 e2 e3 : Vec3) (S : Set (ℝ × ℝ))
        (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
        (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3) (B₁ B₂ : ℝ → ℝ),
        isTwoCycle a b e1 e2 e3 → 0 < lamMin → lamMin < lamMax → 0 < V → lamMax * (V + a + b) ^ 2 ≤ U →
        (∀ (N : ℕ) (c : ℤ × ℤ → ℂ), (∀ αδ ∈ S, ∑ p ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N,
            c p * Complex.exp (Complex.I * ((p.1 : ℂ) * (αδ.1 : ℂ) + (p.2 : ℂ) * (αδ.2 : ℂ))) = 0) →
          ∀ p ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N, c p = 0) →
        isFinMix lamMin lamMax V lam₁ vel₁ → isFinMix lamMin lamMax V lam₂ vel₂ →
        IntegrableOn B₁ (Set.Icc 0 U) volume → IntegrableOn B₂ (Set.Icc 0 U) volume →
        (∀ αδ ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioc 0 U)),
          recoilSpec B₁ (finiteMix lam₁ vel₁) E (twoCycleVel a b e1 e2 e3 αδ.1 αδ.2) =
          recoilSpec B₂ (finiteMix lam₂ vel₂) E (twoCycleVel a b e1 e2 e3 αδ.1 αδ.2)) →
        finiteMix lam₁ vel₁ = finiteMix lam₂ vel₂ ∧
        (∃ hK : K₁ = K₂, ∀ j : Fin K₁, lam₁ j = lam₂ (j.cast hK) ∧ vel₁ j = vel₂ (j.cast hK)) ∧
        B₁ =ᵐ[volume.restrict (Set.Ioc 0 U)] B₂) ∧
     (∀ (a lam₁ lam₂ V : ℝ) (e1 e2 : Vec3), 0 < a → 0 < lam₁ → lam₁ < lam₂ → a * Real.sqrt (lam₂ / lam₁) ≤ V →
        ‖e1‖ = 1 → ‖e2‖ = 1 → inner ℝ e1 e2 = 0 →
        ∃ (ν₁ ν₂ : Measure Vec3), IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
          ν₁ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 ∧ ν₂ (Metric.closedBall (0 : Vec3) V)ᶜ = 0 ∧
          ∀ (E α : ℝ), 0 < E →
            recoilSpec (fun _ => 0) ((Measure.dirac lam₁).prod ν₁) E (a • (Real.cos α • e1 + Real.sin α • e2)) =
            recoilSpec (fun _ => 0) ((Measure.dirac lam₂).prod ν₂) E (a • (Real.cos α • e1 + Real.sin α • e2))) ∧
     (∀ (a b lamMin lamMax V U : ℝ) (e1 e2 e3 : Vec3) (M : ℝ → ℝ)
        (K₁ K₂ : ℕ) (lam₁ : Fin K₁ → ℝ) (vel₁ : Fin K₁ → Measure Vec3)
        (lam₂ : Fin K₂ → ℝ) (vel₂ : Fin K₂ → Measure Vec3) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
        isTwoCycle a b e1 e2 e3 → 0 < lamMin → lamMin < lamMax → 0 < V → lamMax * (V + a + b) ^ 2 ≤ U →
        isSmoothLift M → isFinMix lamMin lamMax V lam₁ vel₁ → isFinMix lamMin lamMax V lam₂ vel₂ →
        isAddPerBg M 0 U B₁ → isAddPerBg M 0 U B₂ →
        (∀ᵐ p ∂(baseObs 0 U), recoilSpecPh B₁ (finiteMix lam₁ vel₁) (twoCycleVel a b e1 e2 e3) p.1 p.2.1 p.2.2 =
          recoilSpecPh B₂ (finiteMix lam₂ vel₂) (twoCycleVel a b e1 e2 e3) p.1 p.2.1 p.2.2) →
        finiteMix lam₁ vel₁ = finiteMix lam₂ vel₂ ∧ (∀ᵐ p ∂(baseObs 0 U), B₁ p.1 p.2.1 p.2.2 = B₂ p.1 p.2.1 p.2.2)) ∧
     (∀ (M : ℝ → ℝ), isSmoothLift M → (∃ α₁ α₂, deriv M α₁ ≠ deriv M α₂) →
        let clockA : ℝ := (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), (deriv M α) ^ 2
        let clockDM : ℝ := (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), ((deriv M α) ^ 4 + (deriv (deriv M) α) ^ 2)
        1 < clockA ∧ 0 < clockDM ∧
        (∀ k κ : ℕ, 1 ≤ k → 1 ≤ κ → 0 < l2NormSq (clockRes M k κ) ∧
          max 0 (clockA - ((k : ℝ) / (κ : ℝ)) ^ 2) / Real.sqrt clockDM ≤ Real.sqrt (l2NormSq (clockRes M k κ)) ∧
          (∀ (l : ℤ), l ≠ 0 → |l| ≤ k → ∀ (pCoeff : ℤ → ℂ) (c d : ℂ),
            keplerProj M k κ l (fun α => (∑ j ∈ Finset.Icc (-(k : ℤ)) k, pCoeff j * Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))) +
              c + d * clockHarm M κ α) = pCoeff l)) ∧
        (∃ C_M : ℝ, 0 < C_M ∧ ∀ q' : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → q' < k →
          ∀ l : ℤ, l ≠ 0 → |l| ≤ k → ∀ Y : ℝ → ℂ, Continuous Y → (∀ α, Y (α + 2 * Real.pi) = Y α) →
            ‖keplerProj M k (k - q') l Y‖ ≤ C_M * Real.sqrt (l2NormSq Y)))) ∧
    -- (2) Theorem 3 & Proposition 1: Algebraic-surface dichotomy, two-cycle quartic ideal,
    --     3-cycle escape, and fixed-marginal fiber injectivity dichotomy
    ((∀ (lamMin lamMax V : ℝ) (S : Set Vec3), 0 < lamMin → lamMin < lamMax → 0 < V →
        ((∀ (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ), isCompact lamMin lamMax V ρ₁ → isCompact lamMin lamMax V ρ₂ →
            (∀ k : ℕ, 1 ≤ k → IntegrableOn (fun E => E ^ ((k : ℝ) - 1 / 2) * B₁ E) (Set.Ioi 0) volume) →
            (∀ k : ℕ, 1 ≤ k → IntegrableOn (fun E => E ^ ((k : ℝ) - 1 / 2) * B₂ E) (Set.Ioi 0) volume) →
            (∀ c ∈ S, ∀ᵐ E ∂(volume.restrict (Set.Ioi 0)), recoilSpec B₁ ρ₁ E c = recoilSpec B₂ ρ₂ E c) →
            ρ₁ = ρ₂) ↔ (∀ G : MvPolynomial (Fin 3) ℝ, vanishesOn G S → G = 0))) ∧
     (∀ (a b : ℝ) (e1 e2 e3 : Vec3), isTwoCycle a b e1 e2 e3 →
        let d : ℝ := inner ℝ e2 e3; let s : ℝ := 1 - d ^ 2
        let px : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, MvPolynomial.C (e1 i) * MvPolynomial.X i
        let py : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, MvPolynomial.C ((s⁻¹ • (e2 - d • e3)) i) * MvPolynomial.X i
        let pz : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, MvPolynomial.C ((s⁻¹ • (e3 - d • e2)) i) * MvPolynomial.X i
        let Q : MvPolynomial (Fin 3) ℝ := (px ^ 2 - MvPolynomial.C (a ^ 2) - MvPolynomial.C (b ^ 2) + py ^ 2 + pz ^ 2) ^ 2 -
          MvPolynomial.C 4 * (MvPolynomial.C (a ^ 2) - py ^ 2) * (MvPolynomial.C (b ^ 2) - pz ^ 2)
        Q.totalDegree = 4 ∧ Q ≠ 0 ∧ (∀ P : MvPolynomial (Fin 3) ℝ,
          vanishesOn P (Set.range fun p : ℝ × ℝ => twoCycleVel a b e1 e2 e3 p.1 p.2) ↔ Q ∣ P)) ∧
     (∀ (φ : (Fin 3 → ℝ) → Vec3) (t0 : Fin 3 → ℝ),
        ContDiff ℝ 1 φ → (fderiv ℝ φ t0).IsInvertible → ∀ G : MvPolynomial (Fin 3) ℝ, vanishesOn G (Set.range φ) → G = 0) ∧
     (∀ (a b lamMin lamMax V U : ℝ) (e1 e2 e3 : Vec3) (Mclock : ℝ → ℝ) (M : Measure ℝ),
        isTwoCycle a b e1 e2 e3 → 0 < lamMin → lamMin < lamMax → 0 < V → lamMax * (V + a + b) ^ 2 ≤ U →
        isSmoothLift Mclock → IsFiniteMeasure M → M (Set.Icc lamMin lamMax)ᶜ = 0 →
        ((∀ (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
            isCompact lamMin lamMax V ρ₁ → isCompact lamMin lamMax V ρ₂ →
            ρ₁.map Prod.fst = M → ρ₂.map Prod.fst = M → isAddPerBg Mclock 0 U B₁ → isAddPerBg Mclock 0 U B₂ →
            (∀ᵐ p ∂(baseObs 0 U), recoilSpecPh B₁ ρ₁ (twoCycleVel a b e1 e2 e3) p.1 p.2.1 p.2.2 =
              recoilSpecPh B₂ ρ₂ (twoCycleVel a b e1 e2 e3) p.1 p.2.1 p.2.2) → ρ₁ = ρ₂) ↔
         ¬ ∃ (u v ε : ℝ), lamMin ≤ u ∧ u < v ∧ v ≤ lamMax ∧ 0 < ε ∧ ENNReal.ofReal ε • volume.restrict (Set.Ioo u v) ≤ M))) ∧
    -- (3) Theorem 4: Positive-threshold Chebyshev–Stieltjes crossing recovery & hidden-origin barrier
    ((∀ (a b lamMin lamMax V T U C : ℝ) (e1 e2 e3 : Vec3) (Mclock : ℝ → ℝ)
        (ρ₁ ρ₂ : Measure (ℝ × Vec3)) (B₁ B₂ : ℝ → ℝ → ℝ → ℝ),
        isTwoCycle a b e1 e2 e3 → 0 < lamMin → lamMin < lamMax → 0 < V → 0 < T → T < U →
        lamMax * (V + a + b) ^ 2 ≤ U → isSmoothLift Mclock →
        (C = a * b * (1 - inner ℝ e2 e3) / 2 ∨
          (C = a * b * (1 + inner ℝ e2 e3) / 2 ∧ (∃ α₁ α₂, deriv Mclock α₁ ≠ deriv Mclock α₂)) ∨
          (C = a * b * (1 + inner ℝ e2 e3) / 2 ∧ (∀ E α δ, B₁ E α δ = B₁ E 0 0 ∧ B₂ E α δ = B₂ E 0 0))) →
        isCompact lamMin lamMax V ρ₁ → isCompact lamMin lamMax V ρ₂ → isAddPerBg Mclock T U B₁ → isAddPerBg Mclock T U B₂ →
        (∀ᵐ p ∂(baseObs T U), recoilSpecPh B₁ ρ₁ (twoCycleVel a b e1 e2 e3) p.1 p.2.1 p.2.2 =
          recoilSpecPh B₂ ρ₂ (twoCycleVel a b e1 e2 e3) p.1 p.2.1 p.2.2) →
        (ρ₁.map Prod.fst).restrict (Set.Ioi (T / (4 * C))) = (ρ₂.map Prod.fst).restrict (Set.Ioi (T / (4 * C)))) ∧
     (∀ (a b lam T U : ℝ) (e1 e2 e3 : Vec3), isTwoCycle a b e1 e2 e3 → 0 < lam → 0 < T → T < U →
        lam * (a + b) ^ 2 < T → ∃ r : ℝ, 0 < r ∧ ∀ v ∈ Metric.ball (0 : Vec3) r, ∀ α δ : ℝ, ∀ E ∈ Set.Icc T U,
          recoilKernel E (lam * ‖v - twoCycleVel a b e1 e2 e3 α δ‖ ^ 2) = 0)) ∧
    -- (4) Lemma 1 & Theorem 5: SO(2N+1) Harish-Chandra orbital integral, confluent identity,
    --     and O(h b^{2K}) nonnegative K-species halo twins
    ((∀ (N : ℕ), 1 ≤ N →
        (∀ (X Y : Fin N → ℝ) (t : ℝ), (∀ i, 0 ≤ X i) → (∀ j, 0 ≤ Y j) →
          Function.Injective X → Function.Injective Y → t ≠ 0 →
          harishH N X Y t = Matrix.det (Matrix.of fun i j : Fin N => sincJ0 (t * Real.sqrt (X i * Y j))) /
            ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (X j - X i)) *
             (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (Y j - Y i)) *
             ∏ l : Fin N, ((-t ^ 2) ^ l.1 / (Nat.factorial (2 * l.1 + 1) : ℝ)))) ∧
        (∃ μ : Measure (Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ), IsProbabilityMeasure μ ∧
          (∀ g : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ, μ.map (fun O => g * O) = μ) ∧
          ∀ (X Y : Fin N → ℝ) (t : ℝ), (∀ i, 0 ≤ X i) → (∀ j, 0 ≤ Y j) →
            ∫ O, Complex.exp (Complex.I * (t : ℂ) * (-(1 / 2 : ℝ) * Matrix.trace (O.1 *
              blockSkew N (fun i => Real.sqrt (X i)) * O.1.transpose * blockSkew N (fun j => Real.sqrt (Y j))) : ℂ)) ∂μ =
              (harishH N X Y t : ℂ))) ∧
     (∀ (K : ℕ) (X : Fin (2 * K + 1) → ℝ) (A0 r t : ℝ), 1 ≤ K → StrictMono X → (∀ i, 0 ≤ X i) → 0 < A0 → 0 ≤ r →
        ∑ i : Fin (2 * K + 1), (∏ j ∈ Finset.univ.erase i, (X i - X j))⁻¹ *
          harishH (2 * K) (Fin.removeNth i X) (fun _ => A0) t * sincJ0 (t * Real.sqrt (X i) * r) =
        ((-t ^ 2) ^ (2 * K) * (r ^ 2 - A0) ^ (2 * K) / (Nat.factorial (4 * K + 1) : ℝ)) *
          harishH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) t) ∧
     (∀ (K : ℕ) (a b b0 lamMin lamMax h T δ0 U : ℝ) (e1 e2 e3 : Vec3) (X : Fin (2 * K + 1) → ℝ) (η0 : ℝ → ℝ),
        1 ≤ K → isTwoCycle a b e1 e2 e3 → b ≤ b0 → 0 < lamMin → lamMin < lamMax →
        0 < h → 0 ≤ T → 0 < δ0 → StrictMono X → X 0 = 0 → (∀ i : Fin (2 * K + 1), i ≠ 0 → X i ∈ Set.Icc lamMin lamMax) →
        let m : ℕ := 2 * K; let A0 : ℝ := a ^ 2 + b ^ 2
        let H : ℝ := (m : ℝ) * Real.sqrt lamMax * Real.sqrt (a ^ 2 + b0 ^ 2)
        let J : ℝ := Real.sqrt lamMax * (a + b0); let L : ℝ := Real.sqrt T + H + J + δ0
        (L + δ0 + H + J) ^ 2 ≤ U → ContDiff ℝ (2 * m + 2) (fun v : Vec3 => η0 ‖v‖) →
        (∀ u, 0 ≤ η0 u) → (∀ u, u ≤ L ∨ L + δ0 ≤ u → η0 u = 0) → (∫ v : Vec3, η0 ‖v‖ = 1) →
        ∃ (velPos velNeg : Fin K → Measure Vec3) (B0 : ℝ → ℝ),
          let lamPos : Fin K → ℝ := fun i => X ⟨2 * (i.1 + 1), Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 i.2)⟩
          let lamNeg : Fin K → ℝ := fun i => X ⟨2 * i.1 + 1, Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left i.2 Nat.two_pos)⟩
          isFinMix lamMin lamMax ((L + δ0 + H) / Real.sqrt lamMin) lamPos velPos ∧
          isFinMix lamMin lamMax ((L + δ0 + H) / Real.sqrt lamMin) lamNeg velNeg ∧
          (∀ E, 0 ≤ B0 E) ∧ (∀ α δ : ℝ, let c := twoCycleVel a b e1 e2 e3 α δ
            let D : ℝ → ℝ := fun E => recoilSpec B0 (finiteMix lamPos velPos) E c - recoilSpec (fun _ => 0) (finiteMix lamNeg velNeg) E c
            (∀ E : ℝ, 0 < E → |D E| ≤ 2 * h * (2 * a * b) ^ m *
              sSup (Set.range fun s => |iteratedDeriv (2 * m) (radialMarg η0) s|) / (Nat.factorial (2 * m + 1) : ℝ)) ∧
            (∀ j : ℕ, j < m → recoilMoment U j D = 0) ∧ recoilMoment U m D = h * (‖c‖ ^ 2 - A0) ^ m))) ∧
    -- (5) Theorems 6 & 7: Sharp minimax rates for separated (ℓ_∞) and merging (W_1) masses
    (∀ (a b0 mN lamMin lamMax T U V Bmax Bbase δbg : ℝ) (e1 e2 e3 : Vec3)
        (Mclock : ℝ → ℝ) (bg : Set (ℝ → ℝ → ℝ → ℝ)) (K : ℕ) (γ wMin wMax sMin sMax : ℝ),
        isTwoCycle a b0 e1 e2 e3 → b0 ≤ 1 → 0 < mN → 0 < lamMin → lamMin < lamMax → lamMax < 2 * mN →
        0 ≤ T → T < U → 0 < V → lamMax * (V + a + b0) ^ 2 ≤ U → isSmoothLift Mclock →
        0 < Bmax → 0 < Bbase → 0 < δbg →
        (∀ B ∈ bg, (∀ E α δ, 0 ≤ B E α δ ∧ B E α δ ≤ Bmax) ∧ isAddPerBg Mclock T U B) →
        (∀ δB : ℝ → ℝ, Measurable δB → (∀ E, 0 ≤ δB E ∧ δB E ≤ δbg) → (fun E _ _ => Bbase + δB E) ∈ bg) →
        1 ≤ K → 0 < γ → 0 < wMin → wMin < wMax → 0 < sMin → sMin < sMax →
        let obs (b n : ℝ) (ρ : Measure (ℝ × Vec3)) (B : ℝ → ℝ → ℝ → ℝ) := poissonLaw ((baseObs T U).withDensity
          fun x => ENNReal.ofReal (n * recoilSpecPh B ρ (twoCycleVel a b e1 e2 e3) x.1 x.2.1 x.2.2))
        let alwaysVis (b : ℝ) (ρ : Measure (ℝ × Vec3)) : Prop :=
          T = 0 ∨ ∀ᵐ p ∂ρ, ∀ α δ, T ≤ p.1 * ‖p.2 - twoCycleVel a b e1 e2 e3 α δ‖ ^ 2
        let hasRoom : Prop := ∃ δ0 : ℝ, 0 < δ0 ∧
          let H : ℝ := (2 * K : ℝ) * Real.sqrt lamMax * Real.sqrt (a ^ 2 + b0 ^ 2)
          let J : ℝ := Real.sqrt lamMax * (a + b0); let L : ℝ := Real.sqrt T + H + J + δ0
          (L + δ0 + H) / Real.sqrt lamMin ≤ V ∧ (L + δ0 + H + J) ^ 2 ≤ U
        ((∃ C_up : ℝ, 0 < C_up ∧ ∀ (n b : ℝ), 0 < n → 0 < b → b ≤ b0 →
            ∃ lamHat mHat : (Σ k : ℕ, Fin k → ℝ × ℝ × ℝ) → (Fin K → ℝ), Measurable lamHat ∧ Measurable mHat ∧
              ∀ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
                isFinMix lamMin lamMax V lam vel → (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) →
                (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) → alwaysVis b (finiteMix lam vel) → B ∈ bg →
                let rate := min 1 (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)
                (∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam) ∂(obs b n (finiteMix lam vel) B) ≤ ENNReal.ofReal (C_up * rate)) ∧
                (∫⁻ ω, ENNReal.ofReal (dist (mHat ω) (fun i => massOfLambda mN (lam i)))
                  ∂(obs b n (finiteMix lam vel) B) ≤ ENNReal.ofReal (C_up * rate))) ∧
         ((∃ x : Fin K → ℝ, (∀ i, lamMin < x i ∧ x i < lamMax) ∧ (∀ i j : Fin K, i < j → x i + γ < x j)) →
          hasRoom → ∃ c_lo : ℝ, 0 < c_lo ∧ ∀ (n b : ℝ), 0 < n → 0 < b → b ≤ b0 →
            ∀ lamHat : (Σ k : ℕ, Fin k → ℝ × ℝ × ℝ) → (Fin K → ℝ), Measurable lamHat →
              ∃ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
                isFinMix lamMin lamMax V lam vel ∧ (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) ∧
                (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) ∧ alwaysVis b (finiteMix lam vel) ∧ B ∈ bg ∧
                ENNReal.ofReal (c_lo * min 1 (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)) ≤
                  ∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam) ∂(obs b n (finiteMix lam vel) B))) ∧
        ((∃ C_up : ℝ, 0 < C_up ∧ ∀ (n b : ℝ), 0 < n → 0 < b → b ≤ b0 →
            ∃ MBarHat : (Σ k : ℕ, Fin k → ℝ × ℝ × ℝ) → Measure ℝ,
              (∀ ω, IsProbabilityMeasure (MBarHat ω) ∧ MBarHat ω (Set.Icc lamMin lamMax)ᶜ = 0) ∧
              (∀ μ : Measure ℝ, Measurable (fun ω => wasserstein1 (MBarHat ω) μ)) ∧
              ∀ (k : ℕ) (_ : k ≤ K) (lam : Fin k → ℝ) (vel : Fin k → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
                let ρ := finiteMix lam vel
                isFinMix lamMin lamMax V lam vel → (ρ Set.univ).toReal ∈ Set.Icc sMin sMax → alwaysVis b ρ → B ∈ bg →
                ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) ((ρ Set.univ)⁻¹ • (ρ.map Prod.fst))) ∂(obs b n ρ B) ≤
                  ENNReal.ofReal (C_up * min 1 ((n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) ^ ((1 : ℝ) / (2 * (K : ℝ) - 1))))) ∧
         (hasRoom → ∃ c_lo : ℝ, 0 < c_lo ∧ ∀ (n b : ℝ), 0 < n → 0 < b → b ≤ b0 →
            ∀ MBarHat : (Σ k : ℕ, Fin k → ℝ × ℝ × ℝ) → Measure ℝ,
              (∀ ω, IsProbabilityMeasure (MBarHat ω) ∧ Integrable (fun x : ℝ => x) (MBarHat ω)) →
              (∀ μ : Measure ℝ, Measurable (fun ω => wasserstein1 (MBarHat ω) μ)) →
              ∃ (k : ℕ) (_ : k ≤ K) (lam : Fin k → ℝ) (vel : Fin k → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
                let ρ := finiteMix lam vel
                isFinMix lamMin lamMax V lam vel ∧ (ρ Set.univ).toReal ∈ Set.Icc sMin sMax ∧ alwaysVis b ρ ∧ B ∈ bg ∧
                ENNReal.ofReal (c_lo * min 1 ((n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹) ^ ((1 : ℝ) / (2 * (K : ℝ) - 1)))) ≤
                  ∫⁻ ω, ENNReal.ofReal (wasserstein1 (MBarHat ω) ((ρ Set.univ)⁻¹ • (ρ.map Prod.fst))) ∂(obs b n ρ B)))) := by
  sorry

end DarkMatterRotationTarget
