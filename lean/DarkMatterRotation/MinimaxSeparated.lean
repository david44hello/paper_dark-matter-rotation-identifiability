/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DarkMatterRotation.Core
public import DarkMatterRotation.ModelAndMoments
public import DarkMatterRotation.ThresholdRecovery
public import DarkMatterRotation.AlmostCoincidentHalos
public import DarkMatterRotation.MinimaxCommon

/-!
# Theorem 6: Sharp Matching Minimax Rate for Separated Masses (Section 5)

Proves `thm6_minimax_separated_masses`: over the separated parameter class
`𝒫_sep(K, γ, w_-, w_+)` and admissible background class `ℬ` (with the outer-shell
envelope condition Eq. (11) for the lower bound), the minimax expected `ℓ_∞` estimation error
for the ordered kinematic vector `(λ_1, ..., λ_K)` — and equivalently for the ordered physical
masses `(m_1, ..., m_K)` — obeys `Θ(min(1, n^{-1/2} b^{-2K}))`, with constants independent of
`n > 0` and `b ∈ (0, b₀]`.

- **Upper bound**: Global quantitative stability of separated `K`-component mixtures from their
  first `2K` mass moments (via Lagrange-root polynomial annihilation and `prod_linear_coeff_bound`),
  combined with a measurable minimum-distance estimator over a finite net of the compact parameter
  set `Θ` and the unbiased moment estimator `momentHat` (`momentHat_rate`).
- **Lower bound**: Two-point Le Cam testing via `thm5_almost_coincident_halos` with confluent
  nodes `X_{2i+1} = x_i`, `X_{2i+2} = x_i + ε s_i` chosen so `ε |d_{2i+1}|, ε |d_{2i+2}| → (w_- + w_+)/2`,
  smoothed by `exists_radial_shell_bump`, and bounded via `poissonObsMeasure_leCam_of_sup_diff`.
-/

@[expose] public section

namespace DarkMatterRotation

open scoped BigOperators
open MeasureTheory

/-! ## 1. Finite-Mixture Helpers and Global Quantitative Stability -/

private lemma isCompactJointMeasure_of_finiteMixtureSpec {lamMin lamMax V : ℝ} {K : ℕ}
    {lam : Fin K → ℝ} {vel : Fin K → Measure Vec3}
    (hspec : IsFiniteMixtureSpec lamMin lamMax V lam vel) :
    IsCompactJointMeasure lamMin lamMax V (finiteMixture lam vel) where
  isFinite := by
    have : ∀ j : Fin K, IsFiniteMeasure (vel j) := hspec.isFinite
    unfold finiteMixture
    infer_instance
  support_subset := by
    have : ∀ j : Fin K, IsFiniteMeasure (vel j) := hspec.isFinite
    unfold finiteMixture
    rw [Measure.finsetSum_apply, Finset.sum_eq_zero_iff]
    intro j _
    have hsub : (Set.Icc lamMin lamMax ×ˢ Metric.closedBall (0 : Vec3) V)ᶜ ⊆
        ({lam j}ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.closedBall (0 : Vec3) V)ᶜ) := by
      rintro ⟨x, v⟩ hxv
      by_cases hx : x = lam j
      · subst hx
        refine Or.inr ⟨trivial, ?_⟩
        intro hv
        exact hxv ⟨hspec.mem_Icc j, hv⟩
      · exact Or.inl ⟨hx, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    · rw [Measure.prod_prod, hspec.support_vel j, mul_zero]

private lemma finiteMixture_univ_toReal {K : ℕ} (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3)
    (hfin : ∀ j, IsFiniteMeasure (vel j)) :
    (finiteMixture lam vel Set.univ).toReal = ∑ j : Fin K, (vel j Set.univ).toReal := by
  have : ∀ j : Fin K, IsFiniteMeasure (vel j) := hfin
  unfold finiteMixture
  rw [Measure.finsetSum_apply]
  have hterm : ∀ j : Fin K, ((Measure.dirac (lam j)).prod (vel j)) Set.univ = vel j Set.univ := by
    intro j
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.dirac_apply' _ MeasurableSet.univ]
    simp
  simp_rw [hterm]
  exact ENNReal.toReal_sum fun j _ => measure_ne_top (vel j) Set.univ

private lemma integral_pow_finiteMixture {K : ℕ} (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3)
    (hfin : ∀ j, IsFiniteMeasure (vel j)) (k : ℕ) :
    ∫ p : ℝ × Vec3, p.1 ^ k ∂(finiteMixture lam vel) =
      ∑ j : Fin K, (vel j Set.univ).toReal * (lam j) ^ k := by
  have : ∀ j : Fin K, IsFiniteMeasure (vel j) := hfin
  unfold finiteMixture
  have hint : ∀ j : Fin K, Integrable (fun p : ℝ × Vec3 => p.1 ^ k) ((Measure.dirac (lam j)).prod (vel j)) := by
    intro j
    have hae : ∀ᵐ p ∂((Measure.dirac (lam j)).prod (vel j)), ‖p.1 ^ k‖ ≤ ‖(lam j) ^ k‖ := by
      have h0 : ((Measure.dirac (lam j)).prod (vel j)) ({lam j}ᶜ ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
        simp
      rw [ae_iff]
      refine measure_mono_null ?_ h0
      rintro ⟨x, v⟩ hxv
      refine ⟨?_, trivial⟩
      intro hx
      subst hx
      exact hxv le_rfl
    exact (integrable_const ‖(lam j) ^ k‖).mono'
      ((continuous_fst.pow k).aestronglyMeasurable) hae
  rw [integral_finsetSum_measure (fun j _ => hint j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_prod _ (hint j), integral_dirac]
  simp only [integral_const, Measure.real, smul_eq_mul]

private lemma strictMono_fin_eq_id {K : ℕ} {f : Fin K → Fin K} (hf : StrictMono f) :
    ∀ i : Fin K, f i = i := by
  have hge : ∀ i : Fin K, i.1 ≤ (f i).1 := by
    intro ⟨m, hm⟩
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt : (f ⟨m, by omega⟩).1 < (f ⟨m + 1, hm⟩).1 := hf (by show m < m + 1; omega)
      have hle : m ≤ (f ⟨m, by omega⟩).1 := ih (by omega)
      show m + 1 ≤ (f ⟨m + 1, hm⟩).1
      omega
  have hle : ∀ i : Fin K, (f i).1 ≤ i.1 := by
    intro i
    by_contra hgt
    push Not at hgt
    have hstep : ∀ d : ℕ, (hd : i.1 + d < K) → i.1 + d + 1 ≤ (f ⟨i.1 + d, hd⟩).1 := by
      intro d
      induction d with
      | zero => intro _; simpa using hgt
      | succ d ih =>
        intro hd
        have hlt : (f ⟨i.1 + d, by omega⟩).1 < (f ⟨i.1 + (d + 1), hd⟩).1 :=
          hf (by show i.1 + d < i.1 + (d + 1); omega)
        have prev : i.1 + d + 1 ≤ (f ⟨i.1 + d, by omega⟩).1 := ih (by omega)
        omega
    have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    have hlast := hstep (K - 1 - i.1) (by omega)
    have hbound := (f ⟨i.1 + (K - 1 - i.1), by omega⟩).2
    omega
  intro i
  exact Fin.ext (le_antisymm (hle i) (hge i))

/-- Global quantitative moment stability on the separated parameter class `𝒫_sep(K, γ, wMin, wMax)`:
the `ℓ_∞` distance between two separated `K`-vectors `lam₁, lam₂` is bounded by a universal
constant `L_sep` times the `ℓ_1` discrepancy of the first `2K` mass moments. -/
private lemma separated_moment_stability {K : ℕ} {lamMin lamMax γ wMin : ℝ}
    (hK : 1 ≤ K) (hlamMin : 0 < lamMin) (hlam : lamMin < lamMax) (hγ : 0 < γ) (hwMin : 0 < wMin) :
    ∃ L_sep : ℝ, 0 < L_sep ∧
      ∀ (lam₁ lam₂ w₁ w₂ : Fin K → ℝ),
        (∀ i, lam₁ i ∈ Set.Icc lamMin lamMax) →
        (∀ i, lam₂ i ∈ Set.Icc lamMin lamMax) →
        (∀ i j : Fin K, i < j → lam₁ i + γ ≤ lam₁ j) →
        (∀ i j : Fin K, i < j → lam₂ i + γ ≤ lam₂ j) →
        (∀ i, wMin ≤ w₁ i) →
        (∀ i, wMin ≤ w₂ i) →
        dist lam₁ lam₂ ≤
          L_sep * ∑ k ∈ Finset.Icc 1 (2 * K),
            |∑ i : Fin K, w₁ i * (lam₁ i) ^ k - ∑ j : Fin K, w₂ j * (lam₂ j) ^ k| := by
  have hlamMax_pos : 0 < lamMax := lt_trans hlamMin hlam
  set C_coeff : ℝ := (2 : ℝ) ^ (2 * K) * (max 1 lamMax) ^ (2 * K)
  have hC_coeff_pos : 0 < C_coeff := by
    have : (0 : ℝ) < max 1 lamMax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  set C₁ : ℝ := C_coeff / (wMin * lamMin * γ ^ (K - 1))
  have hC₁_pos : 0 < C₁ := by positivity
  set C₂ : ℝ := C₁ / (γ / 2) ^ (K - 1)
  have hC₂_pos : 0 < C₂ := by positivity
  set L_sep : ℝ := max 1 ((lamMax - lamMin) * (2 / γ)) * C₂
  have hL_pos : 0 < L_sep := by
    have : (0 : ℝ) < max 1 ((lamMax - lamMin) * (2 / γ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  refine ⟨L_sep, hL_pos, ?_⟩
  intro lam₁ lam₂ w₁ w₂ hlam₁ hlam₂ hsep₁ hsep₂ hw₁ _hw₂
  set δm : ℝ := ∑ k ∈ Finset.Icc 1 (2 * K),
    |∑ r : Fin K, w₁ r * (lam₁ r) ^ k - ∑ j : Fin K, w₂ j * (lam₂ j) ^ k|
  have hδm_nn : 0 ≤ δm := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hgap₁ : ∀ i r : Fin K, r ≠ i → γ ≤ |lam₁ i - lam₁ r| := by
    intro i r hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hsep₁ r i hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have := hsep₁ i r hgt
      rw [abs_of_nonpos (by linarith)]; linarith
  have hgap₂ : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → γ ≤ |lam₂ j₁ - lam₂ j₂| := by
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hsep₂ j₁ j₂ hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have := hsep₂ j₂ j₁ hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  -- Step 1: For every i, find a closest j₀ with |lam₁ i - lam₂ j₀| ≤ C₂ * δm
  have hclosest : ∀ i : Fin K, ∃ j₀ : Fin K, |lam₁ i - lam₂ j₀| ≤ C₂ * δm := by
    intro i
    -- Build the degree-(2K-1) annihilator polynomial Q
    let s : Finset (Fin K ⊕ Fin K) :=
      (Finset.univ.erase i).map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr
    have hdisj : Disjoint ((Finset.univ.erase i).map Function.Embedding.inl)
        ((Finset.univ : Finset (Fin K)).map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rcases Finset.mem_map.mp ha with ⟨x, _, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨y, _, hy⟩
      exact Sum.inl_ne_inr hy.symm
    have hs_card : s.card = 2 * K - 1 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    let f : Fin K ⊕ Fin K → ℝ := Sum.elim lam₁ lam₂
    let Q : Polynomial ℝ := ∏ a ∈ s, (Polynomial.X - Polynomial.C (f a))
    have hQ_eq : Q = (∏ r ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam₁ r))) *
        (∏ j : Fin K, (Polynomial.X - Polynomial.C (lam₂ j))) := by
      dsimp only [Q, s, f]
      rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
      rfl
    have hQ_deg : Q.natDegree ≤ 2 * K - 1 := by
      have hmon : ∀ a ∈ s, (Polynomial.X - Polynomial.C (f a)).Monic :=
        fun _ _ => Polynomial.monic_X_sub_C _
      rw [show Q.natDegree = s.card by
        dsimp only [Q]
        rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]]
      omega
    have hQ_coeff : ∀ m : ℕ, m < 2 * K → |Q.coeff m| ≤ C_coeff := by
      intro m hm
      have hm_le : m ≤ s.card := by omega
      have hf_bd : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ lamMax := by
        intro a ha
        rcases Finset.mem_union.mp ha with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨r, _, rfl⟩
          exact ⟨le_trans hlamMin.le (hlam₁ r).1, (hlam₁ r).2⟩
        · rcases Finset.mem_map.mp h2 with ⟨j, _, rfl⟩
          exact ⟨le_trans hlamMin.le (hlam₂ j).1, (hlam₂ j).2⟩
      have h1 := prod_linear_coeff_bound s f hlamMax_pos.le hf_bd m hm_le
      have hchoose : ((s.card.choose (s.card - m) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
        have hc1 : s.card.choose (s.card - m) ≤ 2 ^ s.card := by
          rw [← Nat.sum_range_choose s.card]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        have hc2 : 2 ^ s.card ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast le_trans hc1 hc2
      have hpow : lamMax ^ (s.card - m) ≤ (max 1 lamMax) ^ (2 * K) := by
        calc lamMax ^ (s.card - m) ≤ (max 1 lamMax) ^ (s.card - m) :=
              pow_le_pow_left₀ hlamMax_pos.le (le_max_right _ _) _
          _ ≤ (max 1 lamMax) ^ (2 * K) :=
              pow_le_pow_right₀ (le_max_left _ _) (by omega)
      calc |Q.coeff m| ≤ ((s.card.choose (s.card - m) : ℕ) : ℝ) * lamMax ^ (s.card - m) := h1
        _ ≤ (2 : ℝ) ^ (2 * K) * (max 1 lamMax) ^ (2 * K) :=
            mul_le_mul hchoose hpow (pow_nonneg hlamMax_pos.le _) (by positivity)
    -- Evaluate x * Q(x) at lam₁ and lam₂
    have hmul_eval : ∀ x : ℝ, x * Q.eval x = ∑ m ∈ Finset.range (2 * K), Q.coeff m * x ^ (m + 1) := by
      intro x
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hQ_deg (by omega : 2 * K - 1 < 2 * K)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hsum1 : ∑ r : Fin K, w₁ r * (lam₁ r * Q.eval (lam₁ r)) =
        w₁ i * lam₁ i * Q.eval (lam₁ i) := by
      rw [Finset.sum_eq_single i]
      · ring
      · intro r _ hri
        have hzero : Q.eval (lam₁ r) = 0 := by
          rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_prod]
          have hmem : r ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩
          rw [Finset.prod_eq_zero hmem (by simp), zero_mul]
        simp [hzero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum2 : ∑ j : Fin K, w₂ j * (lam₂ j * Q.eval (lam₂ j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hzero : Q.eval (lam₂ j) = 0 := by
        rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
      simp [hzero]
    have hident : w₁ i * lam₁ i * Q.eval (lam₁ i) =
        ∑ m ∈ Finset.range (2 * K),
          Q.coeff m * (∑ r : Fin K, w₁ r * (lam₁ r) ^ (m + 1) -
            ∑ j : Fin K, w₂ j * (lam₂ j) ^ (m + 1)) := by
      calc w₁ i * lam₁ i * Q.eval (lam₁ i)
          = ∑ r : Fin K, w₁ r * (lam₁ r * Q.eval (lam₁ r)) -
              ∑ j : Fin K, w₂ j * (lam₂ j * Q.eval (lam₂ j)) := by rw [hsum1, hsum2, sub_zero]
        _ = ∑ r : Fin K, ∑ m ∈ Finset.range (2 * K), Q.coeff m * (w₁ r * (lam₁ r) ^ (m + 1)) -
              ∑ j : Fin K, ∑ m ∈ Finset.range (2 * K), Q.coeff m * (w₂ j * (lam₂ j) ^ (m + 1)) := by
            congr 1
            · refine Finset.sum_congr rfl fun r _ => ?_
              rw [hmul_eval, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [hmul_eval, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m ∈ Finset.range (2 * K),
              Q.coeff m * (∑ r : Fin K, w₁ r * (lam₁ r) ^ (m + 1) -
                ∑ j : Fin K, w₂ j * (lam₂ j) ^ (m + 1)) := by
            rw [Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ),
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum, mul_sub]
    have hupper : |w₁ i * lam₁ i * Q.eval (lam₁ i)| ≤ C_coeff * δm := by
      rw [hident]
      calc |∑ m ∈ Finset.range (2 * K),
              Q.coeff m * (∑ r : Fin K, w₁ r * (lam₁ r) ^ (m + 1) -
                ∑ j : Fin K, w₂ j * (lam₂ j) ^ (m + 1))|
          ≤ ∑ m ∈ Finset.range (2 * K),
              |Q.coeff m * (∑ r : Fin K, w₁ r * (lam₁ r) ^ (m + 1) -
                ∑ j : Fin K, w₂ j * (lam₂ j) ^ (m + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range (2 * K),
              C_coeff * |∑ r : Fin K, w₁ r * (lam₁ r) ^ (m + 1) -
                ∑ j : Fin K, w₂ j * (lam₂ j) ^ (m + 1)| := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hQ_coeff m (Finset.mem_range.mp hm)) (abs_nonneg _)
        _ = C_coeff * ∑ m ∈ Finset.range (2 * K),
              |∑ r : Fin K, w₁ r * (lam₁ r) ^ (m + 1) -
                ∑ j : Fin K, w₂ j * (lam₂ j) ^ (m + 1)| := (Finset.mul_sum _ _ _).symm
        _ = C_coeff * δm := by
            congr 1
            refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro m hm; rw [Finset.mem_Icc]; rw [Finset.mem_range] at hm; omega
            · intro _ _ _ _ h; omega
            · intro k hk
              rw [Finset.mem_Icc] at hk
              exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    have hprod_bound : ∏ j : Fin K, |lam₁ i - lam₂ j| ≤ C₁ * δm := by
      have hw1_pos : 0 < w₁ i := lt_of_lt_of_le hwMin (hw₁ i)
      have hlam1_pos : 0 < lam₁ i := lt_of_lt_of_le hlamMin (hlam₁ i).1
      have hQ_abs : |Q.eval (lam₁ i)| =
          (∏ r ∈ Finset.univ.erase i, |lam₁ i - lam₁ r|) * (∏ j : Fin K, |lam₁ i - lam₂ j|) := by
        rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod,
          abs_mul, Finset.abs_prod, Finset.abs_prod]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hsep_prod : γ ^ (K - 1) ≤ ∏ r ∈ Finset.univ.erase i, |lam₁ i - lam₁ r| := by
        have hcard : (Finset.univ.erase i).card = K - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        calc γ ^ (K - 1) = ∏ _r ∈ Finset.univ.erase i, γ := by rw [Finset.prod_const, hcard]
          _ ≤ ∏ r ∈ Finset.univ.erase i, |lam₁ i - lam₁ r| := by
              gcongr with r hr
              exact hgap₁ i r (Finset.mem_erase.mp hr).1
      have hlower : wMin * lamMin * γ ^ (K - 1) * ∏ j : Fin K, |lam₁ i - lam₂ j| ≤
          |w₁ i * lam₁ i * Q.eval (lam₁ i)| := by
        rw [abs_mul, abs_mul, abs_of_pos hw1_pos, abs_of_pos hlam1_pos, hQ_abs]
        have h1 : wMin * lamMin ≤ w₁ i * lam₁ i :=
          mul_le_mul (hw₁ i) (hlam₁ i).1 hlamMin.le hw1_pos.le
        have h2 : wMin * lamMin * γ ^ (K - 1) ≤
            w₁ i * lam₁ i * ∏ r ∈ Finset.univ.erase i, |lam₁ i - lam₁ r| :=
          mul_le_mul h1 hsep_prod (pow_nonneg hγ.le _) (mul_nonneg hw1_pos.le hlam1_pos.le)
        calc wMin * lamMin * γ ^ (K - 1) * ∏ j : Fin K, |lam₁ i - lam₂ j|
            ≤ (w₁ i * lam₁ i * ∏ r ∈ Finset.univ.erase i, |lam₁ i - lam₁ r|) *
                ∏ j : Fin K, |lam₁ i - lam₂ j| :=
              mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          _ = w₁ i * lam₁ i * ((∏ r ∈ Finset.univ.erase i, |lam₁ i - lam₁ r|) *
                ∏ j : Fin K, |lam₁ i - lam₂ j|) := by ring
      have hden_pos : 0 < wMin * lamMin * γ ^ (K - 1) := by positivity
      calc ∏ j : Fin K, |lam₁ i - lam₂ j|
          ≤ (C_coeff * δm) / (wMin * lamMin * γ ^ (K - 1)) := by
            rw [le_div_iff₀ hden_pos, mul_comm]
            exact le_trans hlower hupper
        _ = C₁ * δm := by dsimp only [C₁]; ring
    -- Pick j₀ minimizing |lam₁ i - lam₂ j|
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ (fun j => |lam₁ i - lam₂ j|) hne
    refine ⟨j₀, ?_⟩
    have hother : ∀ j ∈ Finset.univ.erase j₀, γ / 2 ≤ |lam₁ i - lam₂ j| := by
      intro j hj
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have h1 : γ ≤ |lam₂ j - lam₂ j₀| := hgap₂ j j₀ hj_ne
      have h2 : |lam₂ j - lam₂ j₀| ≤ |lam₁ i - lam₂ j| + |lam₁ i - lam₂ j₀| := by
        have heq : lam₂ j - lam₂ j₀ = (lam₁ i - lam₂ j₀) - (lam₁ i - lam₂ j) := by ring
        rw [heq]
        calc |(lam₁ i - lam₂ j₀) - (lam₁ i - lam₂ j)|
            ≤ |lam₁ i - lam₂ j₀| + |lam₁ i - lam₂ j| := abs_sub _ _
          _ = |lam₁ i - lam₂ j| + |lam₁ i - lam₂ j₀| := add_comm _ _
      have h3 : |lam₁ i - lam₂ j₀| ≤ |lam₁ i - lam₂ j| := hj₀_min j (Finset.mem_univ j)
      linarith
    have hprod_other : (γ / 2) ^ (K - 1) ≤ ∏ j ∈ Finset.univ.erase j₀, |lam₁ i - lam₂ j| := by
      have hcard : (Finset.univ.erase j₀).card = K - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      calc (γ / 2) ^ (K - 1) = ∏ _j ∈ Finset.univ.erase j₀, (γ / 2) := by
            rw [Finset.prod_const, hcard]
        _ ≤ ∏ j ∈ Finset.univ.erase j₀, |lam₁ i - lam₂ j| := by
            gcongr with j hj
            exact hother j hj
    have hfac : |lam₁ i - lam₂ j₀| * (γ / 2) ^ (K - 1) ≤ C₁ * δm := by
      calc |lam₁ i - lam₂ j₀| * (γ / 2) ^ (K - 1)
          ≤ |lam₁ i - lam₂ j₀| * ∏ j ∈ Finset.univ.erase j₀, |lam₁ i - lam₂ j| :=
            mul_le_mul_of_nonneg_left hprod_other (abs_nonneg _)
        _ = ∏ j : Fin K, |lam₁ i - lam₂ j| :=
            Finset.mul_prod_erase Finset.univ (fun j => |lam₁ i - lam₂ j|) (Finset.mem_univ j₀)
        _ ≤ C₁ * δm := hprod_bound
    have hden2 : 0 < (γ / 2) ^ (K - 1) := by positivity
    calc |lam₁ i - lam₂ j₀| ≤ (C₁ * δm) / (γ / 2) ^ (K - 1) := (le_div_iff₀ hden2).mpr hfac
      _ = C₂ * δm := by dsimp only [C₂]; ring
  -- Step 2: Match j₀(i) = i when C₂ * δm < γ / 2, or use diameter bound otherwise
  rw [dist_pi_le_iff (mul_nonneg hL_pos.le hδm_nn)]
  by_cases hsmall : C₂ * δm < γ / 2
  · choose j hj using hclosest
    have hj_strict : StrictMono j := by
      intro i₁ i₂ hlt
      have h1 : lam₁ i₁ + γ ≤ lam₁ i₂ := hsep₁ i₁ i₂ hlt
      have ha1 := abs_le.mp (lt_of_le_of_lt (hj i₁) hsmall).le
      have ha2 := abs_le.mp (lt_of_le_of_lt (hj i₂) hsmall).le
      have hlt_lam : lam₂ (j i₁) < lam₂ (j i₂) := by
        have h1' := lt_of_le_of_lt (hj i₁) hsmall
        have h2' := lt_of_le_of_lt (hj i₂) hsmall
        have h1a := (abs_lt.mp h1').1
        have h2b := (abs_lt.mp h2').2
        linarith
      have hstrict₂ : StrictMono lam₂ := fun a b hab => by
        have := hsep₂ a b hab; linarith
      exact hstrict₂.lt_iff_lt.mp hlt_lam
    have hj_id := strictMono_fin_eq_id hj_strict
    intro i
    rw [Real.dist_eq]
    have hji : lam₂ i = lam₂ (j i) := congrArg lam₂ (hj_id i).symm
    rw [hji]
    calc |lam₁ i - lam₂ (j i)| ≤ C₂ * δm := hj i
      _ = 1 * (C₂ * δm) := (one_mul _).symm
      _ ≤ max 1 ((lamMax - lamMin) * (2 / γ)) * (C₂ * δm) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hC₂_pos.le hδm_nn)
      _ = L_sep * δm := by dsimp only [L_sep]; ring
  · push Not at hsmall
    intro i
    rw [Real.dist_eq]
    have hdiam : |lam₁ i - lam₂ i| ≤ lamMax - lamMin := by
      rw [abs_le]
      have h1 := hlam₁ i; have h2 := hlam₂ i
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h1 : lamMax - lamMin ≤ (lamMax - lamMin) * (2 / γ) * (C₂ * δm) := by
      have hge1 : 1 ≤ (2 / γ) * (C₂ * δm) := by
        have := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2 / γ)
        have hsimp : (2 / γ) * (γ / 2) = 1 := by field_simp [ne_of_gt hγ]
        linarith
      calc lamMax - lamMin = (lamMax - lamMin) * 1 := (mul_one _).symm
        _ ≤ (lamMax - lamMin) * ((2 / γ) * (C₂ * δm)) :=
            mul_le_mul_of_nonneg_left hge1 (by linarith)
        _ = (lamMax - lamMin) * (2 / γ) * (C₂ * δm) := by ring
    calc |lam₁ i - lam₂ i| ≤ (lamMax - lamMin) * (2 / γ) * (C₂ * δm) := le_trans hdiam h1
      _ ≤ max 1 ((lamMax - lamMin) * (2 / γ)) * (C₂ * δm) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hC₂_pos.le hδm_nn)
      _ = L_sep * δm := by dsimp only [L_sep]; ring

/-! ## 2. Measurable Argmin over a Finite List -/

private noncomputable def measurableArgmin {α Ω : Type*}
    (f : α → Ω → ℝ) (a₀ : α) (L : List α) : Ω → α :=
  L.foldr (fun a rec ω => if f a ω ≤ f (rec ω) ω then a else rec ω) (fun _ => a₀)

private lemma measurableArgmin_spec {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (f : α → Ω → ℝ) (hf : ∀ a, Measurable (f a)) (a₀ : α) (L : List α) :
    Measurable (measurableArgmin f a₀ L) ∧
    Measurable (fun ω => f (measurableArgmin f a₀ L ω) ω) ∧
    (∀ ω, measurableArgmin f a₀ L ω ∈ a₀ :: L) ∧
    (∀ ω, ∀ x ∈ a₀ :: L, f (measurableArgmin f a₀ L ω) ω ≤ f x ω) := by
  induction L with
  | nil =>
    refine ⟨measurable_const, hf a₀, fun _ => List.mem_cons_self, fun ω x hx => ?_⟩
    simp only [List.mem_singleton] at hx
    subst hx
    exact le_rfl
  | cons a tl ih =>
    rcases ih with ⟨hm, hfm, hmem, hmin⟩
    set rec := measurableArgmin f a₀ tl
    have hstep : measurableArgmin f a₀ (a :: tl) =
        fun ω => if f a ω ≤ f (rec ω) ω then a else rec ω := rfl
    have hP : MeasurableSet {ω | f a ω ≤ f (rec ω) ω} :=
      measurableSet_le (hf a) hfm
    have hm' : Measurable (measurableArgmin f a₀ (a :: tl)) := by
      rw [hstep]
      exact Measurable.ite hP measurable_const hm
    have hfm' : Measurable (fun ω => f (measurableArgmin f a₀ (a :: tl) ω) ω) := by
      have heq : (fun ω => f (measurableArgmin f a₀ (a :: tl) ω) ω) =
          fun ω => if f a ω ≤ f (rec ω) ω then f a ω else f (rec ω) ω := by
        ext ω
        rw [hstep]; dsimp only
        split_ifs <;> rfl
      rw [heq]
      exact Measurable.ite hP (hf a) hfm
    have hmem' : ∀ ω, measurableArgmin f a₀ (a :: tl) ω ∈ a₀ :: a :: tl := by
      intro ω
      rw [hstep]; dsimp only
      split_ifs
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp (hmem ω) with h0 | htl
        · exact h0 ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl)
    have hmin' : ∀ ω, ∀ x ∈ a₀ :: a :: tl, f (measurableArgmin f a₀ (a :: tl) ω) ω ≤ f x ω := by
      intro ω x hx
      rw [hstep]; dsimp only
      split_ifs with hle
      · rcases List.mem_cons.mp hx with rfl | hx1
        · exact le_trans hle (hmin ω x List.mem_cons_self)
        · rcases List.mem_cons.mp hx1 with rfl | hxtl
          · exact le_rfl
          · exact le_trans hle (hmin ω x (List.mem_cons_of_mem _ hxtl))
      · push Not at hle
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact hmin ω x List.mem_cons_self
        · rcases List.mem_cons.mp hx1 with rfl | hxtl
          · exact le_of_lt hle
          · exact hmin ω x (List.mem_cons_of_mem _ hxtl)
    exact ⟨hm', hfm', hmem', hmin'⟩

private lemma measurable_massOfLambda (mN : ℝ) : Measurable (massOfLambda mN) := by
  unfold massOfLambda
  have hsqrt : Measurable (fun lam : ℝ => Real.sqrt (lam / (2 * mN))) :=
    Real.continuous_sqrt.measurable.comp (measurable_id.div_const _)
  exact (measurable_const.mul hsqrt).div (measurable_const.sub hsqrt)

/-! ## 3. Upper Bound of Theorem 6 -/

private lemma thm6_upper
    (S : MinimaxSetup) (K : ℕ) (γ wMin wMax : ℝ)
    (hK : 1 ≤ K) (hγ : 0 < γ) (hwMin : 0 < wMin) (hw : wMin < wMax) :
    ∃ C_up : ℝ, 0 < C_up ∧
      ∀ (n b : ℝ) (_hn : 0 < n) (hb : 0 < b) (_hb_le : b ≤ S.b0),
        ∃ (lamHat mHat : PPPConfig → (Fin K → ℝ)),
          Measurable lamHat ∧ Measurable mHat ∧
          ∀ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
            IsFiniteMixtureSpec S.lamMin S.lamMax S.V lam vel →
            (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) →
            (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) →
            IsAlwaysVisible S b hb (finiteMixture lam vel) →
            B ∈ S.bg.carrier →
            let rate := min 1 (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)
            (∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam)
              ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B) ≤
                ENNReal.ofReal (C_up * rate)) ∧
            (∫⁻ ω, ENNReal.ofReal (dist (mHat ω) (fun i => massOfLambda S.mN (lam i)))
              ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B) ≤
                ENNReal.ofReal (C_up * rate)) := by
  obtain ⟨L_sep, hL_pos, hstab⟩ :=
    separated_moment_stability (K := K) S.hlamMin S.hlam hγ hwMin (hK := hK)
  have hMmax_pos : 0 < (K : ℝ) * wMax := by
    have : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have : 0 < wMax := lt_trans hwMin hw
    positivity
  obtain ⟨C_mom, hCmom_pos, hmom_rate⟩ :=
    momentHat_rate S K ((K : ℝ) * wMax) hK hMmax_pos
  obtain ⟨c1, c2, _hc1, hc2, hbiLip⟩ :=
    massOfLambda_biLipschitz S.mN S.lamMin S.lamMax S.hmN S.hlamMin S.hlam S.hlamMax
  set C_base : ℝ := max (S.lamMax - S.lamMin) (L_sep * (1 + 2 * C_mom))
  have hCbase_pos : 0 < C_base := by
    have : 0 < S.lamMax - S.lamMin := sub_pos.mpr S.hlam
    exact lt_of_lt_of_le this (le_max_left _ _)
  set C_up : ℝ := max 1 c2 * C_base
  have hCup_pos : 0 < C_up := by
    have : (0 : ℝ) < max 1 c2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  refine ⟨C_up, hCup_pos, ?_⟩
  intro n b hn hb hb_le
  set rate : ℝ := min 1 (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)
  have hrate_pos : 0 < rate := by
    have : 0 < n ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn _
    have : 0 < (b ^ (2 * K))⁻¹ := inv_pos.mpr (pow_pos hb _)
    exact lt_min zero_lt_one (mul_pos ‹_› ‹_›)
  -- Compact parameter space Θ
  let Θ : Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
    {θ | (∀ i, θ.1 i ∈ Set.Icc S.lamMin S.lamMax) ∧
         (∀ i j : Fin K, i < j → θ.1 i + γ ≤ θ.1 j) ∧
         (∀ i, θ.2 i ∈ Set.Icc wMin wMax)}
  by_cases hΘ_empty : Θ.Nonempty
  · -- Θ is compact
    have hΘ_compact : IsCompact Θ := by
      have hbox : IsCompact ((Set.pi Set.univ fun _ : Fin K => Set.Icc S.lamMin S.lamMax) ×ˢ
          (Set.pi Set.univ fun _ : Fin K => Set.Icc wMin wMax)) :=
        (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have hsub : Θ ⊆ (Set.pi Set.univ fun _ : Fin K => Set.Icc S.lamMin S.lamMax) ×ˢ
          (Set.pi Set.univ fun _ : Fin K => Set.Icc wMin wMax) := by
        rintro ⟨l, w⟩ ⟨hl, _, hw'⟩
        exact ⟨fun i _ => hl i, fun i _ => hw' i⟩
      have hclosed : IsClosed Θ := by
        have h1 : IsClosed {θ : (Fin K → ℝ) × (Fin K → ℝ) | ∀ i, θ.1 i ∈ Set.Icc S.lamMin S.lamMax} := by
          have : {θ : (Fin K → ℝ) × (Fin K → ℝ) | ∀ i, θ.1 i ∈ Set.Icc S.lamMin S.lamMax} =
              ⋂ i : Fin K, {θ | S.lamMin ≤ θ.1 i ∧ θ.1 i ≤ S.lamMax} := by ext θ; simp
          rw [this]
          exact isClosed_iInter fun i =>
            (isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)).inter
              (isClosed_le ((continuous_apply i).comp continuous_fst) continuous_const)
        have h2 : IsClosed {θ : (Fin K → ℝ) × (Fin K → ℝ) | ∀ i j : Fin K, i < j → θ.1 i + γ ≤ θ.1 j} := by
          have : {θ : (Fin K → ℝ) × (Fin K → ℝ) | ∀ i j : Fin K, i < j → θ.1 i + γ ≤ θ.1 j} =
              ⋂ i : Fin K, ⋂ j : Fin K, ⋂ (_ : i < j), {θ | θ.1 i + γ ≤ θ.1 j} := by ext θ; simp
          rw [this]
          exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
            isClosed_le (((continuous_apply i).comp continuous_fst).add continuous_const)
              ((continuous_apply j).comp continuous_fst)
        have h3 : IsClosed {θ : (Fin K → ℝ) × (Fin K → ℝ) | ∀ i, θ.2 i ∈ Set.Icc wMin wMax} := by
          have : {θ : (Fin K → ℝ) × (Fin K → ℝ) | ∀ i, θ.2 i ∈ Set.Icc wMin wMax} =
              ⋂ i : Fin K, {θ | wMin ≤ θ.2 i ∧ θ.2 i ≤ wMax} := by ext θ; simp
          rw [this]
          exact isClosed_iInter fun i =>
            (isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).inter
              (isClosed_le ((continuous_apply i).comp continuous_snd) continuous_const)
        exact h1.inter (h2.inter h3)
      exact hbox.of_isClosed_subset hclosed hsub
    -- Moment map Φ : Θ → (Fin (2K) → ℝ) is continuous
    let Φ : (Fin K → ℝ) × (Fin K → ℝ) → (Fin (2 * K) → ℝ) :=
      fun θ m => ∑ i : Fin K, θ.2 i * (θ.1 i) ^ (m.1 + 1)
    have hΦ_cont : Continuous Φ := by
      refine continuous_pi fun m => continuous_finsetSum _ fun i _ => ?_
      exact ((continuous_apply i).comp continuous_snd).mul
        (((continuous_apply i).comp continuous_fst).pow (m.1 + 1))
    -- Extract a finite net F ⊆ Θ covering Θ within ℓ¹ moment discrepancy ≤ rate
    set r : ℝ := rate / (2 * (K : ℝ))
    have hr_pos : 0 < r := by
      have : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
      positivity
    let U : Θ → Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
      fun θ₀ => Φ ⁻¹' Metric.ball (Φ θ₀.1) r
    have hU_open : ∀ θ₀ : Θ, IsOpen (U θ₀) := fun θ₀ => Metric.isOpen_ball.preimage hΦ_cont
    have hU_cov : Θ ⊆ ⋃ θ₀ : Θ, U θ₀ := by
      intro θ hθ
      exact Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self hr_pos⟩
    obtain ⟨t, ht_cov⟩ := hΘ_compact.elim_finite_subcover U hU_open hU_cov
    obtain ⟨θ_init, hθ_init⟩ := hΘ_empty
    -- Build finite nonempty list of net elements in Θ
    let netList : List ((Fin K → ℝ) × (Fin K → ℝ)) := (t.toList).map Subtype.val
    have hnet_mem_Θ : ∀ θ ∈ θ_init :: netList, θ ∈ Θ := by
      intro θ hθ
      rcases List.mem_cons.mp hθ with rfl | h1
      · exact hθ_init
      · rcases List.mem_map.mp h1 with ⟨⟨θ', hθ'⟩, _, rfl⟩
        exact hθ'
    have hnet_cov : ∀ θ ∈ Θ, ∃ θ' ∈ θ_init :: netList,
        ∑ k ∈ Finset.Icc 1 (2 * K),
          |∑ i : Fin K, θ.2 i * (θ.1 i) ^ k - ∑ i : Fin K, θ'.2 i * (θ'.1 i) ^ k| ≤ rate := by
      intro θ hθ
      have hmemU := ht_cov hθ
      rw [Set.mem_iUnion₂] at hmemU
      rcases hmemU with ⟨θ₀, hθ₀_t, hball⟩
      refine ⟨θ₀.1, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨θ₀, Finset.mem_toList.mpr hθ₀_t, rfl⟩), ?_⟩
      have hdist : ∀ m : Fin (2 * K), |Φ θ m - Φ θ₀.1 m| ≤ r := by
        intro m
        have := (dist_pi_lt_iff hr_pos).mp (Metric.mem_ball.mp hball) m
        rw [Real.dist_eq] at this
        exact le_of_lt this
      calc ∑ k ∈ Finset.Icc 1 (2 * K),
              |∑ i : Fin K, θ.2 i * (θ.1 i) ^ k - ∑ i : Fin K, θ₀.1.2 i * (θ₀.1.1 i) ^ k|
          ≤ ∑ _k ∈ Finset.Icc 1 (2 * K), r := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Icc] at hk
            exact hdist ⟨k - 1, by omega⟩ |> fun h => by
              have hk1 : (k - 1) + 1 = k := by omega
              simpa [Φ, hk1] using h
        _ = (Finset.Icc 1 (2 * K)).card * r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 * (K : ℝ)) * (rate / (2 * (K : ℝ))) := by
            have hcard : (Finset.Icc 1 (2 * K)).card = 2 * K := by rw [Nat.card_Icc]; omega
            rw [hcard]; dsimp only [r]; push_cast; ring
        _ = rate := by
            have h2K : (2 * (K : ℝ)) ≠ 0 := by
              have : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
              positivity
            field_simp [h2K]
    -- Define the empirical minimum-distance score and measurable argmin estimator
    let score : ((Fin K → ℝ) × (Fin K → ℝ)) → PPPConfig → ℝ := fun θ ω =>
      ∑ k ∈ Finset.Icc 1 (2 * K),
        |(∑ i : Fin K, θ.2 i * (θ.1 i) ^ k) - momentHat S b hb n k ω|
    have hscore_meas : ∀ θ, Measurable (score θ) := by
      intro θ
      refine Finset.measurable_sum _ fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      exact (measurable_const.sub (measurable_momentHat S b hb n hk.1)).abs
    let θHat : PPPConfig → (Fin K → ℝ) × (Fin K → ℝ) :=
      measurableArgmin score θ_init netList
    obtain ⟨hθHat_meas, _, hθHat_mem, hθHat_min⟩ :=
      measurableArgmin_spec score hscore_meas θ_init netList
    let lamHat : PPPConfig → (Fin K → ℝ) := fun ω => (θHat ω).1
    let mHat : PPPConfig → (Fin K → ℝ) := fun ω i => massOfLambda S.mN (lamHat ω i)
    have hlamHat_meas : Measurable lamHat := measurable_fst.comp hθHat_meas
    have hmHat_meas : Measurable mHat :=
      measurable_pi_iff.mpr fun i => (measurable_massOfLambda S.mN).comp ((measurable_pi_apply i).comp hlamHat_meas)
    refine ⟨lamHat, mHat, hlamHat_meas, hmHat_meas, ?_⟩
    intro lam vel B hspec hsep hwt hvis hB
    set ρ := finiteMixture lam vel
    set ℙ := poissonObsMeasure S b hb n ρ B
    have hcomp : IsCompactJointMeasure S.lamMin S.lamMax S.V ρ :=
      isCompactJointMeasure_of_finiteMixtureSpec hspec
    have : IsFiniteMeasure (baseObsMeasure S.T S.U) := baseObsMeasure_isFinite (le_of_lt S.hTU)
    have : IsFiniteMeasure (poissonIntensity S b hb n ρ B) :=
      poissonIntensity_isFinite S hb hb_le hn hcomp hB
    have hP_univ : ℙ Set.univ = 1 := poissonLaw_univ (poissonIntensity S b hb n ρ B)
    let θ : (Fin K → ℝ) × (Fin K → ℝ) := (lam, fun i => (vel i Set.univ).toReal)
    have hθ_in : θ ∈ Θ := ⟨hspec.mem_Icc, hsep, hwt⟩
    have hlam_bound : ∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam) ∂ℙ ≤
        ENNReal.ofReal (C_base * rate) := by
      by_cases hrate1 : 1 ≤ n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹
      · have hrate_eq : rate = 1 := min_eq_left hrate1
        have hpt : ∀ ω, ENNReal.ofReal (dist (lamHat ω) lam) ≤ ENNReal.ofReal (C_base * rate) := by
          intro ω
          refine ENNReal.ofReal_le_ofReal ?_
          have hmem_ω := hnet_mem_Θ (θHat ω) (hθHat_mem ω)
          have hdist_le : dist (lamHat ω) lam ≤ S.lamMax - S.lamMin := by
            rw [dist_pi_le_iff (sub_nonneg.mpr S.hlam.le)]
            intro i
            rw [Real.dist_eq, abs_le]
            have h1 := hmem_ω.1 i
            have h2 := hspec.mem_Icc i
            dsimp only [lamHat]
            constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
          calc dist (lamHat ω) lam ≤ S.lamMax - S.lamMin := hdist_le
            _ ≤ C_base := le_max_left _ _
            _ = C_base * rate := by rw [hrate_eq, mul_one]
        calc ∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam) ∂ℙ
            ≤ ∫⁻ _ω, ENNReal.ofReal (C_base * rate) ∂ℙ := lintegral_mono hpt
          _ = ENNReal.ofReal (C_base * rate) := by rw [lintegral_const, hP_univ, mul_one]
      · push Not at hrate1
        have hrate_eq : rate = n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹ := min_eq_right hrate1.le
        obtain ⟨θ', hθ'_net, hθ'_close⟩ := hnet_cov θ hθ_in
        set E_err : PPPConfig → ℝ := fun ω =>
          ∑ k ∈ Finset.Icc 1 (2 * K), |momentHat S b hb n k ω - ∫ p, p.1 ^ k ∂ρ|
        have hmom_eq : ∀ k : ℕ, ∫ p : ℝ × Vec3, p.1 ^ k ∂ρ =
            ∑ i : Fin K, θ.2 i * (θ.1 i) ^ k := fun k =>
          integral_pow_finiteMixture lam vel hspec.isFinite k
        have hpt : ∀ ω, dist (lamHat ω) lam ≤ L_sep * (rate + 2 * E_err ω) := by
          intro ω
          have hmem_ω := hnet_mem_Θ (θHat ω) (hθHat_mem ω)
          have hstab_ω := hstab (θHat ω).1 lam (θHat ω).2 θ.2 hmem_ω.1 hspec.mem_Icc
            hmem_ω.2.1 hsep (fun i => (hmem_ω.2.2 i).1) (fun i => (hwt i).1)
          have hmin_ω : score (θHat ω) ω ≤ score θ' ω := hθHat_min ω θ' hθ'_net
          have hscore_θ' : score θ' ω ≤ rate + E_err ω := by
            have htri : score θ' ω ≤
                (∑ k ∈ Finset.Icc 1 (2 * K),
                  |∑ i : Fin K, θ.2 i * (θ.1 i) ^ k - ∑ i : Fin K, θ'.2 i * (θ'.1 i) ^ k|) +
                E_err ω := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun k _ => ?_
              rw [hmom_eq k]
              have heq : (∑ i : Fin K, θ'.2 i * (θ'.1 i) ^ k) - momentHat S b hb n k ω =
                  -((∑ i : Fin K, θ.2 i * (θ.1 i) ^ k) - (∑ i : Fin K, θ'.2 i * (θ'.1 i) ^ k)) -
                  (momentHat S b hb n k ω - ∑ i : Fin K, θ.2 i * (θ.1 i) ^ k) := by ring
              calc |(∑ i : Fin K, θ'.2 i * (θ'.1 i) ^ k) - momentHat S b hb n k ω|
                  = |-((∑ i : Fin K, θ.2 i * (θ.1 i) ^ k) - (∑ i : Fin K, θ'.2 i * (θ'.1 i) ^ k)) -
                      (momentHat S b hb n k ω - ∑ i : Fin K, θ.2 i * (θ.1 i) ^ k)| := by rw [heq]
                _ ≤ |-((∑ i : Fin K, θ.2 i * (θ.1 i) ^ k) - (∑ i : Fin K, θ'.2 i * (θ'.1 i) ^ k))| +
                      |momentHat S b hb n k ω - ∑ i : Fin K, θ.2 i * (θ.1 i) ^ k| := abs_sub _ _
                _ = |(∑ i : Fin K, θ.2 i * (θ.1 i) ^ k) - (∑ i : Fin K, θ'.2 i * (θ'.1 i) ^ k)| +
                      |momentHat S b hb n k ω - ∑ i : Fin K, θ.2 i * (θ.1 i) ^ k| := by rw [abs_neg]
            linarith
          have hdiff_ω : ∑ k ∈ Finset.Icc 1 (2 * K),
              |∑ i : Fin K, (θHat ω).2 i * ((θHat ω).1 i) ^ k -
               ∑ j : Fin K, θ.2 j * (θ.1 j) ^ k| ≤ rate + 2 * E_err ω := by
            have htri : ∑ k ∈ Finset.Icc 1 (2 * K),
                |∑ i : Fin K, (θHat ω).2 i * ((θHat ω).1 i) ^ k -
                 ∑ j : Fin K, θ.2 j * (θ.1 j) ^ k| ≤ score (θHat ω) ω + E_err ω := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun k _ => ?_
              rw [hmom_eq k]
              have heq : (∑ i : Fin K, (θHat ω).2 i * ((θHat ω).1 i) ^ k) -
                  (∑ j : Fin K, θ.2 j * (θ.1 j) ^ k) =
                  ((∑ i : Fin K, (θHat ω).2 i * ((θHat ω).1 i) ^ k) - momentHat S b hb n k ω) +
                  (momentHat S b hb n k ω - ∑ j : Fin K, θ.2 j * (θ.1 j) ^ k) := by ring
              rw [heq]
              exact abs_add_le _ _
            linarith
          exact le_trans hstab_ω (mul_le_mul_of_nonneg_left hdiff_ω hL_pos.le)
        have hρ_mass : (ρ Set.univ).toReal ≤ (K : ℝ) * wMax := by
          rw [finiteMixture_univ_toReal lam vel hspec.isFinite]
          calc ∑ j : Fin K, (vel j Set.univ).toReal
              ≤ ∑ _j : Fin K, wMax := Finset.sum_le_sum fun j _ => (hwt j).2
            _ = (K : ℝ) * wMax := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hE_rate : ∫⁻ ω, ENNReal.ofReal (E_err ω) ∂ℙ ≤ ENNReal.ofReal (C_mom * rate) := by
          have h := (hmom_rate n b hn hb hb_le ρ B hcomp hρ_mass hvis hB).2
          simpa [E_err, ℙ, ρ, hrate_eq, mul_assoc] using h
        have hE_nn : ∀ ω, 0 ≤ E_err ω := fun ω => Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hE_meas : Measurable (fun ω => ENNReal.ofReal (E_err ω)) := by
          refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun k hk => ?_)
          rw [Finset.mem_Icc] at hk
          exact ((measurable_momentHat S b hb n hk.1).sub measurable_const).abs
        calc ∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam) ∂ℙ
            ≤ ∫⁻ ω, (ENNReal.ofReal (L_sep * rate) +
                ENNReal.ofReal (L_sep * 2) * ENNReal.ofReal (E_err ω)) ∂ℙ := by
              refine lintegral_mono fun ω => ?_
              calc ENNReal.ofReal (dist (lamHat ω) lam)
                  ≤ ENNReal.ofReal (L_sep * (rate + 2 * E_err ω)) := ENNReal.ofReal_le_ofReal (hpt ω)
                _ = ENNReal.ofReal (L_sep * rate + (L_sep * 2) * E_err ω) := by ring_nf
                _ = ENNReal.ofReal (L_sep * rate) + ENNReal.ofReal ((L_sep * 2) * E_err ω) :=
                    ENNReal.ofReal_add (mul_nonneg hL_pos.le hrate_pos.le)
                      (mul_nonneg (by positivity) (hE_nn ω))
                _ = ENNReal.ofReal (L_sep * rate) +
                      ENNReal.ofReal (L_sep * 2) * ENNReal.ofReal (E_err ω) := by
                    congr 1; exact ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (L_sep * rate) +
                ENNReal.ofReal (L_sep * 2) * ∫⁻ ω, ENNReal.ofReal (E_err ω) ∂ℙ := by
              rw [lintegral_add_left measurable_const, lintegral_const, hP_univ, mul_one,
                lintegral_const_mul _ hE_meas]
          _ ≤ ENNReal.ofReal (L_sep * rate) +
                ENNReal.ofReal (L_sep * 2) * ENNReal.ofReal (C_mom * rate) := by
              gcongr
          _ = ENNReal.ofReal (L_sep * (1 + 2 * C_mom) * rate) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (mul_nonneg hL_pos.le hrate_pos.le) (by positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal (C_base * rate) := by
              refine ENNReal.ofReal_le_ofReal ?_
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) hrate_pos.le
    -- Deduce both lamHat and mHat bounds
    refine ⟨?_, ?_⟩
    · exact le_trans hlam_bound (ENNReal.ofReal_le_ofReal (by
        dsimp only [C_up]
        calc C_base * rate = 1 * (C_base * rate) := (one_mul _).symm
          _ ≤ max 1 c2 * (C_base * rate) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hCbase_pos.le hrate_pos.le)
          _ = max 1 c2 * C_base * rate := by ring))
    · have hm_pt : ∀ ω, dist (mHat ω) (fun i => massOfLambda S.mN (lam i)) ≤ c2 * dist (lamHat ω) lam := by
        intro ω
        have hmem_ω := hnet_mem_Θ (θHat ω) (hθHat_mem ω)
        rw [dist_pi_le_iff (mul_nonneg hc2.le dist_nonneg)]
        intro i
        rw [Real.dist_eq]
        calc |massOfLambda S.mN (lamHat ω i) - massOfLambda S.mN (lam i)|
            ≤ c2 * |lamHat ω i - lam i| := (hbiLip _ (hmem_ω.1 i) _ (hspec.mem_Icc i)).2
          _ = c2 * dist (lamHat ω i) (lam i) := by rw [Real.dist_eq]
          _ ≤ c2 * dist (lamHat ω) lam := mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ i) hc2.le
      have hdist_meas : Measurable (fun ω => ENNReal.ofReal (dist (lamHat ω) lam)) :=
        ENNReal.measurable_ofReal.comp (hlamHat_meas.dist measurable_const)
      calc ∫⁻ ω, ENNReal.ofReal (dist (mHat ω) (fun i => massOfLambda S.mN (lam i))) ∂ℙ
          ≤ ∫⁻ ω, ENNReal.ofReal c2 * ENNReal.ofReal (dist (lamHat ω) lam) ∂ℙ := by
            refine lintegral_mono fun ω => ?_
            rw [← ENNReal.ofReal_mul hc2.le]
            exact ENNReal.ofReal_le_ofReal (hm_pt ω)
        _ = ENNReal.ofReal c2 * ∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam) ∂ℙ :=
            lintegral_const_mul _ hdist_meas
        _ ≤ ENNReal.ofReal c2 * ENNReal.ofReal (C_base * rate) := by gcongr
        _ = ENNReal.ofReal (c2 * C_base * rate) := by
            rw [← ENNReal.ofReal_mul hc2.le]; congr 1; ring
        _ ≤ ENNReal.ofReal (C_up * rate) := by
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [C_up]
            have h1 : c2 * C_base ≤ max 1 c2 * C_base :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hCbase_pos.le
            exact mul_le_mul_of_nonneg_right h1 hrate_pos.le
  · -- Vacuous case: Θ is empty, so no valid separated mixture exists
    refine ⟨fun _ _ => S.lamMin, fun _ _ => massOfLambda S.mN S.lamMin,
      measurable_const, measurable_const, ?_⟩
    intro lam vel _ hspec hsep hwt _ _
    exfalso
    exact hΘ_empty ⟨(lam, fun i => (vel i Set.univ).toReal), hspec.mem_Icc, hsep, hwt⟩

/-! ## 4. Confluent Node Family and Weight Asymptotics for the Lower Bound -/

/-- Confluent `(2K+1)`-point node configuration `X₀ = 0`, `X_{2i+1} = x_i`,
`X_{2i+2} = x_i + ε s_i` used in the lower bound of Theorem 6. -/
private noncomputable def sepNodes {K : ℕ} (x s : Fin K → ℝ) (ε : ℝ) : Fin (2 * K + 1) → ℝ :=
  fun k =>
    if hk0 : k.1 = 0 then 0
    else if hodd : k.1 % 2 = 1 then x ⟨(k.1 - 1) / 2, by omega⟩
    else x ⟨(k.1 - 2) / 2, by omega⟩ + ε * s ⟨(k.1 - 2) / 2, by omega⟩

private lemma sepNodes_zero {K : ℕ} (x s : Fin K → ℝ) (ε : ℝ) :
    sepNodes x s ε 0 = 0 := by
  simp [sepNodes]

private lemma sepNodes_oddNeg {K : ℕ} (x s : Fin K → ℝ) (ε : ℝ) (i : Fin K) :
    sepNodes x s ε (oddNegIdx i) = x i := by
  unfold sepNodes
  have h1 : (oddNegIdx i).1 ≠ 0 := by simp [oddNegIdx]
  have h2 : (oddNegIdx i).1 % 2 = 1 := by simp [oddNegIdx]
  rw [dite_eq_right h1, dite_eq_left h2]
  congr 1; apply Fin.ext; simp [oddNegIdx]

private lemma sepNodes_evenPos {K : ℕ} (x s : Fin K → ℝ) (ε : ℝ) (i : Fin K) :
    sepNodes x s ε (evenPosIdx i) = x i + ε * s i := by
  unfold sepNodes
  have h1 : (evenPosIdx i).1 ≠ 0 := by simp [evenPosIdx]
  have h2 : (evenPosIdx i).1 % 2 ≠ 1 := by simp [evenPosIdx]
  rw [dite_eq_right h1, dite_eq_right h2]
  have hidx : (⟨((evenPosIdx i).1 - 2) / 2, by omega⟩ : Fin K) = i := by
    apply Fin.ext; simp [evenPosIdx]
  rw [hidx]

private lemma sepNodes_strictMono {K : ℕ} {x s : Fin K → ℝ} {ε lamMin γ : ℝ}
    (hlamMin : 0 < lamMin) (hγ : 0 < γ) (hε : 0 < ε)
    (hx_lo : ∀ i, lamMin < x i) (hs : ∀ i, 0 < s i)
    (hgap : ∀ i j : Fin K, i < j → x i + ε * s i + γ < x j) :
    StrictMono (sepNodes x s ε) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k => ?_
  by_cases hk0 : k.1 = 0
  · have hcast : k.castSucc = 0 := Fin.ext hk0
    have hsucc : k.succ = oddNegIdx ⟨0, by omega⟩ := Fin.ext (by simp [oddNegIdx]; omega)
    rw [hcast, hsucc, sepNodes_zero, sepNodes_oddNeg]
    exact lt_trans hlamMin (hx_lo ⟨0, by omega⟩)
  · by_cases hodd : k.1 % 2 = 1
    · let i : Fin K := ⟨(k.1 - 1) / 2, by omega⟩
      have hcast : k.castSucc = oddNegIdx i := Fin.ext (by simp [oddNegIdx, i]; omega)
      have hsucc : k.succ = evenPosIdx i := Fin.ext (by simp [evenPosIdx, i]; omega)
      rw [hcast, hsucc, sepNodes_oddNeg, sepNodes_evenPos]
      have : 0 < ε * s i := mul_pos hε (hs i)
      linarith
    · let i : Fin K := ⟨(k.1 - 2) / 2, by omega⟩
      let j : Fin K := ⟨(k.1 - 2) / 2 + 1, by omega⟩
      have hcast : k.castSucc = evenPosIdx i := Fin.ext (by simp [evenPosIdx, i]; omega)
      have hsucc : k.succ = oddNegIdx j := Fin.ext (by simp [oddNegIdx, j]; omega)
      rw [hcast, hsucc, sepNodes_evenPos, sepNodes_oddNeg]
      have hij : i < j := by show i.1 < j.1; dsimp [i, j]; omega
      have := hgap i j hij
      linarith

/-- Product over all `Fin (2*K + 1)` splits into `k = 0`, all `oddNegIdx i`, and all `evenPosIdx i`. -/
private lemma prod_fin_twoK_add_one {K : ℕ} (f : Fin (2 * K + 1) → ℝ) :
    ∏ k : Fin (2 * K + 1), f k =
      f 0 * (∏ i : Fin K, f (oddNegIdx i)) * (∏ i : Fin K, f (evenPosIdx i)) := by
  let S0 : Finset (Fin (2 * K + 1)) := {0}
  let Sodd : Finset (Fin (2 * K + 1)) := Finset.univ.image oddNegIdx
  let Seven : Finset (Fin (2 * K + 1)) := Finset.univ.image evenPosIdx
  have hdisj1 : Disjoint S0 Sodd := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_singleton] at hk1; subst hk1
    rcases Finset.mem_image.mp hk2 with ⟨i, _, hi⟩
    have := congrArg Fin.val hi; simp [oddNegIdx] at this
  have hdisj2 : Disjoint (S0 ∪ Sodd) Seven := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_image.mp hk2 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp hk1 with h0 | ho
    · rw [Finset.mem_singleton] at h0
      have := congrArg Fin.val h0; simp [evenPosIdx] at this
    · rcases Finset.mem_image.mp ho with ⟨i, _, hi⟩
      have := congrArg Fin.val hi; simp [oddNegIdx, evenPosIdx] at this; omega
  have huniv : (Finset.univ : Finset (Fin (2 * K + 1))) = (S0 ∪ Sodd) ∪ Seven := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      true_iff, S0, Sodd, Seven]
    by_cases hk0 : k.1 = 0
    · exact Or.inl (Or.inl (Fin.ext hk0))
    · by_cases hodd : k.1 % 2 = 1
      · refine Or.inl (Or.inr ⟨⟨(k.1 - 1) / 2, by omega⟩, trivial, Fin.ext ?_⟩)
        simp [oddNegIdx]; omega
      · refine Or.inr ⟨⟨(k.1 - 2) / 2, by omega⟩, trivial, Fin.ext ?_⟩
        simp [evenPosIdx]; omega
  have hinj_odd : Function.Injective (oddNegIdx (K := K)) := by
    intro a b h; apply Fin.ext; have := congrArg Fin.val h; simp [oddNegIdx] at this; omega
  have hinj_even : Function.Injective (evenPosIdx (K := K)) := by
    intro a b h; apply Fin.ext; have := congrArg Fin.val h; simp [evenPosIdx] at this; omega
  rw [huniv, Finset.prod_union hdisj2, Finset.prod_union hdisj1, Finset.prod_singleton,
    Finset.prod_image (fun a _ b _ h => hinj_odd h),
    Finset.prod_image (fun a _ b _ h => hinj_even h)]

private lemma confluentWeight_oddNeg_abs {K : ℕ} (x s : Fin K → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (i : Fin K) :
    ε * |confluentWeight (sepNodes x s ε) (oddNegIdx i)| =
      (s i * x i * ∏ j ∈ Finset.univ.erase i,
        (|x i - x j| * |x i - (x j + ε * s j)|))⁻¹ := by
  set X := sepNodes x s ε
  let g : Fin (2 * K + 1) → ℝ := fun k => if k = oddNegIdx i then 1 else |X (oddNegIdx i) - X k|
  have hprod_eq : ∏ k ∈ Finset.univ.erase (oddNegIdx i), |X (oddNegIdx i) - X k| =
      ∏ k : Fin (2 * K + 1), g k := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ (oddNegIdx i))]
    have hg0 : g (oddNegIdx i) = 1 := ite_eq_left rfl
    rw [hg0, one_mul]
    refine Finset.prod_congr rfl fun k hk => (ite_eq_right (Finset.mem_erase.mp hk).1).symm
  have hg_split := prod_fin_twoK_add_one g
  have h0_ne : (0 : Fin (2 * K + 1)) ≠ oddNegIdx i := by
    intro h; have := congrArg Fin.val h; simp [oddNegIdx] at this
  have h_g0 : g 0 = x i := by
    simp only [g, ite_eq_right h0_ne, X, sepNodes_oddNeg, sepNodes_zero, sub_zero, abs_of_pos (hx i)]
  have h_godd : ∏ j : Fin K, g (oddNegIdx j) = ∏ j ∈ Finset.univ.erase i, |x i - x j| := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hself : g (oddNegIdx i) = 1 := ite_eq_left rfl
    rw [hself, one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : oddNegIdx j ≠ oddNegIdx i := by
      intro h; have := congrArg Fin.val h; simp [oddNegIdx] at this
      exact (Finset.mem_erase.mp hj).1 (Fin.ext (by omega))
    simp only [g, ite_eq_right hne, X, sepNodes_oddNeg]
  have h_geven : ∏ j : Fin K, g (evenPosIdx j) =
      (ε * s i) * ∏ j ∈ Finset.univ.erase i, |x i - (x j + ε * s j)| := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · have hne : evenPosIdx i ≠ oddNegIdx i := by
        intro h; have := congrArg Fin.val h; simp [evenPosIdx, oddNegIdx] at this
      simp only [g, ite_eq_right hne, X, sepNodes_oddNeg, sepNodes_evenPos]
      have heq : x i - (x i + ε * s i) = -(ε * s i) := by ring
      rw [heq, abs_neg, abs_of_pos (mul_pos hε (hs i))]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hne : evenPosIdx j ≠ oddNegIdx i := by
        intro h; have := congrArg Fin.val h; simp [evenPosIdx, oddNegIdx] at this; omega
      simp only [g, ite_eq_right hne, X, sepNodes_oddNeg, sepNodes_evenPos]
  have hden : ∏ k ∈ Finset.univ.erase (oddNegIdx i), |X (oddNegIdx i) - X k| =
      ε * (s i * x i * ∏ j ∈ Finset.univ.erase i, (|x i - x j| * |x i - (x j + ε * s j)|)) := by
    rw [hprod_eq, hg_split, h_g0, h_godd, h_geven, Finset.prod_mul_distrib]
    ring
  unfold confluentWeight
  rw [abs_inv, Finset.abs_prod, hden, mul_inv, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), one_mul]

private lemma confluentWeight_evenPos_abs {K : ℕ} (x s : Fin K → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (i : Fin K) :
    ε * |confluentWeight (sepNodes x s ε) (evenPosIdx i)| =
      (s i * (x i + ε * s i) * ∏ j ∈ Finset.univ.erase i,
        (|x i + ε * s i - x j| * |x i + ε * s i - (x j + ε * s j)|))⁻¹ := by
  set X := sepNodes x s ε
  let g : Fin (2 * K + 1) → ℝ := fun k => if k = evenPosIdx i then 1 else |X (evenPosIdx i) - X k|
  have hprod_eq : ∏ k ∈ Finset.univ.erase (evenPosIdx i), |X (evenPosIdx i) - X k| =
      ∏ k : Fin (2 * K + 1), g k := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ (evenPosIdx i))]
    have hg0 : g (evenPosIdx i) = 1 := ite_eq_left rfl
    rw [hg0, one_mul]
    refine Finset.prod_congr rfl fun k hk => (ite_eq_right (Finset.mem_erase.mp hk).1).symm
  have hg_split := prod_fin_twoK_add_one g
  have h0_ne : (0 : Fin (2 * K + 1)) ≠ evenPosIdx i := by
    intro h; have := congrArg Fin.val h; simp [evenPosIdx] at this
  have h_g0 : g 0 = x i + ε * s i := by
    simp only [g, ite_eq_right h0_ne, X, sepNodes_evenPos, sepNodes_zero, sub_zero]
    exact abs_of_pos (add_pos (hx i) (mul_pos hε (hs i)))
  have h_godd : ∏ j : Fin K, g (oddNegIdx j) =
      (ε * s i) * ∏ j ∈ Finset.univ.erase i, |x i + ε * s i - x j| := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · have hne : oddNegIdx i ≠ evenPosIdx i := by
        intro h; have := congrArg Fin.val h; simp [evenPosIdx, oddNegIdx] at this
      simp only [g, ite_eq_right hne, X, sepNodes_oddNeg, sepNodes_evenPos]
      have heq : x i + ε * s i - x i = ε * s i := by ring
      rw [heq, abs_of_pos (mul_pos hε (hs i))]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hne : oddNegIdx j ≠ evenPosIdx i := by
        intro h; have := congrArg Fin.val h; simp [evenPosIdx, oddNegIdx] at this; omega
      simp only [g, ite_eq_right hne, X, sepNodes_oddNeg, sepNodes_evenPos]
  have h_geven : ∏ j : Fin K, g (evenPosIdx j) =
      ∏ j ∈ Finset.univ.erase i, |x i + ε * s i - (x j + ε * s j)| := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hself : g (evenPosIdx i) = 1 := ite_eq_left rfl
    rw [hself, one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : evenPosIdx j ≠ evenPosIdx i := by
      intro h; have := congrArg Fin.val h; simp [evenPosIdx] at this
      exact (Finset.mem_erase.mp hj).1 (Fin.ext (by omega))
    simp only [g, ite_eq_right hne, X, sepNodes_evenPos]
  have hden : ∏ k ∈ Finset.univ.erase (evenPosIdx i), |X (evenPosIdx i) - X k| =
      ε * (s i * (x i + ε * s i) * ∏ j ∈ Finset.univ.erase i,
        (|x i + ε * s i - x j| * |x i + ε * s i - (x j + ε * s j)|)) := by
    rw [hprod_eq, hg_split, h_g0, h_godd, h_geven, Finset.prod_mul_distrib]
    ring
  unfold confluentWeight
  rw [abs_inv, Finset.abs_prod, hden, mul_inv, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), one_mul]

/-! ## 5. Lower Bound of Theorem 6 -/

private lemma thm6_lower
    (S : MinimaxSetup) (K : ℕ) (γ wMin wMax : ℝ)
    (hK : 1 ≤ K) (hγ : 0 < γ) (hwMin : 0 < wMin) (hw : wMin < wMax)
    (hx_ex : ∃ x : Fin K → ℝ,
      (∀ i, S.lamMin < x i ∧ x i < S.lamMax) ∧
      (∀ i j : Fin K, i < j → x i + γ < x j))
    (hroom : HasOuterShellRoom S K) :
    ∃ c_lo : ℝ, 0 < c_lo ∧
      ∀ (n b : ℝ) (_hn : 0 < n) (hb : 0 < b) (_hb_le : b ≤ S.b0),
        let rate := min 1 (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)
        (∀ lamHat : PPPConfig → (Fin K → ℝ), Measurable lamHat →
          ∃ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
            IsFiniteMixtureSpec S.lamMin S.lamMax S.V lam vel ∧
            (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) ∧
            (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) ∧
            IsAlwaysVisible S b hb (finiteMixture lam vel) ∧
            B ∈ S.bg.carrier ∧
            ENNReal.ofReal (c_lo * rate) ≤
              ∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam)
                ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B)) ∧
        (∀ mHat : PPPConfig → (Fin K → ℝ), Measurable mHat →
          ∃ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
            IsFiniteMixtureSpec S.lamMin S.lamMax S.V lam vel ∧
            (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) ∧
            (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) ∧
            IsAlwaysVisible S b hb (finiteMixture lam vel) ∧
            B ∈ S.bg.carrier ∧
            ENNReal.ofReal (c_lo * rate) ≤
              ∫⁻ ω, ENNReal.ofReal (dist (mHat ω) (fun i => massOfLambda S.mN (lam i)))
                ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B)) := by
  obtain ⟨x, hx_in, hx_gap⟩ := hx_ex
  obtain ⟨δ0, hδ0, hV_room, hU_room⟩ := hroom
  set m : ℕ := 2 * K
  set H : ℝ := (m : ℝ) * Real.sqrt S.lamMax * Real.sqrt (S.a ^ 2 + S.b0 ^ 2)
  set J : ℝ := Real.sqrt S.lamMax * (S.a + S.b0)
  set L : ℝ := Real.sqrt S.T + H + J + δ0
  have hH_nn : 0 ≤ H := by positivity
  have hJ_nn : 0 ≤ J := by
    have : 0 ≤ S.a + S.b0 := add_nonneg S.ha.le S.hb0.le
    positivity
  have hL_pos : 0 < L := by
    have : 0 ≤ Real.sqrt S.T := Real.sqrt_nonneg _
    linarith
  -- Smooth radial shell bump η₀ (chosen once, independent of n, b, ε)
  obtain ⟨η0, hη_smooth, hη_nn, hη_supp, hη_int⟩ := exists_radial_shell_bump hL_pos hδ0 m
  -- Universal constants from η₀
  set M_bg : ℝ := max 0 (S.lamMin⁻¹ ^ m * (2 * sSup (Set.range (radialMarginal1D η0))))
  set M_D : ℝ := max 0 (2 * (2 * S.a) ^ m *
    sSup (Set.range fun s => |iteratedDeriv (2 * m) (radialMarginal1D η0) s|) /
    (Nat.factorial (2 * m + 1) : ℝ))
  have hMbg_nn : 0 ≤ M_bg := le_max_left _ _
  have hMD_nn : 0 ≤ M_D := le_max_left _ _
  -- Perturbation slopes s_i so that ε |d_k| → wMid simultaneously for all i : Fin K
  set wMid : ℝ := (wMin + wMax) / 2
  have hwMid_lo : wMin < wMid := by dsimp only [wMid]; linarith
  have hwMid_hi : wMid < wMax := by dsimp only [wMid]; linarith
  have hwMid_pos : 0 < wMid := lt_trans hwMin hwMid_lo
  have hx_pos : ∀ i, 0 < x i := fun i => lt_trans S.hlamMin (hx_in i).1
  let P : Fin K → ℝ := fun i => x i * ∏ j ∈ Finset.univ.erase i, (x i - x j) ^ 2
  have hP_pos : ∀ i, 0 < P i := by
    intro i
    refine mul_pos (hx_pos i) (Finset.prod_pos fun j hj => sq_pos_of_ne_zero ?_)
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hx_gap j i hlt; linarith
    · have := hx_gap i j hgt; linarith
  let s : Fin K → ℝ := fun i => (wMid * P i)⁻¹
  have hs_pos : ∀ i, 0 < s i := fun i => inv_pos.mpr (mul_pos hwMid_pos (hP_pos i))
  -- Continuity of weight functions at ε = 0
  let gNeg : Fin K → ℝ → ℝ := fun i ε =>
    (s i * x i * ∏ j ∈ Finset.univ.erase i, (|x i - x j| * |x i - (x j + ε * s j)|))⁻¹
  let gPos : Fin K → ℝ → ℝ := fun i ε =>
    (s i * (x i + ε * s i) * ∏ j ∈ Finset.univ.erase i,
      (|x i + ε * s i - x j| * |x i + ε * s i - (x j + ε * s j)|))⁻¹
  have hgNeg_zero : ∀ i, gNeg i 0 = wMid := by
    intro i
    have hprod : ∏ j ∈ Finset.univ.erase i, (|x i - x j| * |x i - (x j + 0 * s j)|) =
        ∏ j ∈ Finset.univ.erase i, (x i - x j) ^ 2 := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [zero_mul, add_zero, ← sq, sq_abs]
    have hden : s i * x i * ∏ j ∈ Finset.univ.erase i, (x i - x j) ^ 2 = wMid⁻¹ := by
      calc s i * x i * ∏ j ∈ Finset.univ.erase i, (x i - x j) ^ 2
          = s i * P i := by dsimp only [P]; ring
        _ = (wMid * P i)⁻¹ * P i := rfl
        _ = wMid⁻¹ * ((P i)⁻¹ * P i) := by rw [mul_inv, mul_assoc]
        _ = wMid⁻¹ := by rw [inv_mul_cancel₀ (ne_of_gt (hP_pos i)), mul_one]
    dsimp only [gNeg]
    rw [hprod, hden, inv_inv]
  have hgPos_zero : ∀ i, gPos i 0 = wMid := by
    intro i
    have hprod : ∏ j ∈ Finset.univ.erase i,
        (|x i + 0 * s i - x j| * |x i + 0 * s i - (x j + 0 * s j)|) =
        ∏ j ∈ Finset.univ.erase i, (x i - x j) ^ 2 := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [zero_mul, add_zero, zero_mul, add_zero, ← sq, sq_abs]
    have hden : s i * x i * ∏ j ∈ Finset.univ.erase i, (x i - x j) ^ 2 = wMid⁻¹ := by
      calc s i * x i * ∏ j ∈ Finset.univ.erase i, (x i - x j) ^ 2
          = s i * P i := by dsimp only [P]; ring
        _ = (wMid * P i)⁻¹ * P i := rfl
        _ = wMid⁻¹ * ((P i)⁻¹ * P i) := by rw [mul_inv, mul_assoc]
        _ = wMid⁻¹ := by rw [inv_mul_cancel₀ (ne_of_gt (hP_pos i)), mul_one]
    dsimp only [gPos]
    rw [hprod, zero_mul, add_zero, hden, inv_inv]
  have hg_cont : ∀ i, ContinuousAt (gNeg i) 0 ∧ ContinuousAt (gPos i) 0 := by
    intro i
    have hden_ne : s i * x i * ∏ j ∈ Finset.univ.erase i, (|x i - x j| * |x i - (x j + 0 * s j)|) ≠ 0 := by
      have h1 : s i * x i * ∏ j ∈ Finset.univ.erase i, (|x i - x j| * |x i - (x j + 0 * s j)|) = wMid⁻¹ := by
        have := hgNeg_zero i; dsimp only [gNeg] at this
        have := congrArg Inv.inv this; simpa using this
      rw [h1]; exact inv_ne_zero (ne_of_gt hwMid_pos)
    have hden_ne2 : s i * (x i + 0 * s i) * ∏ j ∈ Finset.univ.erase i,
        (|x i + 0 * s i - x j| * |x i + 0 * s i - (x j + 0 * s j)|) ≠ 0 := by
      simpa using hden_ne
    constructor
    · refine ContinuousAt.inv₀ ?_ hden_ne
      exact (Continuous.continuousAt (by fun_prop))
    · refine ContinuousAt.inv₀ ?_ hden_ne2
      exact (Continuous.continuousAt (by fun_prop))
  -- Find a uniform admissibility radius ε_adm > 0
  have hev_all : ∀ᶠ ε : ℝ in nhds 0,
      (∀ i : Fin K, x i + ε * s i < S.lamMax) ∧
      (∀ i j : Fin K, i < j → x i + ε * s i + γ < x j) ∧
      (∀ i : Fin K, gNeg i ε ∈ Set.Icc wMin wMax) ∧
      (∀ i : Fin K, gPos i ε ∈ Set.Icc wMin wMax) ∧
      ε * M_bg ≤ S.bg.δbg := by
    have h1 : ∀ᶠ ε : ℝ in nhds 0, ∀ i : Fin K, x i + ε * s i < S.lamMax := by
      rw [Filter.eventually_all]
      intro i
      have hcont : ContinuousAt (fun ε => x i + ε * s i) 0 :=
        continuousAt_const.add (continuousAt_id.mul continuousAt_const)
      exact hcont.eventually (Iio_mem_nhds (by simpa using (hx_in i).2))
    have h2 : ∀ᶠ ε : ℝ in nhds 0, ∀ i j : Fin K, i < j → x i + ε * s i + γ < x j := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      by_cases hij : i < j
      · have hcont : ContinuousAt (fun ε => x i + ε * s i + γ) 0 :=
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add continuousAt_const
        have hev := hcont.eventually (Iio_mem_nhds (by simpa using hx_gap i j hij))
        filter_upwards [hev] with ε hε _ using hε
      · exact Filter.Eventually.of_forall fun _ h => absurd h hij
    have h3 : ∀ᶠ ε : ℝ in nhds 0, ∀ i : Fin K, gNeg i ε ∈ Set.Icc wMin wMax := by
      rw [Filter.eventually_all]
      intro i
      have hev := (hg_cont i).1.eventually (Ioo_mem_nhds (by rw [hgNeg_zero i]; exact hwMid_lo)
        (by rw [hgNeg_zero i]; exact hwMid_hi))
      filter_upwards [hev] with ε hε using ⟨hε.1.le, hε.2.le⟩
    have h4 : ∀ᶠ ε : ℝ in nhds 0, ∀ i : Fin K, gPos i ε ∈ Set.Icc wMin wMax := by
      rw [Filter.eventually_all]
      intro i
      have hev := (hg_cont i).2.eventually (Ioo_mem_nhds (by rw [hgPos_zero i]; exact hwMid_lo)
        (by rw [hgPos_zero i]; exact hwMid_hi))
      filter_upwards [hev] with ε hε using ⟨hε.1.le, hε.2.le⟩
    have h5 : ∀ᶠ ε : ℝ in nhds 0, ε * M_bg ≤ S.bg.δbg := by
      have hcont : ContinuousAt (fun ε => ε * M_bg) 0 := continuousAt_id.mul continuousAt_const
      have hev := hcont.eventually (Iio_mem_nhds (by simpa using S.bg.hδbg))
      filter_upwards [hev] with ε hε using hε.le
    filter_upwards [h1, h2, h3, h4, h5] with ε a b c d e using ⟨a, b, c, d, e⟩
  obtain ⟨ε_adm, hε_adm_pos, hε_adm⟩ := Metric.eventually_nhds_iff.mp hev_all
  -- Choose c_* > 0 small enough for admissibility AND Hellinger exponent ≤ 1
  have hpMax_pos : 0 < S.pMax := lt_of_lt_of_le S.hpMin (le_trans (S.hp_bounds 0 0).1 (S.hp_bounds 0 0).2)
  have hAMax_pos : 0 < S.AMax := lt_of_lt_of_le S.hAMin (le_trans (S.hA_bounds 0 0 0).1 (S.hA_bounds 0 0 0).2)
  set K_hel : ℝ := (S.U - S.T) * S.pMax * S.AMax * (M_D + 1) ^ 2 / (4 * S.bg.Bbase)
  have hKhel_pos : 0 < K_hel := by
    have : 0 < S.U - S.T := sub_pos.mpr S.hTU
    have := S.bg.hBbase
    positivity
  set c_star : ℝ := min (ε_adm / 2) (Real.sqrt K_hel⁻¹)
  have hc_star_pos : 0 < c_star := lt_min (by positivity) (Real.sqrt_pos.mpr (inv_pos.mpr hKhel_pos))
  have hc_star_lt : c_star < ε_adm := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc_star_sq : c_star ^ 2 * K_hel ≤ 1 := by
    have h1 : c_star ^ 2 ≤ K_hel⁻¹ := by
      calc c_star ^ 2 ≤ (Real.sqrt K_hel⁻¹) ^ 2 :=
            pow_le_pow_left₀ hc_star_pos.le (min_le_right _ _) 2
        _ = K_hel⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hKhel_pos.le)
    calc c_star ^ 2 * K_hel ≤ K_hel⁻¹ * K_hel := mul_le_mul_of_nonneg_right h1 hKhel_pos.le
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hKhel_pos)
  obtain ⟨c1, _c2, hc1_pos, _hc2_pos, hbiLip⟩ :=
    massOfLambda_biLipschitz S.mN S.lamMin S.lamMax S.hmN S.hlamMin S.hlam S.hlamMax
  let i₀ : Fin K := ⟨0, hK⟩
  set c_lo : ℝ := min 1 c1 * (c_star * s i₀ / 4) * Real.exp (-1)
  have hclo_pos : 0 < c_lo := by
    have : 0 < min 1 c1 := lt_min zero_lt_one hc1_pos
    have := hs_pos i₀
    have := Real.exp_pos (-1 : ℝ)
    positivity
  refine ⟨c_lo, hclo_pos, ?_⟩
  intro n b hn hb hb_le
  set rate : ℝ := min 1 (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)
  have hrate_pos : 0 < rate := by
    have : 0 < n ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn _
    have : 0 < (b ^ (2 * K))⁻¹ := inv_pos.mpr (pow_pos hb _)
    exact lt_min zero_lt_one (mul_pos ‹_› ‹_›)
  set ε : ℝ := c_star * rate
  have hε_pos : 0 < ε := mul_pos hc_star_pos hrate_pos
  have hε_lt : ε < ε_adm := by
    calc ε = c_star * rate := rfl
      _ ≤ c_star * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hc_star_pos.le
      _ = c_star := mul_one _
      _ < ε_adm := hc_star_lt
  have hε_dist : dist ε 0 < ε_adm := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt
  obtain ⟨hε_max, hε_gap, hε_gNeg, hε_gPos, hε_bg⟩ := hε_adm hε_dist
  -- Instantiate Theorem 5 with X = sepNodes x s ε and h = ε
  set X := sepNodes x s ε
  have hX_strict : StrictMono X :=
    sepNodes_strictMono S.hlamMin hγ hε_pos (fun i => (hx_in i).1) hs_pos hε_gap
  have hX_zero : X 0 = 0 := sepNodes_zero x s ε
  have hX_Icc : ∀ k : Fin (2 * K + 1), k ≠ 0 → X k ∈ Set.Icc S.lamMin S.lamMax := by
    intro k hk
    have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
    by_cases hodd : k.1 % 2 = 1
    · let i : Fin K := ⟨(k.1 - 1) / 2, by omega⟩
      have hk_eq : k = oddNegIdx i := Fin.ext (by simp [oddNegIdx, i]; omega)
      rw [hk_eq]; simp only [X, sepNodes_oddNeg]
      exact ⟨(hx_in i).1.le, (hx_in i).2.le⟩
    · let i : Fin K := ⟨(k.1 - 2) / 2, by omega⟩
      have hk_eq : k = evenPosIdx i := Fin.ext (by simp [evenPosIdx, i]; omega)
      rw [hk_eq]; simp only [X, sepNodes_evenPos]
      exact ⟨by linarith [(hx_in i).1, mul_pos hε_pos (hs_pos i)], (hε_max i).le⟩
  obtain ⟨velPos, velNeg, B0, μRhs, hweights, hsupp_vel, hae_pos, hae_neg, hB0_bd, hμRhs, hspec_eq⟩ :=
    thm5_almost_coincident_halos.2 K (S.toTwoCycle b hb) S.b0 S.lamMin S.lamMax ε S.T δ0 S.U X η0
      hK hb_le S.hlamMin S.hlam hε_pos S.hT hδ0 hX_strict hX_zero hX_Icc hU_room
      hη_smooth hη_nn hη_supp hη_int
  set lamPos : Fin K → ℝ := fun i => X (evenPosIdx i)
  set lamNeg : Fin K → ℝ := fun i => X (oddNegIdx i)
  set ρPos : Measure (ℝ × Vec3) := finiteMixture lamPos velPos
  set ρNeg : Measure (ℝ × Vec3) := finiteMixture lamNeg velNeg
  -- Verify weights in [wMin, wMax], finiteness, nonzeroness, and IsFiniteMixtureSpec
  have hwtPos : ∀ i : Fin K, (velPos i Set.univ).toReal ∈ Set.Icc wMin wMax := by
    intro i
    rw [(hweights i).1, confluentWeight_evenPos_abs x s hε_pos hx_pos hs_pos i]
    exact hε_gPos i
  have hwtNeg : ∀ i : Fin K, (velNeg i Set.univ).toReal ∈ Set.Icc wMin wMax := by
    intro i
    rw [(hweights i).2, confluentWeight_oddNeg_abs x s hε_pos hx_pos hs_pos i]
    exact hε_gNeg i
  have hfinPos : ∀ i, IsFiniteMeasure (velPos i) := fun i => by
    refine ⟨lt_top_iff_ne_top.mpr fun htop => ?_⟩
    have h0 : (velPos i Set.univ).toReal = 0 := by rw [htop, ENNReal.toReal_top]
    linarith [(hwtPos i).1]
  have hfinNeg : ∀ i, IsFiniteMeasure (velNeg i) := fun i => by
    refine ⟨lt_top_iff_ne_top.mpr fun htop => ?_⟩
    have h0 : (velNeg i Set.univ).toReal = 0 := by rw [htop, ENNReal.toReal_top]
    linarith [(hwtNeg i).1]
  have hnzPos : ∀ i, velPos i Set.univ ≠ 0 := fun i h0 => by
    have : (velPos i Set.univ).toReal = 0 := by rw [h0, ENNReal.toReal_zero]
    linarith [(hwtPos i).1]
  have hnzNeg : ∀ i, velNeg i Set.univ ≠ 0 := fun i h0 => by
    have : (velNeg i Set.univ).toReal = 0 := by rw [h0, ENNReal.toReal_zero]
    linarith [(hwtNeg i).1]
  have hsepPos : ∀ i j : Fin K, i < j → lamPos i + γ ≤ lamPos j := by
    intro i j hij
    simp only [lamPos, X, sepNodes_evenPos]
    have h1 := hε_gap i j hij
    have h2 := mul_pos hε_pos (hs_pos j)
    linarith
  have hsepNeg : ∀ i j : Fin K, i < j → lamNeg i + γ ≤ lamNeg j := by
    intro i j hij
    simp only [lamNeg, X, sepNodes_oddNeg]
    exact (hx_gap i j hij).le
  have hspecPos : IsFiniteMixtureSpec S.lamMin S.lamMax S.V lamPos velPos :=
    { strictMono := fun i j hij => by linarith [hsepPos i j hij]
      mem_Icc := fun i => hX_Icc (evenPosIdx i) (by
        intro h; have := congrArg Fin.val h; simp [evenPosIdx] at this)
      isFinite := hfinPos
      nonzero := hnzPos
      support_vel := fun i => measure_mono_null
        (Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall hV_room))
        (hsupp_vel i).1 }
  have hspecNeg : IsFiniteMixtureSpec S.lamMin S.lamMax S.V lamNeg velNeg :=
    { strictMono := fun i j hij => by linarith [hsepNeg i j hij]
      mem_Icc := fun i => hX_Icc (oddNegIdx i) (by
        intro h; have := congrArg Fin.val h; simp [oddNegIdx] at this)
      isFinite := hfinNeg
      nonzero := hnzNeg
      support_vel := fun i => measure_mono_null
        (Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall hV_room))
        (hsupp_vel i).2 }
  have hcompPos : IsCompactJointMeasure S.lamMin S.lamMax S.V ρPos :=
    isCompactJointMeasure_of_finiteMixtureSpec hspecPos
  have hcompNeg : IsCompactJointMeasure S.lamMin S.lamMax S.V ρNeg :=
    isCompactJointMeasure_of_finiteMixtureSpec hspecNeg
  -- Verify IsAlwaysVisible for ρPos and ρNeg
  have hvisPos : IsAlwaysVisible S b hb ρPos := by
    refine Or.inr ?_
    filter_upwards [hae_pos] with p hp α δ
    have h1 : Real.sqrt S.T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2) :=
      (hp α δ).1
    have hsqrt_pos : 0 < Real.sqrt (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2) :=
      lt_of_lt_of_le (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hδ0) h1
    have hq_pos : 0 < p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2 :=
      Real.sqrt_pos.mp hsqrt_pos
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg S.T) (le_trans (le_add_of_nonneg_right hδ0.le) h1) 2
    rwa [Real.sq_sqrt S.hT, Real.sq_sqrt hq_pos.le] at hsq
  have hvisNeg : IsAlwaysVisible S b hb ρNeg := by
    refine Or.inr ?_
    filter_upwards [hae_neg] with p hp α δ
    have h1 : Real.sqrt S.T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2) :=
      (hp α δ).1
    have hsqrt_pos : 0 < Real.sqrt (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2) :=
      lt_of_lt_of_le (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hδ0) h1
    have hq_pos : 0 < p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2 :=
      Real.sqrt_pos.mp hsqrt_pos
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg S.T) (le_trans (le_add_of_nonneg_right hδ0.le) h1) 2
    rwa [Real.sq_sqrt S.hT, Real.sq_sqrt hq_pos.le] at hsq
  -- Construct measurable stationary increment δB(E) = 1_{E > 0} B0(E)
  let δB : ℝ → ℝ := fun E => if 0 < E then B0 E else 0
  have hδB_meas : Measurable δB := by
    set c0 : Vec3 := twoCycleVel (S.toTwoCycle b hb) 0 0
    set r0 : ℝ := ‖c0‖
    set A0 : ℝ := S.a ^ 2 + b ^ 2
    have hmeas_int : ∀ (ρ : Measure (ℝ × Vec3)), IsCompactJointMeasure S.lamMin S.lamMax S.V ρ →
        Measurable (fun E : ℝ => ∫ p, recoilKernel E (p.1 * ‖p.2 - c0‖ ^ 2) ∂ρ) := by
      intro ρ hρ
      have : IsFiniteMeasure ρ := hρ.isFinite
      have hmk : Measurable (fun Ep : ℝ × (ℝ × Vec3) => recoilKernel Ep.1 (Ep.2.1 * ‖Ep.2.2 - c0‖ ^ 2)) :=
        measurable_recoilKernel.comp (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).mul
            ((((measurable_snd.comp measurable_snd).sub measurable_const).norm).pow_const 2)))
      exact hmk.stronglyMeasurable.integral_prod_right.measurable
    have hmeas_rhs : Measurable (fun E : ℝ =>
        (2 * ε * (r0 ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
        ∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r0)) := by
      have : IsProbabilityMeasure (μRhs r0) := (hμRhs r0 (norm_nonneg _)).1
      have h2m_pos : 1 ≤ 2 * m := by dsimp only [m]; omega
      have hderiv_meas : Measurable (iteratedDeriv (2 * m) (radialMarginal1D η0)) := by
        have hsucc : 2 * m = (2 * m - 1) + 1 := by omega
        rw [hsucc, iteratedDeriv_succ]
        exact measurable_deriv _
      have hcomp_meas : Measurable (fun Ez : ℝ × Vec3 =>
          iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt Ez.1 - Ez.2 0)) :=
        hderiv_meas.comp ((Real.continuous_sqrt.measurable.comp measurable_fst).sub
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.comp measurable_snd))
      exact measurable_const.mul hcomp_meas.stronglyMeasurable.integral_prod_right.measurable
    have hδB_eq : δB = fun E => if 0 < E then
        ((2 * ε * (r0 ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
          ∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r0)) +
        (∫ p, recoilKernel E (p.1 * ‖p.2 - c0‖ ^ 2) ∂ρNeg) -
        (∫ p, recoilKernel E (p.1 * ‖p.2 - c0‖ ^ 2) ∂ρPos) else 0 := by
      ext E
      dsimp only [δB]
      split_ifs with hE
      · have hD0 := ((hspec_eq 0 0).1 E hE).1
        dsimp only [recoilSpectrum] at hD0
        have : B0 E + (∫ p, recoilKernel E (p.1 * ‖p.2 - c0‖ ^ 2) ∂ρPos) -
            (0 + ∫ p, recoilKernel E (p.1 * ‖p.2 - c0‖ ^ 2) ∂ρNeg) =
            (2 * ε * (r0 ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
            ∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r0) := hD0
        linarith
      · rfl
    rw [hδB_eq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((hmeas_rhs.add (hmeas_int ρNeg hcompNeg)).sub (hmeas_int ρPos hcompPos)) measurable_const
  have hδB_bd : ∀ E, 0 ≤ δB E ∧ δB E ≤ S.bg.δbg := by
    intro E
    dsimp only [δB]
    split_ifs
    · refine ⟨(hB0_bd E).1, ?_⟩
      calc B0 E ≤ ε * S.lamMin⁻¹ ^ m * (2 * sSup (Set.range (radialMarginal1D η0))) := (hB0_bd E).2
        _ = ε * (S.lamMin⁻¹ ^ m * (2 * sSup (Set.range (radialMarginal1D η0)))) := by ring
        _ ≤ ε * M_bg := mul_le_mul_of_nonneg_left (le_max_right _ _) hε_pos.le
        _ ≤ S.bg.δbg := hε_bg
    · exact ⟨le_rfl, S.bg.hδbg.le⟩
  let B₁ : ℝ → ℝ → ℝ → ℝ := fun E _ _ => S.bg.Bbase + δB E
  let B₂ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ => S.bg.Bbase
  have hB₁_in : B₁ ∈ S.bg.carrier := S.bg.has_room δB hδB_meas hδB_bd
  have hB₂_in : B₂ ∈ S.bg.carrier := by
    have h0 := S.bg.has_room (fun _ => 0) measurable_const (fun _ => ⟨le_rfl, S.bg.hδbg.le⟩)
    simpa [B₂] using h0
  have hB₁_meas : Measurable (fun x : ℝ × ℝ × ℝ => B₁ x.1 x.2.1 x.2.2) :=
    measurable_const.add (hδB_meas.comp measurable_fst)
  have hB₂_meas : Measurable (fun x : ℝ × ℝ × ℝ => B₂ x.1 x.2.1 x.2.2) := measurable_const
  -- Uniform spectrum bounds c_lo ≤ R_i ≤ c_hi and |R₁ - R₂| ≤ δR for all x : ℝ × ℝ × ℝ
  set c_hi : ℝ := S.bg.Bbase + S.bg.δbg + δ0⁻¹ * ((K : ℝ) * wMax)
  have hsig_bd : ∀ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3),
      (∀ i, IsFiniteMeasure (vel i)) →
      (∀ i, (vel i Set.univ).toReal ≤ wMax) →
      (∀ᵐ p ∂(finiteMixture lam vel), ∀ α δ,
        Real.sqrt S.T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2) ∧
        Real.sqrt (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2) ≤ L + δ0 + H + J) →
      ∀ (E α δ : ℝ),
        0 ≤ (∫ p, recoilKernel E (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2)
          ∂(finiteMixture lam vel)) ∧
        (∫ p, recoilKernel E (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2)
          ∂(finiteMixture lam vel)) ≤ δ0⁻¹ * ((K : ℝ) * wMax) := by
    intro lam vel hfin hwt hae E α δ
    have : ∀ i, IsFiniteMeasure (vel i) := hfin
    have : IsFiniteMeasure (finiteMixture lam vel) := by unfold finiteMixture; infer_instance
    refine ⟨integral_nonneg fun _ => recoilKernel_nonneg _ _, ?_⟩
    have hae_le : ∀ᵐ p ∂(finiteMixture lam vel),
        recoilKernel E (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2) ≤ δ0⁻¹ := by
      filter_upwards [hae] with p hp
      have hge : δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2) :=
        le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (hp α δ).1
      unfold recoilKernel
      split_ifs
      · exact inv_anti₀ hδ0 hge
      · exact inv_nonneg.mpr hδ0.le
    have hint_k : Integrable (fun p : ℝ × Vec3 =>
        recoilKernel E (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2)) (finiteMixture lam vel) := by
      have hm : Measurable (fun p : ℝ × Vec3 =>
          recoilKernel E (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2)) :=
        measurable_recoilKernel.comp (measurable_const.prodMk
          (measurable_fst.mul (((measurable_snd.sub measurable_const).norm).pow_const 2)))
      refine (integrable_const δ0⁻¹).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hae_le] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (recoilKernel_nonneg _ _)]
      exact hp
    have hmass : (finiteMixture lam vel Set.univ).toReal ≤ (K : ℝ) * wMax := by
      rw [finiteMixture_univ_toReal lam vel hfin]
      calc ∑ i : Fin K, (vel i Set.univ).toReal
          ≤ ∑ _i : Fin K, wMax := Finset.sum_le_sum fun i _ => hwt i
        _ = (K : ℝ) * wMax := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∫ p, recoilKernel E (p.1 * ‖p.2 - twoCycleVel (S.toTwoCycle b hb) α δ‖ ^ 2)
          ∂(finiteMixture lam vel)
        ≤ ∫ _p, δ0⁻¹ ∂(finiteMixture lam vel) :=
          integral_mono_ae hint_k (integrable_const _) hae_le
      _ = (finiteMixture lam vel Set.univ).toReal * δ0⁻¹ := by
          rw [integral_const, Measure.real, smul_eq_mul]
      _ ≤ ((K : ℝ) * wMax) * δ0⁻¹ := mul_le_mul_of_nonneg_right hmass (inv_nonneg.mpr hδ0.le)
      _ = δ0⁻¹ * ((K : ℝ) * wMax) := mul_comm _ _
  have hR1_bd : ∀ x : ℝ × ℝ × ℝ,
      S.bg.Bbase ≤ recoilSpectrumPhase B₁ ρPos (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 ∧
      recoilSpectrumPhase B₁ ρPos (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 ≤ c_hi := by
    intro ⟨E, α, δ⟩
    have hsig := hsig_bd lamPos velPos hfinPos (fun i => (hwtPos i).2) hae_pos E α δ
    have hB := hδB_bd E
    dsimp only [recoilSpectrumPhase, B₁, c_hi]
    constructor <;> linarith
  have hR2_bd : ∀ x : ℝ × ℝ × ℝ,
      S.bg.Bbase ≤ recoilSpectrumPhase B₂ ρNeg (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 ∧
      recoilSpectrumPhase B₂ ρNeg (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 ≤ c_hi := by
    intro ⟨E, α, δ⟩
    have hsig := hsig_bd lamNeg velNeg hfinNeg (fun i => (hwtNeg i).2) hae_neg E α δ
    have := S.bg.hδbg
    dsimp only [recoilSpectrumPhase, B₂, c_hi]
    constructor <;> linarith
  set δR : ℝ := ε * b ^ m * M_D
  have hδR_nn : 0 ≤ δR := mul_nonneg (mul_nonneg hε_pos.le (pow_nonneg hb.le _)) hMD_nn
  have hdiff : ∀ x : ℝ × ℝ × ℝ,
      |recoilSpectrumPhase B₁ ρPos (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2 -
       recoilSpectrumPhase B₂ ρNeg (twoCycleVel (S.toTwoCycle b hb)) x.1 x.2.1 x.2.2| ≤ δR := by
    intro ⟨E, α, δ⟩
    by_cases hE : 0 < E
    · have hD_bd := ((hspec_eq α δ).1 E hE).2
      have hsub_eq : recoilSpectrumPhase B₁ ρPos (twoCycleVel (S.toTwoCycle b hb)) E α δ -
          recoilSpectrumPhase B₂ ρNeg (twoCycleVel (S.toTwoCycle b hb)) E α δ =
          recoilSpectrum B0 ρPos E (twoCycleVel (S.toTwoCycle b hb) α δ) -
          recoilSpectrum (fun _ => 0) ρNeg E (twoCycleVel (S.toTwoCycle b hb) α δ) := by
        dsimp only [recoilSpectrumPhase, recoilSpectrum, B₁, B₂, δB]
        rw [ite_eq_left hE]; ring
      rw [hsub_eq]
      have hpow_split : (2 * S.a * b) ^ m = (2 * S.a) ^ m * b ^ m := mul_pow _ _ _
      have hrew : 2 * ε * (2 * S.a * b) ^ m *
          sSup (Set.range fun s => |iteratedDeriv (2 * m) (radialMarginal1D η0) s|) /
            (Nat.factorial (2 * m + 1) : ℝ) =
          ε * b ^ m * (2 * (2 * S.a) ^ m *
            sSup (Set.range fun s => |iteratedDeriv (2 * m) (radialMarginal1D η0) s|) /
            (Nat.factorial (2 * m + 1) : ℝ)) := by
        rw [hpow_split]; ring
      calc |recoilSpectrum B0 ρPos E (twoCycleVel (S.toTwoCycle b hb) α δ) -
              recoilSpectrum (fun _ => 0) ρNeg E (twoCycleVel (S.toTwoCycle b hb) α δ)|
          ≤ 2 * ε * (2 * S.a * b) ^ m *
              sSup (Set.range fun s => |iteratedDeriv (2 * m) (radialMarginal1D η0) s|) /
                (Nat.factorial (2 * m + 1) : ℝ) := hD_bd
        _ = ε * b ^ m * (2 * (2 * S.a) ^ m *
              sSup (Set.range fun s => |iteratedDeriv (2 * m) (radialMarginal1D η0) s|) /
              (Nat.factorial (2 * m + 1) : ℝ)) := hrew
        _ ≤ ε * b ^ m * M_D := mul_le_mul_of_nonneg_left (le_max_right _ _)
              (mul_nonneg hε_pos.le (pow_nonneg hb.le _))
    · have hk0 : ∀ q, recoilKernel E q = 0 := fun q => by
        unfold recoilKernel; exact ite_eq_right fun h => hE h.2.1
      have hsub0 : recoilSpectrumPhase B₁ ρPos (twoCycleVel (S.toTwoCycle b hb)) E α δ -
          recoilSpectrumPhase B₂ ρNeg (twoCycleVel (S.toTwoCycle b hb)) E α δ = 0 := by
        dsimp only [recoilSpectrumPhase, B₁, B₂, δB]
        simp [ite_eq_right hE, hk0]
      rw [hsub0, abs_zero]
      exact hδR_nn
  -- Bound the Hellinger exponent by 1
  have hexp_le : (S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * S.bg.Bbase) ≤ 1 := by
    have hrb : rate * b ^ m ≤ n ^ (-(1 / 2 : ℝ)) := by
      calc rate * b ^ m ≤ (n ^ (-(1 / 2 : ℝ)) * (b ^ m)⁻¹) * b ^ m :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hb.le _)
        _ = n ^ (-(1 / 2 : ℝ)) := by
            rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt (pow_pos hb m)), mul_one]
    have hrb_sq : n * (rate * b ^ m) ^ 2 ≤ 1 := by
      have hsq : (rate * b ^ m) ^ 2 ≤ (n ^ (-(1 / 2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hrate_pos.le (pow_nonneg hb.le _)) hrb 2
      have hnpow : (n ^ (-(1 / 2 : ℝ))) ^ 2 = n⁻¹ := by
        rw [← Real.rpow_natCast (n ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn.le]
        norm_num
        exact Real.rpow_neg_one n
      calc n * (rate * b ^ m) ^ 2 ≤ n * n⁻¹ := by
            rw [← hnpow]; exact mul_le_mul_of_nonneg_left hsq hn.le
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hn)
    have hnδR : n * δR ^ 2 ≤ c_star ^ 2 * (M_D + 1) ^ 2 := by
      have hrew : n * δR ^ 2 = (c_star ^ 2 * M_D ^ 2) * (n * (rate * b ^ m) ^ 2) := by
        dsimp only [δR, ε]; ring
      rw [hrew]
      have hMD_sq : M_D ^ 2 ≤ (M_D + 1) ^ 2 := pow_le_pow_left₀ hMD_nn (by linarith) 2
      calc (c_star ^ 2 * M_D ^ 2) * (n * (rate * b ^ m) ^ 2)
          ≤ (c_star ^ 2 * M_D ^ 2) * 1 := mul_le_mul_of_nonneg_left hrb_sq (by positivity)
        _ = c_star ^ 2 * M_D ^ 2 := mul_one _
        _ ≤ c_star ^ 2 * (M_D + 1) ^ 2 := mul_le_mul_of_nonneg_left hMD_sq (sq_nonneg _)
    have hcoeff_nn : 0 ≤ (S.U - S.T) * S.pMax * S.AMax / (4 * S.bg.Bbase) := by
      have : 0 < S.U - S.T := sub_pos.mpr S.hTU
      have := S.bg.hBbase
      positivity
    calc (S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * S.bg.Bbase)
        = ((S.U - S.T) * S.pMax * S.AMax / (4 * S.bg.Bbase)) * (n * δR ^ 2) := by ring
      _ ≤ ((S.U - S.T) * S.pMax * S.AMax / (4 * S.bg.Bbase)) * (c_star ^ 2 * (M_D + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hnδR hcoeff_nn
      _ = c_star ^ 2 * K_hel := by dsimp only [K_hel]; ring
      _ ≤ 1 := hc_star_sq
  have hexp_ge : Real.exp (-1) ≤
      Real.exp (-(S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * S.bg.Bbase)) := by
    apply Real.exp_le_exp.mpr
    have : -(S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * S.bg.Bbase) =
        -((S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * S.bg.Bbase)) := by ring
    linarith
  -- Helper to extract one of the two hypotheses from Le Cam's sum lower bound
  have hleCam_split : ∀ (d₁ d₂ : PPPConfig → ℝ) (Δ : ℝ),
      Measurable d₁ → Measurable d₂ → (∀ ω, 0 ≤ d₁ ω) → (∀ ω, 0 ≤ d₂ ω) →
      0 ≤ Δ → (∀ ω, Δ ≤ d₁ ω + d₂ ω) → c_lo * rate ≤ (Δ / 4) * Real.exp (-1) →
      ENNReal.ofReal (c_lo * rate) ≤
        ∫⁻ ω, ENNReal.ofReal (d₁ ω) ∂(poissonObsMeasure S b hb n ρPos B₁) ∨
      ENNReal.ofReal (c_lo * rate) ≤
        ∫⁻ ω, ENNReal.ofReal (d₂ ω) ∂(poissonObsMeasure S b hb n ρNeg B₂) := by
    intro d₁ d₂ Δ hd₁ hd₂ hd₁_nn hd₂_nn hΔ htri hclo_le
    have hsum := poissonObsMeasure_leCam_of_sup_diff S hb hn hB₁_meas hB₂_meas hcompPos hcompNeg
      S.bg.hBbase hδR_nn hR1_bd hR2_bd hdiff hd₁ hd₂ hd₁_nn hd₂_nn hΔ htri
    set E₁ := ∫⁻ ω, ENNReal.ofReal (d₁ ω) ∂(poissonObsMeasure S b hb n ρPos B₁)
    set E₂ := ∫⁻ ω, ENNReal.ofReal (d₂ ω) ∂(poissonObsMeasure S b hb n ρNeg B₂)
    have h2 : ENNReal.ofReal (c_lo * rate) + ENNReal.ofReal (c_lo * rate) ≤ E₁ + E₂ := by
      calc ENNReal.ofReal (c_lo * rate) + ENNReal.ofReal (c_lo * rate)
          = ENNReal.ofReal (2 * (c_lo * rate)) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hclo_pos.le hrate_pos.le)
              (mul_nonneg hclo_pos.le hrate_pos.le)]
            congr 1; ring
        _ ≤ ENNReal.ofReal ((Δ / 2) * Real.exp (-1)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ENNReal.ofReal ((Δ / 2) *
              Real.exp (-(S.U - S.T) * n * S.pMax * S.AMax * δR ^ 2 / (4 * S.bg.Bbase))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
        _ ≤ E₁ + E₂ := hsum
    by_contra hboth
    push Not at hboth
    have hlt : E₁ + E₂ < ENNReal.ofReal (c_lo * rate) + ENNReal.ofReal (c_lo * rate) :=
      ENNReal.add_lt_add hboth.1 hboth.2
    exact not_le_of_gt hlt h2
  -- Conclude for both lamHat and mHat
  refine ⟨?_, ?_⟩
  · intro lamHat hlamHat
    set Δ_lam : ℝ := ε * s i₀
    have hΔ_pos : 0 < Δ_lam := mul_pos hε_pos (hs_pos i₀)
    have htri : ∀ ω, Δ_lam ≤ dist (lamHat ω) lamPos + dist (lamHat ω) lamNeg := by
      intro ω
      have hdist_pair : Δ_lam ≤ dist lamPos lamNeg := by
        calc Δ_lam = |(x i₀ + ε * s i₀) - x i₀| := by
              rw [add_sub_cancel_left, abs_of_pos hΔ_pos]
          _ = dist (lamPos i₀) (lamNeg i₀) := by
              simp [lamPos, lamNeg, X, sepNodes_evenPos, sepNodes_oddNeg]
          _ ≤ dist lamPos lamNeg := dist_le_pi_dist lamPos lamNeg i₀
      calc Δ_lam ≤ dist lamPos lamNeg := hdist_pair
        _ ≤ dist lamPos (lamHat ω) + dist (lamHat ω) lamNeg := dist_triangle _ _ _
        _ = dist (lamHat ω) lamPos + dist (lamHat ω) lamNeg := by rw [dist_comm]
    have hclo_le : c_lo * rate ≤ (Δ_lam / 4) * Real.exp (-1) := by
      have h1 : min 1 c1 ≤ 1 := min_le_left _ _
      have hpos : 0 ≤ (c_star * s i₀ / 4) * Real.exp (-1) * rate := by
        have := hs_pos i₀; positivity
      calc c_lo * rate = min 1 c1 * ((c_star * s i₀ / 4) * Real.exp (-1) * rate) := by
            dsimp only [c_lo]; ring
        _ ≤ 1 * ((c_star * s i₀ / 4) * Real.exp (-1) * rate) :=
            mul_le_mul_of_nonneg_right h1 hpos
        _ = (Δ_lam / 4) * Real.exp (-1) := by dsimp only [Δ_lam, ε]; ring
    rcases hleCam_split (fun ω => dist (lamHat ω) lamPos) (fun ω => dist (lamHat ω) lamNeg) Δ_lam
        (hlamHat.dist measurable_const) (hlamHat.dist measurable_const)
        (fun _ => dist_nonneg) (fun _ => dist_nonneg) hΔ_pos.le htri hclo_le with h1 | h2
    · exact ⟨lamPos, velPos, B₁, hspecPos, hsepPos, hwtPos, hvisPos, hB₁_in, h1⟩
    · exact ⟨lamNeg, velNeg, B₂, hspecNeg, hsepNeg, hwtNeg, hvisNeg, hB₂_in, h2⟩
  · intro mHat hmHat
    set Δ_m : ℝ := c1 * (ε * s i₀)
    have hΔ_pos : 0 < Δ_m := mul_pos hc1_pos (mul_pos hε_pos (hs_pos i₀))
    have htri : ∀ ω, Δ_m ≤
        dist (mHat ω) (fun i => massOfLambda S.mN (lamPos i)) +
        dist (mHat ω) (fun i => massOfLambda S.mN (lamNeg i)) := by
      intro ω
      have hdist_pair : Δ_m ≤ dist (fun i => massOfLambda S.mN (lamPos i))
          (fun i => massOfLambda S.mN (lamNeg i)) := by
        calc Δ_m = c1 * |(x i₀ + ε * s i₀) - x i₀| := by
              rw [add_sub_cancel_left, abs_of_pos (mul_pos hε_pos (hs_pos i₀))]
          _ = c1 * |lamPos i₀ - lamNeg i₀| := by
              simp [lamPos, lamNeg, X, sepNodes_evenPos, sepNodes_oddNeg]
          _ ≤ |massOfLambda S.mN (lamPos i₀) - massOfLambda S.mN (lamNeg i₀)| :=
              (hbiLip (lamPos i₀) (hspecPos.mem_Icc i₀) (lamNeg i₀) (hspecNeg.mem_Icc i₀)).1
          _ = dist (massOfLambda S.mN (lamPos i₀)) (massOfLambda S.mN (lamNeg i₀)) :=
              (Real.dist_eq _ _).symm
          _ ≤ dist (fun i => massOfLambda S.mN (lamPos i))
                (fun i => massOfLambda S.mN (lamNeg i)) :=
              dist_le_pi_dist (fun i => massOfLambda S.mN (lamPos i))
                (fun i => massOfLambda S.mN (lamNeg i)) i₀
      calc Δ_m ≤ dist (fun i => massOfLambda S.mN (lamPos i))
                (fun i => massOfLambda S.mN (lamNeg i)) := hdist_pair
        _ ≤ dist (fun i => massOfLambda S.mN (lamPos i)) (mHat ω) +
              dist (mHat ω) (fun i => massOfLambda S.mN (lamNeg i)) := dist_triangle _ _ _
        _ = dist (mHat ω) (fun i => massOfLambda S.mN (lamPos i)) +
              dist (mHat ω) (fun i => massOfLambda S.mN (lamNeg i)) := by rw [dist_comm]
    have hclo_le : c_lo * rate ≤ (Δ_m / 4) * Real.exp (-1) := by
      have h1 : min 1 c1 ≤ c1 := min_le_right _ _
      have hpos : 0 ≤ (c_star * s i₀ / 4) * Real.exp (-1) * rate := by
        have := hs_pos i₀; positivity
      calc c_lo * rate = min 1 c1 * ((c_star * s i₀ / 4) * Real.exp (-1) * rate) := by
            dsimp only [c_lo]; ring
        _ ≤ c1 * ((c_star * s i₀ / 4) * Real.exp (-1) * rate) :=
            mul_le_mul_of_nonneg_right h1 hpos
        _ = (Δ_m / 4) * Real.exp (-1) := by dsimp only [Δ_m, ε]; ring
    rcases hleCam_split
        (fun ω => dist (mHat ω) (fun i => massOfLambda S.mN (lamPos i)))
        (fun ω => dist (mHat ω) (fun i => massOfLambda S.mN (lamNeg i))) Δ_m
        (hmHat.dist measurable_const) (hmHat.dist measurable_const)
        (fun _ => dist_nonneg) (fun _ => dist_nonneg) hΔ_pos.le htri hclo_le with h1 | h2
    · exact ⟨lamPos, velPos, B₁, hspecPos, hsepPos, hwtPos, hvisPos, hB₁_in, h1⟩
    · exact ⟨lamNeg, velNeg, B₂, hspecNeg, hsepNeg, hwtNeg, hvisNeg, hB₂_in, h2⟩

/-! ## 6. Main Theorem 6 -/

/-- Theorem 6 (Sharp Matching Minimax Rate for Separated Masses, Section 5):
Over the separated class `𝒫_sep(K, γ, w_-, w_+)` and background class `ℬ` (under the outer-shell
envelope condition Eq. (11) for the lower bound), the minimax expected `ℓ_∞` estimation error for
the ordered vector `(λ_1, ..., λ_K)` — and equivalently for the ordered physical masses
`(m_1, ..., m_K)` — obeys `Θ(min(1, n^{-1/2} b^{-2K}))`, with constants independent of `n` and
`b ∈ (0, b₀]`. -/
theorem thm6_minimax_separated_masses
    (S : MinimaxSetup) (K : ℕ) (γ wMin wMax : ℝ)
    (hK : 1 ≤ K) (hγ : 0 < γ) (hwMin : 0 < wMin) (hw : wMin < wMax) :
    (∃ C_up : ℝ, 0 < C_up ∧
      ∀ (n b : ℝ) (_hn : 0 < n) (hb : 0 < b) (_hb_le : b ≤ S.b0),
        ∃ (lamHat mHat : PPPConfig → (Fin K → ℝ)),
          Measurable lamHat ∧ Measurable mHat ∧
          ∀ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
            IsFiniteMixtureSpec S.lamMin S.lamMax S.V lam vel →
            (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) →
            (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) →
            IsAlwaysVisible S b hb (finiteMixture lam vel) →
            B ∈ S.bg.carrier →
            let rate := min 1 (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)
            (∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam)
              ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B) ≤
                ENNReal.ofReal (C_up * rate)) ∧
            (∫⁻ ω, ENNReal.ofReal (dist (mHat ω) (fun i => massOfLambda S.mN (lam i)))
              ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B) ≤
                ENNReal.ofReal (C_up * rate))) ∧
    ((∃ x : Fin K → ℝ,
        (∀ i, S.lamMin < x i ∧ x i < S.lamMax) ∧
        (∀ i j : Fin K, i < j → x i + γ < x j)) →
      HasOuterShellRoom S K →
      ∃ c_lo : ℝ, 0 < c_lo ∧
        ∀ (n b : ℝ) (_hn : 0 < n) (hb : 0 < b) (_hb_le : b ≤ S.b0),
          let rate := min 1 (n ^ (-(1 / 2 : ℝ)) * (b ^ (2 * K))⁻¹)
          (∀ lamHat : PPPConfig → (Fin K → ℝ), Measurable lamHat →
            ∃ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
              IsFiniteMixtureSpec S.lamMin S.lamMax S.V lam vel ∧
              (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) ∧
              (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) ∧
              IsAlwaysVisible S b hb (finiteMixture lam vel) ∧
              B ∈ S.bg.carrier ∧
              ENNReal.ofReal (c_lo * rate) ≤
                ∫⁻ ω, ENNReal.ofReal (dist (lamHat ω) lam)
                  ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B)) ∧
          (∀ mHat : PPPConfig → (Fin K → ℝ), Measurable mHat →
            ∃ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3) (B : ℝ → ℝ → ℝ → ℝ),
              IsFiniteMixtureSpec S.lamMin S.lamMax S.V lam vel ∧
              (∀ i j : Fin K, i < j → lam i + γ ≤ lam j) ∧
              (∀ i : Fin K, (vel i Set.univ).toReal ∈ Set.Icc wMin wMax) ∧
              IsAlwaysVisible S b hb (finiteMixture lam vel) ∧
              B ∈ S.bg.carrier ∧
              ENNReal.ofReal (c_lo * rate) ≤
                ∫⁻ ω, ENNReal.ofReal (dist (mHat ω) (fun i => massOfLambda S.mN (lam i)))
                  ∂(poissonObsMeasure S b hb n (finiteMixture lam vel) B))) :=
  ⟨thm6_upper S K γ wMin wMax hK hγ hwMin hw,
   fun hx_ex hroom => thm6_lower S K γ wMin wMax hK hγ hwMin hw hx_ex hroom⟩

end DarkMatterRotation
