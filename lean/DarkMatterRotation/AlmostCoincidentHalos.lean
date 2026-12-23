/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DarkMatterRotation.Core
public import DarkMatterRotation.HarishChandraPencil

/-!
# Theorem 5: two nonnegative halos with almost equal spectra

Proves `thm5_almost_coincident_halos`: the alternating identity Eq. (13), the two halos and the
background, the difference of the spectra Eq. (14), the supports Eq. (15) and the moments.
-/

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators FourierTransform
open MeasureTheory Filter Topology Real

/-! ## Part 1: Confluent Alternating Identity (Eq. (13)) -/

section Part1ConfluentIdentity

/-- `sincJ0` is globally continuous on `ℝ`. -/
lemma sincJ0_continuous : Continuous sincJ0 := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, sincJ0, ite_eq_left rfl]
    have hderiv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hslope := hderiv.tendsto_slope_zero
    have heq : ∀ u : ℝ, u ≠ 0 → sincJ0 u = u⁻¹ • (Real.sin (0 + u) - Real.sin 0) := by
      intro u hu
      simp only [sincJ0, ite_eq_right hu, zero_add, Real.sin_zero, sub_zero, smul_eq_mul]
      ring
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hball := Metric.tendsto_nhds.mp hslope ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
    rcases hball with ⟨δ, hδ, hball⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun u hu => ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; simp [sincJ0, hε]
    · rw [heq u hu0]
      exact hball hu hu0
  · have hopen : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    have hmem : x ∈ ({0}ᶜ : Set ℝ) := hx
    have hcont : ContinuousAt (fun u => Real.sin u / u) x :=
      Real.continuous_sin.continuousAt.div continuousAt_id hx
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hmem] with u hu
    have hu0 : u ≠ 0 := hu
    simp [sincJ0, hu0]

/-- Factoring the last entry out of `vandermondeProd (m + 1) (Fin.snoc Y y)`. -/
lemma vandermondeProd_snoc (m : ℕ) (Y : Fin m → ℝ) (y : ℝ) :
    vandermondeProd (m + 1) (Fin.snoc Y y) =
      vandermondeProd m Y * ∏ j : Fin m, (y - Y j) := by
  unfold vandermondeProd
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => Fin.last m < j),
      (Fin.snoc (α := fun _ => ℝ) Y y j - Fin.snoc (α := fun _ => ℝ) Y y (Fin.last m))) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hlt := (Finset.mem_filter.mp hj).2
    exact absurd hlt (not_lt.mpr (Fin.le_last j))
  rw [hlast, mul_one]
  have hsplit : ∀ i : Fin m,
      (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j),
        (Fin.snoc (α := fun _ => ℝ) Y y j - Fin.snoc (α := fun _ => ℝ) Y y i.castSucc)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), (Y j - Y i)) * (y - Y i) := by
    intro i
    have hS : Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j) =
        insert (Fin.last m)
          ((Finset.univ.filter (fun j : Fin m => i < j)).image Fin.castSucc) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [Fin.castSucc_lt_last]
      · simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last, false_or]
        constructor
        · intro h; exact ⟨k, h, rfl⟩
        · rintro ⟨a, ha, hka⟩
          have : a = k := Fin.castSucc_injective m hka
          subst this; exact ha
    have hnot : Fin.last m ∉ (Finset.univ.filter (fun j : Fin m => i < j)).image Fin.castSucc := by
      simp [Fin.castSucc_ne_last]
    rw [hS, Finset.prod_insert hnot, Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective m h)]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    rw [mul_comm]
  simp_rw [hsplit, Finset.prod_mul_distrib]

/-- Factoring the `i`-th entry out of `vandermondeProd (m + 1) X`. -/
lemma vandermondeProd_removeNth (m : ℕ) (X : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    vandermondeProd (m + 1) X =
      ((-1 : ℝ) ^ (m - i.1)) * (∏ j ∈ Finset.univ.erase i, (X i - X j)) *
        vandermondeProd m (Fin.removeNth i X) := by
  -- Express vandermondeProd as product over ordered pairs (a, b) with a < b
  let P_all : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2)
  have hV_all : vandermondeProd (m + 1) X = ∏ p ∈ P_all, (X p.2 - X p.1) := by
    unfold vandermondeProd
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro p hp
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩
    · intro _ _; rfl
  let P_lt : Finset (Fin (m + 1) × Fin (m + 1)) := P_all.filter (fun p => p.2 = i)
  let P_gt : Finset (Fin (m + 1) × Fin (m + 1)) := P_all.filter (fun p => p.1 = i)
  let P_rest : Finset (Fin (m + 1) × Fin (m + 1)) := P_all.filter (fun p => p.1 ≠ i ∧ p.2 ≠ i)
  have hpart : P_all = (P_lt ∪ P_gt) ∪ P_rest := by
    ext p
    simp only [P_all, P_lt, P_gt, P_rest, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hlt
      by_cases h2 : p.2 = i
      · exact Or.inl (Or.inl ⟨hlt, h2⟩)
      · by_cases h1 : p.1 = i
        · exact Or.inl (Or.inr ⟨hlt, h1⟩)
        · exact Or.inr ⟨hlt, h1, h2⟩
    · rintro ((⟨hlt, _⟩ | ⟨hlt, _⟩) | ⟨hlt, _, _⟩) <;> exact hlt
  have hd1 : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have ha := (Finset.mem_filter.mp h1).2
    have hb := (Finset.mem_filter.mp h2).2
    rw [ha, hb] at hlt
    exact lt_irrefl i hlt
  have hd2 : Disjoint (P_lt ∪ P_gt) P_rest := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hr := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hlt | hgt
    · exact hr.2 (Finset.mem_filter.mp hlt).2
    · exact hr.1 (Finset.mem_filter.mp hgt).2
  have hProd_lt : (∏ p ∈ P_lt, (X p.2 - X p.1)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < i), (X i - X j) := by
    refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := Finset.mem_filter.mp hp
      have hlt := (Finset.mem_filter.mp h1.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2 ▸ hlt⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    · intro j hj
      exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩, rfl⟩
    · intro p hp; rw [(Finset.mem_filter.mp hp).2]
  have hProd_gt : (∏ p ∈ P_gt, (X p.2 - X p.1)) =
      ((-1 : ℝ) ^ (m - i.1)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j), (X i - X j) := by
    have hbij : (∏ p ∈ P_gt, (X p.2 - X p.1)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j), (-(X i - X j)) := by
      refine Finset.prod_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have hlt := (Finset.mem_filter.mp h1.1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2 ▸ hlt⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      · intro j hj
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩, rfl⟩
      · intro p hp; rw [(Finset.mem_filter.mp hp).2]; ring
    rw [hbij, Finset.prod_neg]
    congr 2
    have hcard : (Finset.univ.filter (fun j : Fin (m + 1) => i < j)).card = m - i.1 := by
      have hbij2 : (Finset.univ.filter (fun j : Fin (m + 1) => i < j)).card =
          (Finset.Ioo i.1 (m + 1)).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          rcases Finset.mem_Ioo.mp hk with ⟨h1, h2⟩
          exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      rw [hbij2, Nat.card_Ioo]
      omega
    exact hcard
  have hProd_erase :
      (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < i), (X i - X j)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j), (X i - X j)) =
      ∏ j ∈ Finset.univ.erase i, (X i - X j) := by
    rw [← Finset.prod_union]
    · congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h, h.ne]
      · simp
      · simp [h, h.ne']
    · rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hProd_rest : (∏ p ∈ P_rest, (X p.2 - X p.1)) =
      vandermondeProd m (Fin.removeNth i X) := by
    let Q_all : Finset (Fin m × Fin m) :=
      Finset.univ.filter (fun q : Fin m × Fin m => q.1 < q.2)
    have hQ : vandermondeProd m (Fin.removeNth i X) =
        ∏ q ∈ Q_all, (Fin.removeNth i X q.2 - Fin.removeNth i X q.1) := by
      unfold vandermondeProd
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
      · intro q hq
        exact ⟨⟨q.1, q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hQ]
    symm
    refine Finset.prod_bij (fun q _ => (i.succAbove q.1, i.succAbove q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        i.strictMono_succAbove hlt⟩, i.succAbove_ne q.1, i.succAbove_ne q.2⟩
    · intro q₁ _ q₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (i.succAbove_right_injective h.1) (i.succAbove_right_injective h.2)
    · intro p hp
      have h1 := Finset.mem_filter.mp hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp h1.1).2
      rcases Fin.exists_succAbove_eq h1.2.1 with ⟨a, ha⟩
      rcases Fin.exists_succAbove_eq h1.2.2 with ⟨b, hb⟩
      have hab : a < b := by
        rw [← ha, ← hb] at hlt
        exact i.strictMono_succAbove.lt_iff_lt.mp hlt
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Prod.ext ha hb⟩
    · intro q _; rfl
  rw [hV_all, hpart, Finset.prod_union hd2, Finset.prod_union hd1, hProd_lt, hProd_gt, hProd_rest]
  rw [← hProd_erase]
  ring

/-- Exact signs of `confluentWeight X i` for strictly increasing `X : Fin (2*K + 1) → ℝ`. -/
lemma confluentWeight_pos_of_even {K : ℕ} {X : Fin (2 * K + 1) → ℝ}
    (hX : StrictMono X) (i : Fin (2 * K + 1)) (heven : Even i.1) :
    0 < confluentWeight X i := by
  unfold confluentWeight
  rw [inv_pos]
  have hsplit : (∏ j ∈ Finset.univ.erase i, (X i - X j)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * K + 1) => j < i), (X i - X j)) *
        ((-1 : ℝ) ^ (2 * K - i.1) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j), (X j - X i)) := by
    have hU : Finset.univ.erase i =
        Finset.univ.filter (fun j : Fin (2 * K + 1) => j < i) ∪
          Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h, h.ne]
      · simp
      · simp [h, h.ne']
    have hD : Disjoint (Finset.univ.filter (fun j : Fin (2 * K + 1) => j < i))
        (Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hU, Finset.prod_union hD]
    congr 1
    have hneg : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j), (X i - X j)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j), (-(X j - X i)) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [hneg, Finset.prod_neg]
    congr 2
    have hbij : (Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j)).card =
        (Finset.Ioo i.1 (2 * K + 1)).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk; rcases Finset.mem_Ioo.mp hk with ⟨h1, h2⟩
        exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]; omega
  rw [hsplit]
  have he : Even (2 * K - i.1) := by
    rcases heven with ⟨k, hk⟩
    refine ⟨K - k, ?_⟩
    have := i.2
    omega
  rw [he.neg_one_pow, one_mul]
  refine mul_pos ?_ ?_
  · exact Finset.prod_pos fun j hj => sub_pos.mpr (hX (Finset.mem_filter.mp hj).2)
  · exact Finset.prod_pos fun j hj => sub_pos.mpr (hX (Finset.mem_filter.mp hj).2)

lemma confluentWeight_neg_of_odd {K : ℕ} {X : Fin (2 * K + 1) → ℝ}
    (hX : StrictMono X) (i : Fin (2 * K + 1)) (hodd : Odd i.1) :
    confluentWeight X i < 0 := by
  unfold confluentWeight
  rw [inv_lt_zero]
  have hsplit : (∏ j ∈ Finset.univ.erase i, (X i - X j)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * K + 1) => j < i), (X i - X j)) *
        ((-1 : ℝ) ^ (2 * K - i.1) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j), (X j - X i)) := by
    have hU : Finset.univ.erase i =
        Finset.univ.filter (fun j : Fin (2 * K + 1) => j < i) ∪
          Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h, h.ne]
      · simp
      · simp [h, h.ne']
    have hD : Disjoint (Finset.univ.filter (fun j : Fin (2 * K + 1) => j < i))
        (Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hU, Finset.prod_union hD]
    congr 1
    have hneg : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j), (X i - X j)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j), (-(X j - X i)) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [hneg, Finset.prod_neg]
    congr 2
    have hbij : (Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j)).card =
        (Finset.Ioo i.1 (2 * K + 1)).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk; rcases Finset.mem_Ioo.mp hk with ⟨h1, h2⟩
        exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]; omega
  rw [hsplit]
  have ho : Odd (2 * K - i.1) := by
    rcases hodd with ⟨k, hk⟩
    refine ⟨K - k - 1, ?_⟩
    have := i.2
    omega
  rw [ho.neg_one_pow]
  have hp1 : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * K + 1) => j < i), (X i - X j) :=
    Finset.prod_pos fun j hj => sub_pos.mpr (hX (Finset.mem_filter.mp hj).2)
  have hp2 : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * K + 1) => i < j), (X j - X i) :=
    Finset.prod_pos fun j hj => sub_pos.mpr (hX (Finset.mem_filter.mp hj).2)
  nlinarith

/-- Part (1) of Theorem 5: Confluent alternating identity (Eq. (13)). -/
theorem confluent_alternating_identity (K : ℕ) (X : Fin (2 * K + 1) → ℝ) (A0 r t : ℝ)
    (hK : 1 ≤ K) (hX : StrictMono X) (hX_nn : ∀ i, 0 ≤ X i) (hA0 : 0 < A0) (hr : 0 ≤ r) :
    ∑ i : Fin (2 * K + 1),
      confluentWeight X i *
        harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) t *
        sincJ0 (t * Real.sqrt (X i) * r) =
    ((-t ^ 2) ^ (2 * K) * (r ^ 2 - A0) ^ (2 * K) / (Nat.factorial (4 * K + 1) : ℝ)) *
      harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) t := by
  -- Step 1: prove for t ≠ 0 and r^2 ≠ A0 via cofactor expansion + ε → 0⁺
  have hreg : ∀ (r' t' : ℝ), 0 ≤ r' → r' ^ 2 ≠ A0 → t' ≠ 0 →
      ∑ i : Fin (2 * K + 1),
        confluentWeight X i *
          harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) t' *
          sincJ0 (t' * Real.sqrt (X i) * r') =
      ((-t' ^ 2) ^ (2 * K) * (r' ^ 2 - A0) ^ (2 * K) / (Nat.factorial (4 * K + 1) : ℝ)) *
        harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r' ^ 2)) t' := by
    intro r' t' hr' hr'A ht'
    let ε0 : ℝ := |r' ^ 2 - A0| / ((2 * K : ℝ) + 2)
    have hε0 : 0 < ε0 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hr'A)) (by positivity)
    let Y' : ℝ → Fin (2 * K) → ℝ := fun ε j => A0 + ((j.1 : ℝ) + 1) * ε
    let Y : ℝ → Fin (2 * K + 1) → ℝ := fun ε => Fin.snoc (Y' ε) (r' ^ 2)
    have hstep : ∀ ε : ℝ, 0 < ε → ε < ε0 →
        ∑ i : Fin (2 * K + 1),
          confluentWeight X i *
            harishChandraH (2 * K) (Fin.removeNth i X) (Y' ε) t' *
            sincJ0 (t' * Real.sqrt (X i) * r') =
        ((-t' ^ 2) ^ (2 * K) * (∏ j : Fin (2 * K), (r' ^ 2 - Y' ε j)) /
            (Nat.factorial (4 * K + 1) : ℝ)) *
          harishChandraH (2 * K + 1) X (Y ε) t' := by
      intro ε hε hε_lt
      have hY'_nn : ∀ j, 0 ≤ Y' ε j := fun j => by
        dsimp only [Y']; positivity
      have hY_nn : ∀ j, 0 ≤ Y ε j := fun j => by
        refine Fin.lastCases ?_ (fun a => ?_) j
        · simp [Y, sq_nonneg]
        · simp [Y, hY'_nn]
      have hY'_inj : Function.Injective (Y' ε) := by
        intro j₁ j₂ h
        dsimp only [Y'] at h
        have h1 : ((j₁.1 : ℝ) + 1) * ε = ((j₂.1 : ℝ) + 1) * ε := by linarith
        have h2 : (j₁.1 : ℝ) + 1 = (j₂.1 : ℝ) + 1 := mul_right_cancel₀ hε.ne' h1
        have h3 : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by linarith
        exact Fin.ext (Nat.cast_injective h3)
      have hY_inj : Function.Injective (Y ε) := by
        intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro h
        · rfl
        · exfalso
          simp only [Y, Fin.snoc_last, Fin.snoc_castSucc, Y'] at h
          have h1 : |r' ^ 2 - A0| = ((b'.1 : ℝ) + 1) * ε := by
            have : r' ^ 2 - A0 = ((b'.1 : ℝ) + 1) * ε := by linarith
            rw [this, abs_of_pos (by positivity)]
          have hb_le : (b'.1 : ℝ) + 1 ≤ (2 * K : ℝ) + 1 := by
            have : (b'.1 : ℝ) < (2 * K : ℝ) := by exact_mod_cast b'.2
            linarith
          have h2 : ((b'.1 : ℝ) + 1) * ε < ((2 * K : ℝ) + 2) * ε0 := by nlinarith
          have h3 : ((2 * K : ℝ) + 2) * ε0 = |r' ^ 2 - A0| := by
            dsimp only [ε0]; field_simp
          linarith
        · exfalso
          simp only [Y, Fin.snoc_last, Fin.snoc_castSucc, Y'] at h
          have h1 : |r' ^ 2 - A0| = ((a'.1 : ℝ) + 1) * ε := by
            have : r' ^ 2 - A0 = ((a'.1 : ℝ) + 1) * ε := by linarith
            rw [this, abs_of_pos (by positivity)]
          have ha_le : (a'.1 : ℝ) + 1 ≤ (2 * K : ℝ) + 1 := by
            have : (a'.1 : ℝ) < (2 * K : ℝ) := by exact_mod_cast a'.2
            linarith
          have h2 : ((a'.1 : ℝ) + 1) * ε < ((2 * K : ℝ) + 2) * ε0 := by nlinarith
          have h3 : ((2 * K : ℝ) + 2) * ε0 = |r' ^ 2 - A0| := by
            dsimp only [ε0]; field_simp
          linarith
        · simp only [Y, Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hY'_inj h)
      let M : Matrix (Fin (2 * K + 1)) (Fin (2 * K + 1)) ℝ :=
        Matrix.of fun i j => sincJ0 (t' * Real.sqrt (X i * Y ε j))
      -- Cofactor expansion of M along the last column (via transpose + det_succ_row)
      have hcof : M.det =
          ∑ i : Fin (2 * K + 1),
            ((-1 : ℝ) ^ (i.1 + 2 * K)) * sincJ0 (t' * Real.sqrt (X i) * r') *
              (Matrix.of fun a b : Fin (2 * K) =>
                sincJ0 (t' * Real.sqrt (Fin.removeNth i X a * Y' ε b))).det := by
        rw [← Matrix.det_transpose, Matrix.det_succ_row M.transpose (Fin.last (2 * K))]
        apply Finset.sum_congr rfl; intro i _
        have hpow : (-1 : ℝ) ^ ((Fin.last (2 * K)).1 + i.1) = (-1 : ℝ) ^ (i.1 + 2 * K) := by
          simp [add_comm]
        have hentry : M.transpose (Fin.last (2 * K)) i = sincJ0 (t' * Real.sqrt (X i) * r') := by
          simp only [Matrix.transpose_apply, M, Matrix.of_apply, Y, Fin.snoc_last]
          rw [Real.sqrt_mul (hX_nn i), Real.sqrt_sq hr', mul_assoc]
        have hsub : (M.transpose.submatrix (Fin.last (2 * K)).succAbove i.succAbove).det =
            (Matrix.of fun a b : Fin (2 * K) =>
              sincJ0 (t' * Real.sqrt (Fin.removeNth i X a * Y' ε b))).det := by
          rw [← Matrix.det_transpose]
          congr 1
          ext a b
          simp only [Matrix.transpose_apply, Matrix.submatrix_apply, M, Matrix.of_apply,
            Fin.succAbove_last, Y, Fin.snoc_castSucc, Fin.removeNth]
        rw [hpow, hentry, hsub]
      -- Replace det M and each minor det using part1_det_identity
      let P : ℕ → ℝ := fun n => ∏ l : Fin n, ((-t' ^ 2) ^ l.1 / (Nat.factorial (2 * l.1 + 1) : ℝ))
      have hP_ne : ∀ n, P n ≠ 0 := fun n => Finset.prod_ne_zero_iff.mpr fun l _ =>
        div_ne_zero (pow_ne_zero l.1 (neg_ne_zero.mpr (pow_ne_zero 2 ht')))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hP_succ : P (2 * K + 1) =
          P (2 * K) * ((-t' ^ 2) ^ (2 * K) / (Nat.factorial (4 * K + 1) : ℝ)) := by
        dsimp only [P]
        rw [Fin.prod_univ_castSucc]
        congr 1
        simp only [Fin.val_last, show 2 * (2 * K) + 1 = 4 * K + 1 by omega]
      have hVX_ne : vandermondeProd (2 * K + 1) X ≠ 0 := vandermondeProd_ne_zero hX.injective
      have hVY'_ne : vandermondeProd (2 * K) (Y' ε) ≠ 0 := vandermondeProd_ne_zero hY'_inj
      have hVY_ne : vandermondeProd (2 * K + 1) (Y ε) ≠ 0 := vandermondeProd_ne_zero hY_inj
      have hM_det : M.det = vandermondeProd (2 * K + 1) X * vandermondeProd (2 * K + 1) (Y ε) *
          P (2 * K + 1) * harishChandraH (2 * K + 1) X (Y ε) t' := by
        have h1 := (part1_det_identity (2 * K + 1) X (Y ε) t' (by omega) hX_nn hY_nn).2
          hX.injective hY_inj ht'
        have hden : vandermondeProd (2 * K + 1) X * vandermondeProd (2 * K + 1) (Y ε) *
            P (2 * K + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hVX_ne hVY_ne) (hP_ne _)
        exact (((eq_div_iff hden).mp h1).symm).trans (mul_comm _ _)
      have hminor_det : ∀ i : Fin (2 * K + 1),
          (Matrix.of fun a b : Fin (2 * K) =>
            sincJ0 (t' * Real.sqrt (Fin.removeNth i X a * Y' ε b))).det =
          vandermondeProd (2 * K) (Fin.removeNth i X) * vandermondeProd (2 * K) (Y' ε) *
            P (2 * K) * harishChandraH (2 * K) (Fin.removeNth i X) (Y' ε) t' := by
        intro i
        have hXi_inj : Function.Injective (Fin.removeNth i X) :=
          hX.injective.comp i.succAbove_right_injective
        have hXi_nn : ∀ a, 0 ≤ Fin.removeNth i X a := fun a => hX_nn (i.succAbove a)
        have hVXi_ne : vandermondeProd (2 * K) (Fin.removeNth i X) ≠ 0 :=
          vandermondeProd_ne_zero hXi_inj
        have h1 := (part1_det_identity (2 * K) (Fin.removeNth i X) (Y' ε) t'
          (by omega) hXi_nn hY'_nn).2 hXi_inj hY'_inj ht'
        have hden : vandermondeProd (2 * K) (Fin.removeNth i X) * vandermondeProd (2 * K) (Y' ε) *
            P (2 * K) ≠ 0 := mul_ne_zero (mul_ne_zero hVXi_ne hVY'_ne) (hP_ne _)
        exact (((eq_div_iff hden).mp h1).symm).trans (mul_comm _ _)
      rw [hM_det] at hcof
      simp_rw [hminor_det] at hcof
      -- Divide both sides by vandermondeProd (2*K+1) X * vandermondeProd (2*K) (Y' ε) * P (2*K)
      let D0 : ℝ := vandermondeProd (2 * K + 1) X * vandermondeProd (2 * K) (Y' ε) * P (2 * K)
      have hD0_ne : D0 ≠ 0 := mul_ne_zero (mul_ne_zero hVX_ne hVY'_ne) (hP_ne _)
      have hLHS_mul : D0 * (∑ i : Fin (2 * K + 1),
          confluentWeight X i *
            harishChandraH (2 * K) (Fin.removeNth i X) (Y' ε) t' *
            sincJ0 (t' * Real.sqrt (X i) * r')) =
          ∑ i : Fin (2 * K + 1),
            ((-1 : ℝ) ^ (i.1 + 2 * K)) * sincJ0 (t' * Real.sqrt (X i) * r') *
              (vandermondeProd (2 * K) (Fin.removeNth i X) * vandermondeProd (2 * K) (Y' ε) *
                P (2 * K) * harishChandraH (2 * K) (Fin.removeNth i X) (Y' ε) t') := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        have hrem := vandermondeProd_removeNth (2 * K) X i
        have herase_ne : (∏ j ∈ Finset.univ.erase i, (X i - X j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj =>
            sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (hX.injective heq.symm)
        have hsign : (-1 : ℝ) ^ (2 * K - i.1) = (-1 : ℝ) ^ (i.1 + 2 * K) := by
          have hi2 : i.1 ≤ 2 * K := Nat.lt_succ_iff.mp i.2
          rcases Nat.even_or_odd i.1 with ⟨k, hk⟩ | ⟨k, hk⟩
          · have h1 : Even (2 * K - i.1) := ⟨K - k, by omega⟩
            have h2 : Even (i.1 + 2 * K) := ⟨k + K, by omega⟩
            rw [h1.neg_one_pow, h2.neg_one_pow]
          · have h1 : Odd (2 * K - i.1) := ⟨K - k - 1, by omega⟩
            have h2 : Odd (i.1 + 2 * K) := ⟨k + K, by omega⟩
            rw [h1.neg_one_pow, h2.neg_one_pow]
        dsimp only [D0]
        rw [hrem, hsign]
        unfold confluentWeight
        field_simp [herase_ne]
      have hRHS_mul : D0 * (((-t' ^ 2) ^ (2 * K) * (∏ j : Fin (2 * K), (r' ^ 2 - Y' ε j)) /
            (Nat.factorial (4 * K + 1) : ℝ)) * harishChandraH (2 * K + 1) X (Y ε) t') =
          vandermondeProd (2 * K + 1) X * vandermondeProd (2 * K + 1) (Y ε) *
            P (2 * K + 1) * harishChandraH (2 * K + 1) X (Y ε) t' := by
        dsimp only [D0, Y]
        rw [vandermondeProd_snoc, hP_succ]
        ring
      exact mul_left_cancel₀ hD0_ne (hLHS_mul.trans (hcof.symm.trans hRHS_mul.symm))
    -- Take ε → 0⁺ using continuity of harishChandraH
    have hcontL : Continuous (fun ε : ℝ =>
        ∑ i : Fin (2 * K + 1),
          confluentWeight X i *
            harishChandraH (2 * K) (Fin.removeNth i X) (Y' ε) t' *
            sincJ0 (t' * Real.sqrt (X i) * r')) := by
      refine continuous_finsetSum _ fun i _ => (continuous_const.mul ?_).mul continuous_const
      have harg : Continuous (fun ε : ℝ => (Fin.removeNth i X, Y' ε, t')) :=
        continuous_const.prodMk ((continuous_pi fun j =>
          continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const)
      exact (harishChandraH_continuous (2 * K)).comp harg
    have hcontR : Continuous (fun ε : ℝ =>
        ((-t' ^ 2) ^ (2 * K) * (∏ j : Fin (2 * K), (r' ^ 2 - Y' ε j)) /
            (Nat.factorial (4 * K + 1) : ℝ)) *
          harishChandraH (2 * K + 1) X (Y ε) t') := by
      refine ((continuous_const.mul (continuous_finsetProd _ fun j _ =>
        continuous_const.sub (continuous_const.add (continuous_const.mul continuous_id)))).div_const _).mul ?_
      have harg : Continuous (fun ε : ℝ => (X, Y ε, t')) := by
        refine continuous_const.prodMk ((continuous_pi fun j => ?_).prodMk continuous_const)
        refine Fin.lastCases ?_ (fun a => ?_) j
        · simpa [Y] using (continuous_const : Continuous (fun _ : ℝ => r' ^ 2))
        · have heq : (fun ε : ℝ => Y ε a.castSucc) = fun ε => A0 + ((a.1 : ℝ) + 1) * ε := by
            funext ε; simp [Y, Y']
          rw [heq]
          exact continuous_const.add (continuous_const.mul continuous_id)
      exact (harishChandraH_continuous (2 * K + 1)).comp harg
    have hlimL : Tendsto (fun ε : ℝ =>
        ∑ i : Fin (2 * K + 1),
          confluentWeight X i *
            harishChandraH (2 * K) (Fin.removeNth i X) (Y' ε) t' *
            sincJ0 (t' * Real.sqrt (X i) * r'))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ i : Fin (2 * K + 1),
          confluentWeight X i *
            harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) t' *
            sincJ0 (t' * Real.sqrt (X i) * r'))) := by
      have h0 := (hcontL.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [Y'] using h0
    have hlimR : Tendsto (fun ε : ℝ =>
        ((-t' ^ 2) ^ (2 * K) * (∏ j : Fin (2 * K), (r' ^ 2 - Y' ε j)) /
            (Nat.factorial (4 * K + 1) : ℝ)) *
          harishChandraH (2 * K + 1) X (Y ε) t')
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((-t' ^ 2) ^ (2 * K) * (r' ^ 2 - A0) ^ (2 * K) /
            (Nat.factorial (4 * K + 1) : ℝ)) *
          harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r' ^ 2)) t')) := by
      have h0 := (hcontR.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hY0 : Y 0 = Fin.snoc (fun _ => A0) (r' ^ 2) := by
        funext j; refine Fin.lastCases ?_ (fun a => ?_) j <;> simp [Y, Y']
      have hP0 : (∏ j : Fin (2 * K), (r' ^ 2 - Y' 0 j)) = (r' ^ 2 - A0) ^ (2 * K) := by
        simp [Y']
      simpa [hY0, hP0] using h0
    have hlimR' := hlimR.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
      exact (hstep ε hε.1 hε.2).symm)
    exact tendsto_nhds_unique hlimL hlimR'
  -- Step 2: extend to all r ≥ 0 (still t ≠ 0) by r' = r + δ → r⁺
  have hneq0 : ∀ t' : ℝ, t' ≠ 0 →
      ∑ i : Fin (2 * K + 1),
        confluentWeight X i *
          harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) t' *
          sincJ0 (t' * Real.sqrt (X i) * r) =
      ((-t' ^ 2) ^ (2 * K) * (r ^ 2 - A0) ^ (2 * K) / (Nat.factorial (4 * K + 1) : ℝ)) *
        harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) t' := by
    intro t' ht'
    by_cases hrA : r ^ 2 ≠ A0
    · exact hreg r t' hr hrA ht'
    · push Not at hrA
      have hcontL : Continuous (fun δ : ℝ =>
          ∑ i : Fin (2 * K + 1),
            confluentWeight X i *
              harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) t' *
              sincJ0 (t' * Real.sqrt (X i) * (r + δ))) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul
          (sincJ0_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))
      have hcontR : Continuous (fun δ : ℝ =>
          ((-t' ^ 2) ^ (2 * K) * ((r + δ) ^ 2 - A0) ^ (2 * K) /
              (Nat.factorial (4 * K + 1) : ℝ)) *
            harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) ((r + δ) ^ 2)) t') := by
        refine ((continuous_const.mul (((continuous_const.add continuous_id).pow 2).sub continuous_const |>.pow _)).div_const _).mul ?_
        have harg : Continuous (fun δ : ℝ =>
            (X, Fin.snoc (α := fun _ => ℝ) (fun _ : Fin (2 * K) => A0) ((r + δ) ^ 2), t')) := by
          refine continuous_const.prodMk ((continuous_pi fun j => ?_).prodMk continuous_const)
          refine Fin.lastCases ?_ (fun a => ?_) j
          · have heq : (fun δ : ℝ => Fin.snoc (α := fun _ => ℝ) (fun _ : Fin (2 * K) => A0) ((r + δ) ^ 2) (Fin.last (2 * K))) =
                fun δ => (r + δ) ^ 2 := by funext δ; simp
            rw [heq]
            exact (continuous_const.add continuous_id).pow 2
          · have heq : (fun δ : ℝ => Fin.snoc (α := fun _ => ℝ) (fun _ : Fin (2 * K) => A0) ((r + δ) ^ 2) a.castSucc) =
                fun _ => A0 := by funext δ; simp
            rw [heq]
            exact continuous_const
        exact (harishChandraH_continuous (2 * K + 1)).comp harg
      have hlimL : Tendsto (fun δ : ℝ =>
          ∑ i : Fin (2 * K + 1),
            confluentWeight X i *
              harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) t' *
              sincJ0 (t' * Real.sqrt (X i) * (r + δ)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∑ i : Fin (2 * K + 1),
            confluentWeight X i *
              harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) t' *
              sincJ0 (t' * Real.sqrt (X i) * r))) := by
        simpa using (hcontL.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hlimR : Tendsto (fun δ : ℝ =>
          ((-t' ^ 2) ^ (2 * K) * ((r + δ) ^ 2 - A0) ^ (2 * K) /
              (Nat.factorial (4 * K + 1) : ℝ)) *
            harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) ((r + δ) ^ 2)) t')
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (((-t' ^ 2) ^ (2 * K) * (r ^ 2 - A0) ^ (2 * K) /
              (Nat.factorial (4 * K + 1) : ℝ)) *
            harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) t')) := by
        simpa using (hcontR.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hlimR' := hlimR.congr' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => by
        have hne : (r + δ) ^ 2 ≠ A0 := by nlinarith
        exact (hreg (r + δ) t' (by linarith) hne ht').symm)
      exact tendsto_nhds_unique hlimL hlimR'
  -- Step 3: extend to t = 0 by t' → 0⁺
  by_cases ht : t ≠ 0
  · exact hneq0 t ht
  · push Not at ht
    subst ht
    have hcontL : Continuous (fun s : ℝ =>
        ∑ i : Fin (2 * K + 1),
          confluentWeight X i *
            harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) s *
            sincJ0 (s * Real.sqrt (X i) * r)) := by
      refine continuous_finsetSum _ fun i _ => (continuous_const.mul ?_).mul
        (sincJ0_continuous.comp ((continuous_id.mul continuous_const).mul continuous_const))
      have harg : Continuous (fun s : ℝ => (Fin.removeNth i X, (fun _ : Fin (2 * K) => A0), s)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      exact (harishChandraH_continuous (2 * K)).comp harg
    have hcontR : Continuous (fun s : ℝ =>
        ((-s ^ 2) ^ (2 * K) * (r ^ 2 - A0) ^ (2 * K) / (Nat.factorial (4 * K + 1) : ℝ)) *
          harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) s) := by
      refine (((continuous_id.pow 2).neg.pow _ |>.mul continuous_const).div_const _).mul ?_
      have harg : Continuous (fun s : ℝ =>
          (X, Fin.snoc (α := fun _ => ℝ) (fun _ : Fin (2 * K) => A0) (r ^ 2), s)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      exact (harishChandraH_continuous (2 * K + 1)).comp harg
    have hlimL : Tendsto (fun s : ℝ =>
        ∑ i : Fin (2 * K + 1),
          confluentWeight X i *
            harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) s *
            sincJ0 (s * Real.sqrt (X i) * r))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ i : Fin (2 * K + 1),
          confluentWeight X i *
            harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) 0 *
            sincJ0 (0 * Real.sqrt (X i) * r))) := by
      simpa using (hcontL.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hlimR : Tendsto (fun s : ℝ =>
        ((-s ^ 2) ^ (2 * K) * (r ^ 2 - A0) ^ (2 * K) / (Nat.factorial (4 * K + 1) : ℝ)) *
          harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) s)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((-(0 : ℝ) ^ 2) ^ (2 * K) * (r ^ 2 - A0) ^ (2 * K) / (Nat.factorial (4 * K + 1) : ℝ)) *
          harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) 0)) := by
      simpa using (hcontR.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hlimR' := hlimR.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) =>
      (hneq0 s hs.ne').symm)
    exact tendsto_nhds_unique hlimL hlimR'

end Part1ConfluentIdentity

/-! ## Part 2: 3D-to-1D Radial Marginal, Polar Coordinates, and `SO(3)` Sphere Law -/

section Part2RadialAndSphere

attribute [local instance] haarSO_isProbabilityMeasure haarSO_isMulLeftInvariant

/-- Measure-preserving equivalence `Vec3 ≃ᵐ ℝ × (ℝ × ℝ)` sending `v ↦ (v 0, (v 1, v 2))`. -/
private noncomputable def vec3ProdEquiv : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))

private lemma vec3ProdEquiv_apply (v : Vec3) :
    vec3ProdEquiv v = (v 0, (v 1, v 2)) := rfl

private lemma vec3ProdEquiv_symm_apply (p : ℝ × (ℝ × ℝ)) :
    vec3ProdEquiv.symm p = WithLp.toLp 2 ![p.1, p.2.1, p.2.2] := by
  ext i
  fin_cases i <;> rfl

private lemma norm_vec3ProdEquiv_symm (p : ℝ × (ℝ × ℝ)) :
    ‖vec3ProdEquiv.symm p‖ = Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
  rw [vec3ProdEquiv_symm_apply, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

private lemma volume_preserving_vec3Prod :
    MeasurePreserving vec3ProdEquiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))
      volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact (h3.comp h2).comp h1

/-- Linear isometry equiv on `Vec3` induced by `R ∈ SO(3)`. -/
private noncomputable def so3LinearIsometryEquiv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  { toFun := fun v => WithLp.toLp 2 (R.1.mulVec v.ofLp)
    invFun := fun v => WithLp.toLp 2 (R.1.transpose.mulVec v.ofLp)
    map_add' := fun u v => by
      ext i; simp [Matrix.mulVec_add]
    map_smul' := fun c v => by
      ext i; simp [Matrix.mulVec_smul]
    left_inv := fun v => by
      have hRR : R.1.transpose * R.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using R.2.1.1
      ext i; simp [Matrix.mulVec_mulVec, hRR]
    right_inv := fun v => by
      have hRR : R.1 * R.1.transpose = 1 := R.2.1.2
      ext i; simp [Matrix.mulVec_mulVec, hRR]
    norm_map' := fun v => by
      have hRR : R.1.transpose * R.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using R.2.1.1
      have hsq : ‖WithLp.toLp 2 (R.1.mulVec v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        have hdot : ∀ a b : Fin 3 → ℝ,
            inner ℝ (WithLp.toLp 2 a) (WithLp.toLp 2 b) = dotProduct a b := fun a b => by
          simp [PiLp.inner_apply, dotProduct, mul_comm]
        rw [hdot, show v = WithLp.toLp 2 v.ofLp from rfl, hdot]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hRR,
          Matrix.one_mulVec]
      change ‖WithLp.toLp 2 (R.1.mulVec v.ofLp)‖ = ‖v‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (R.1.mulVec v.ofLp)), norm_nonneg v] }

private lemma so3_volume_preserving (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (fun v : Vec3 => WithLp.toLp 2 (R.1.mulVec v.ofLp)) volume volume :=
  (so3LinearIsometryEquiv R).measurePreserving

/-- 2D polar-coordinate reduction for a continuous compactly supported radial slice on `ℝ²`. -/
private lemma integral_prod_radial_polar (g : ℝ → ℝ) (hg_cont : Continuous g)
    (R : ℝ) (hR : 0 < R) (hg_supp : ∀ u, R ≤ u → g u = 0) (x : ℝ) :
    (∫ p : ℝ × ℝ, g (Real.sqrt (x ^ 2 + p.1 ^ 2 + p.2 ^ 2))) =
      2 * Real.pi * ∫ u in Set.Ioi |x|, u * g u := by
  rw [← integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hfun : ∀ p : ℝ × ℝ,
      p.1 • g (Real.sqrt (x ^ 2 + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
        p.1 * g (Real.sqrt (x ^ 2 + p.1 ^ 2)) := by
    intro p
    simp only [smul_eq_mul, polarCoord_symm_apply]
    congr 3
    have hcs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq p.2
      nlinarith
    linarith
  simp_rw [hfun]
  have hrad_supp : ∀ ρ : ℝ, R ≤ ρ → ρ * g (Real.sqrt (x ^ 2 + ρ ^ 2)) = 0 := by
    intro ρ hρ
    have hle : R ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := by
      calc R ≤ ρ := hρ
        _ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
    rw [hg_supp _ hle, mul_zero]
  have hrad_cont : Continuous (fun ρ : ℝ => ρ * g (Real.sqrt (x ^ 2 + ρ ^ 2))) :=
    continuous_id.mul (hg_cont.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))))
  have hprod_mul : (∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 * g (Real.sqrt (x ^ 2 + p.1 ^ 2))) =
      (∫ ρ in Set.Ioi (0 : ℝ), ρ * g (Real.sqrt (x ^ 2 + ρ ^ 2))) *
        (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [Measure.volume_eq_prod]
    simpa [mul_one] using setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun ρ : ℝ => ρ * g (Real.sqrt (x ^ 2 + ρ ^ 2))) (g := fun _ : ℝ => (1 : ℝ))
      (s := Set.Ioi (0 : ℝ)) (t := Set.Ioo (-Real.pi) Real.pi)
  rw [hprod_mul, setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]
  have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [h2pi, mul_comm _ (2 * Real.pi)]
  congr 1
  -- Reduce both Ioi integrals to interval integrals on [0, R] and [|x|, √(x^2 + R^2)]
  have hI1 : (∫ ρ in Set.Ioi (0 : ℝ), ρ * g (Real.sqrt (x ^ 2 + ρ ^ 2))) =
      ∫ ρ in (0 : ℝ)..R, ρ * g (Real.sqrt (x ^ 2 + ρ ^ 2)) := by
    rw [intervalIntegral.integral_of_le hR.le]
    have hU : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R := by
      ext ρ; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h0; rcases le_or_gt ρ R with hle | hgt
        · exact Or.inl ⟨h0, hle⟩
        · exact Or.inr hgt
      · rintro (⟨h0, _⟩ | hgt); exact h0; linarith
    have hD : Disjoint (Set.Ioc (0 : ℝ) R) (Set.Ioi R) :=
      Set.disjoint_left.mpr fun ρ h1 h2 => not_lt_of_ge h1.2 h2
    have hzero : ∫ ρ in Set.Ioi R, ρ * g (Real.sqrt (x ^ 2 + ρ ^ 2)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ => hrad_supp ρ (le_of_lt hρ)
    rw [hU, setIntegral_union hD measurableSet_Ioi
      (hrad_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)
      ((integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun
        (fun ρ hρ => (hrad_supp ρ (le_of_lt hρ)).symm) measurableSet_Ioi), hzero, add_zero]
  have hR_le_end : R ≤ Real.sqrt (x ^ 2 + R ^ 2) := by
    calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.le).symm
      _ ≤ Real.sqrt (x ^ 2 + R ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  have hx_le_end : |x| ≤ Real.sqrt (x ^ 2 + R ^ 2) := by
    calc |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
      _ ≤ Real.sqrt (x ^ 2 + R ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg R])
  have hI2 : (∫ u in Set.Ioi |x|, u * g u) =
      ∫ u in |x|..(Real.sqrt (x ^ 2 + R ^ 2)), u * g u := by
    rw [intervalIntegral.integral_of_le hx_le_end]
    have hU : Set.Ioi |x| = Set.Ioc |x| (Real.sqrt (x ^ 2 + R ^ 2)) ∪ Set.Ioi (Real.sqrt (x ^ 2 + R ^ 2)) := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h0; rcases le_or_gt u (Real.sqrt (x ^ 2 + R ^ 2)) with hle | hgt
        · exact Or.inl ⟨h0, hle⟩
        · exact Or.inr hgt
      · rintro (⟨h0, _⟩ | hgt); exact h0; linarith
    have hD : Disjoint (Set.Ioc |x| (Real.sqrt (x ^ 2 + R ^ 2))) (Set.Ioi (Real.sqrt (x ^ 2 + R ^ 2))) :=
      Set.disjoint_left.mpr fun u h1 h2 => not_lt_of_ge h1.2 h2
    have hzero : ∫ u in Set.Ioi (Real.sqrt (x ^ 2 + R ^ 2)), u * g u = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
        rw [hg_supp u (le_trans hR_le_end (le_of_lt hu)), mul_zero]
    have hint_Ioc : IntegrableOn (fun u : ℝ => u * g u) (Set.Ioc |x| (Real.sqrt (x ^ 2 + R ^ 2))) :=
      (continuous_id.mul hg_cont).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
    have hint_Ioi : IntegrableOn (fun u : ℝ => u * g u) (Set.Ioi (Real.sqrt (x ^ 2 + R ^ 2))) :=
      (integrableOn_zero (μ := volume) (s := Set.Ioi _)).congr_fun
        (fun u hu => by rw [hg_supp u (le_trans hR_le_end (le_of_lt hu)), mul_zero]) measurableSet_Ioi
    rw [hU, setIntegral_union hD measurableSet_Ioi hint_Ioc hint_Ioi, hzero, add_zero]
  rw [hI1, hI2]
  by_cases hx0 : x = 0
  · subst hx0
    simp only [sq, zero_mul, zero_add, abs_zero, Real.sqrt_mul_self hR.le]
    refine intervalIntegral.integral_congr fun ρ hρ => ?_
    rw [Set.uIcc_of_le hR.le] at hρ
    rw [Real.sqrt_mul_self hρ.1]
  · have hxpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    let φ : ℝ → ℝ := fun ρ => Real.sqrt (x ^ 2 + ρ ^ 2)
    let φ' : ℝ → ℝ := fun ρ => ρ / Real.sqrt (x ^ 2 + ρ ^ 2)
    have hφ_deriv : ∀ ρ ∈ Set.uIcc (0 : ℝ) R, HasDerivAt φ (φ' ρ) ρ := by
      intro ρ _
      have hpos : x ^ 2 + ρ ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have h1 : HasDerivAt (fun r : ℝ => x ^ 2 + r ^ 2) (2 * ρ) ρ := by
        simpa using (hasDerivAt_pow 2 ρ).const_add (x ^ 2)
      have h2 := h1.sqrt hpos
      refine h2.congr_deriv ?_
      dsimp only [φ']; field_simp
    have hφ'_cont : ContinuousOn φ' (Set.uIcc (0 : ℝ) R) := by
      refine continuousOn_id.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).continuousOn ?_
      intro ρ _; exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hcg : Continuous (fun u : ℝ => u * g u) := continuous_id.mul hg_cont
    have hsub := intervalIntegral.integral_comp_mul_deriv hφ_deriv hφ'_cont hcg
    have hφ0 : φ 0 = |x| := by simp [φ, Real.sqrt_sq_eq_abs]
    have hφR : φ R = Real.sqrt (x ^ 2 + R ^ 2) := rfl
    rw [hφ0, hφR] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun ρ _ => ?_
    have hpos : Real.sqrt (x ^ 2 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [Function.comp_apply, φ, φ']
    field_simp [hpos]

/-- For a continuous compactly supported radial profile `f0 : ℝ → ℝ` and `E > 0`, the 3D recoil
integral equals `2 * radialMarginal1D f0 (Real.sqrt E)`. -/
private lemma integral_vec3_radial_recoil (f0 : ℝ → ℝ) (hf0_cont : Continuous f0)
    (R : ℝ) (hR : 0 < R) (hf0_supp : ∀ u, R ≤ u → f0 u = 0) (E : ℝ) (hE : 0 < E) :
    (∫ w : Vec3, recoilKernel E (‖w‖ ^ 2) * f0 ‖w‖) =
      2 * radialMarginal1D f0 (Real.sqrt E) := by
  let sE : ℝ := Real.sqrt E
  have hsE : 0 < sE := Real.sqrt_pos.mpr hE
  -- Reduce 3D integral to ℝ × (ℝ × ℝ) via vec3ProdEquiv
  have hmp := volume_preserving_vec3Prod
  rw [← hmp.symm.integral_comp']
  have hrewrite : ∀ p : ℝ × (ℝ × ℝ),
      recoilKernel E (‖vec3ProdEquiv.symm p‖ ^ 2) * f0 ‖vec3ProdEquiv.symm p‖ =
        (if sE ≤ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) then
          (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))⁻¹ *
            f0 (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))
        else 0) := by
    intro p
    rw [norm_vec3ProdEquiv_symm]
    set u := Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    unfold recoilKernel
    by_cases hle : sE ≤ u
    · have hu_pos : 0 < u := lt_of_lt_of_le hsE hle
      have hcond : 0 < u ^ 2 ∧ 0 < E ∧ E ≤ u ^ 2 := by
        refine ⟨sq_pos_of_pos hu_pos, hE, ?_⟩
        calc E = sE ^ 2 := (Real.sq_sqrt hE.le).symm
          _ ≤ u ^ 2 := sq_le_sq' (by linarith) hle
      rw [ite_eq_left hcond, ite_eq_left hle, Real.sqrt_sq hu]
    · have hnot : ¬(0 < u ^ 2 ∧ 0 < E ∧ E ≤ u ^ 2) := by
        rintro ⟨_, _, hEu⟩
        apply hle
        calc sE = Real.sqrt E := rfl
          _ ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hEu
          _ = u := Real.sqrt_sq hu
      rw [ite_eq_right hnot, ite_eq_right hle, zero_mul]
  simp_rw [hrewrite]
  -- Define the radial integrand h(u) = 1_{sE ≤ u} u⁻¹ f0 u
  let h : ℝ → ℝ := fun u => if sE ≤ u then u⁻¹ * f0 u else 0
  have hh_supp : ∀ u, R ≤ u → h u = 0 := fun u hu => by
    dsimp only [h]; split_ifs
    · rw [hf0_supp u hu, mul_zero]
    · rfl
  have hh_meas : Measurable h :=
    Measurable.ite measurableSet_Ici (measurable_inv.mul hf0_cont.measurable) measurable_const
  -- Uniform bound on |f0|
  rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R) hf0_cont.continuousOn with ⟨Mf, hMf⟩
  have hf0_bd : ∀ u, 0 ≤ u → |f0 u| ≤ max Mf 0 := fun u hu => by
    by_cases hle : u ≤ R
    · exact le_trans (hMf u ⟨by linarith, hle⟩) (le_max_left _ _)
    · rw [hf0_supp u (le_of_not_ge hle), abs_zero]; exact le_max_right _ _
  have hh_bd : ∀ u, 0 ≤ u → |h u| ≤ sE⁻¹ * max Mf 0 := fun u hu => by
    dsimp only [h]
    split_ifs with hle
    · rw [abs_mul, abs_inv, abs_of_pos (lt_of_lt_of_le hsE hle)]
      exact mul_le_mul (inv_anti₀ hsE hle) (hf0_bd u hu) (abs_nonneg _) (inv_nonneg.mpr hsE.le)
    · rw [abs_zero]; positivity
  -- Joint integrability on ℝ × (ℝ × ℝ) via support inside [-R, R] × ([-R, R] × [-R, R])
  let B3 : Set (ℝ × (ℝ × ℝ)) := Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
  have hB3_meas : MeasurableSet B3 :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hB3_fin : volume B3 ≠ ⊤ := by
    simp only [B3, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne
      (ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)
  have h_joint_int : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      h (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) := by
    have hdom : Integrable (B3.indicator fun _ : ℝ × (ℝ × ℝ) => sE⁻¹ * max Mf 0) :=
      (integrableOn_const hB3_fin).integrable_indicator hB3_meas
    refine hdom.mono' (hh_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ B3
    · rw [Set.indicator_of_mem hp]
      exact hh_bd _ (Real.sqrt_nonneg _)
    · rw [Set.indicator_of_notMem hp]
      have hge : R ≤ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
        have hnot : R < |p.1| ∨ R < |p.2.1| ∨ R < |p.2.2| := by
          by_contra hall
          push Not at hall
          apply hp
          exact ⟨abs_le.mp hall.1, abs_le.mp hall.2.1, abs_le.mp hall.2.2⟩
        rcases hnot with h1 | h2 | h3
        · calc R ≤ |p.1| := h1.le
            _ = Real.sqrt (p.1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2])
        · calc R ≤ |p.2.1| := h2.le
            _ = Real.sqrt (p.2.1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2])
        · calc R ≤ |p.2.2| := h3.le
            _ = Real.sqrt (p.2.2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1])
      rw [hh_supp _ hge, abs_zero]
  change (∫ p : ℝ × (ℝ × ℝ), h (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) = _
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  -- Evaluate the inner ℝ² integral for each fixed x via 2D polar coordinates
  have hinner : ∀ x : ℝ,
      (∫ q : ℝ × ℝ, h (Real.sqrt (x ^ 2 + q.1 ^ 2 + q.2 ^ 2))) =
        2 * Real.pi * ∫ u in Set.Ioi (max |x| sE), f0 u := by
    intro x
    rw [← integral_comp_polarCoord_symm]
    have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    rw [htarget]
    have hfun : ∀ p : ℝ × ℝ,
        p.1 • h (Real.sqrt (x ^ 2 + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
          p.1 * h (Real.sqrt (x ^ 2 + p.1 ^ 2)) := by
      intro p
      simp only [smul_eq_mul, polarCoord_symm_apply]
      congr 3
      have hcs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        have := Real.cos_sq_add_sin_sq p.2; nlinarith
      linarith
    simp_rw [hfun]
    have hprod_mul : (∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * h (Real.sqrt (x ^ 2 + p.1 ^ 2))) =
        (∫ ρ in Set.Ioi (0 : ℝ), ρ * h (Real.sqrt (x ^ 2 + ρ ^ 2))) *
          (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      rw [Measure.volume_eq_prod]
      simpa [mul_one] using setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (f := fun ρ : ℝ => ρ * h (Real.sqrt (x ^ 2 + ρ ^ 2))) (g := fun _ : ℝ => (1 : ℝ))
        (s := Set.Ioi (0 : ℝ)) (t := Set.Ioo (-Real.pi) Real.pi)
    rw [hprod_mul, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]
    have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [h2pi, mul_comm _ (2 * Real.pi)]
    congr 1
    -- Split by whether R ≤ max |x| sE
    by_cases hRle : R ≤ max |x| sE
    · have hL0 : ∫ ρ in Set.Ioi (0 : ℝ), ρ * h (Real.sqrt (x ^ 2 + ρ ^ 2)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun ρ (hρ : 0 < ρ) => ?_
        by_cases hle : sE ≤ Real.sqrt (x ^ 2 + ρ ^ 2)
        · have hgeR : R ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := by
            rcases max_choice |x| sE with hm | hm
            · rw [hm] at hRle
              calc R ≤ |x| := hRle
                _ = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
                _ ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ρ])
            · rw [hm] at hRle; exact le_trans hRle hle
          rw [hh_supp _ hgeR, mul_zero]
        · simp only [h, ite_eq_right hle, mul_zero]
      have hR0 : ∫ u in Set.Ioi (max |x| sE), f0 u = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu => hf0_supp u (le_trans hRle (le_of_lt hu))
      rw [hL0, hR0]
    · push Not at hRle
      let ρ0 : ℝ := if |x| < sE then Real.sqrt (E - x ^ 2) else 0
      have hρ0_nn : 0 ≤ ρ0 := by dsimp only [ρ0]; split_ifs <;> positivity
      have hρ0_sq : x ^ 2 + ρ0 ^ 2 = (max |x| sE) ^ 2 := by
        dsimp only [ρ0]
        split_ifs with hlt
        · have hx2 : x ^ 2 < E := by
            have := sq_lt_sq' (by linarith [abs_nonneg x]) hlt
            rw [sq_abs, Real.sq_sqrt hE.le] at this; exact this
          rw [Real.sq_sqrt (by linarith), max_eq_right hlt.le, Real.sq_sqrt hE.le]; ring
        · push Not at hlt
          rw [max_eq_left hlt, sq_abs]; ring
      have hρ0_le_R : ρ0 ≤ R := by
        have h1 : ρ0 ^ 2 ≤ R ^ 2 := by
          have : (max |x| sE) ^ 2 ≤ R ^ 2 :=
            sq_le_sq' (by linarith [le_max_right |x| sE, hsE, hR]) hRle.le
          nlinarith [sq_nonneg x]
        nlinarith [hρ0_nn, hR.le]
      have hR_le_end : R ≤ Real.sqrt (x ^ 2 + R ^ 2) := by
        calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.le).symm
          _ ≤ Real.sqrt (x ^ 2 + R ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
      have hm_le_end : max |x| sE ≤ Real.sqrt (x ^ 2 + R ^ 2) := le_trans hRle.le hR_le_end
      -- Reduce Ioi 0 integral to intervalIntegral ρ0..R via exact partition Ioc 0 ρ0 ∪ (Ioc ρ0 R ∪ Ioi R)
      have hL_eq : (∫ ρ in Set.Ioi (0 : ℝ), ρ * h (Real.sqrt (x ^ 2 + ρ ^ 2))) =
          ∫ ρ in ρ0..R, (ρ / Real.sqrt (x ^ 2 + ρ ^ 2)) * f0 (Real.sqrt (x ^ 2 + ρ ^ 2)) := by
        have hpart : Set.Ioi (0 : ℝ) = Set.Ioc 0 ρ0 ∪ (Set.Ioc ρ0 R ∪ Set.Ioi R) := by
          ext ρ; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          constructor
          · intro h0
            rcases le_or_gt ρ ρ0 with h1 | h1
            · exact Or.inl ⟨h0, h1⟩
            · rcases le_or_gt ρ R with h2 | h2
              · exact Or.inr (Or.inl ⟨h1, h2⟩)
              · exact Or.inr (Or.inr h2)
          · rintro (⟨h0, _⟩ | (⟨h1, _⟩ | h2))
            · exact h0
            · exact lt_of_le_of_lt hρ0_nn h1
            · exact lt_trans hR h2
        have hd1 : Disjoint (Set.Ioc (0 : ℝ) ρ0) (Set.Ioc ρ0 R ∪ Set.Ioi R) := by
          rw [Set.disjoint_left]; rintro ρ h1 (h2 | h2)
          · exact not_lt_of_ge h1.2 h2.1
          · exact not_lt_of_ge (le_trans h1.2 hρ0_le_R) h2
        have hd2 : Disjoint (Set.Ioc ρ0 R) (Set.Ioi R) :=
          Set.disjoint_left.mpr fun ρ h1 h2 => not_lt_of_ge h1.2 h2
        have hzero1 : ∫ ρ in Set.Ioc (0 : ℝ) ρ0, ρ * h (Real.sqrt (x ^ 2 + ρ ^ 2)) = 0 := by
          rw [integral_Ioc_eq_integral_Ioo]
          refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ => ?_
          have hlt : Real.sqrt (x ^ 2 + ρ ^ 2) < sE := by
            have hρ0_pos : 0 < ρ0 := lt_trans hρ.1 hρ.2
            have hlt_x : |x| < sE := by
              by_contra hge
              have : ρ0 = 0 := by simp [ρ0, hge]
              linarith
            have hsq : x ^ 2 + ρ ^ 2 < E := by
              have h1 : ρ ^ 2 < ρ0 ^ 2 := sq_lt_sq' (by linarith [hρ.1]) hρ.2
              have h2 : x ^ 2 + ρ0 ^ 2 = E := by
                rw [hρ0_sq, max_eq_right hlt_x.le, Real.sq_sqrt hE.le]
              linarith
            calc Real.sqrt (x ^ 2 + ρ ^ 2) < Real.sqrt E :=
                Real.sqrt_lt_sqrt (by positivity) hsq
              _ = sE := rfl
          simp only [h, ite_eq_right (not_le_of_gt hlt), mul_zero]
        have hzero3 : ∫ ρ in Set.Ioi R, ρ * h (Real.sqrt (x ^ 2 + ρ ^ 2)) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun ρ (hρ : R < ρ) => ?_
          have hgeR : R ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := by
            calc R ≤ ρ := hρ.le
              _ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq (lt_trans hR hρ).le).symm
              _ ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
          rw [hh_supp _ hgeR, mul_zero]
        have hmid_eq : (∫ ρ in Set.Ioc ρ0 R, ρ * h (Real.sqrt (x ^ 2 + ρ ^ 2))) =
            ∫ ρ in Set.Ioc ρ0 R, (ρ / Real.sqrt (x ^ 2 + ρ ^ 2)) * f0 (Real.sqrt (x ^ 2 + ρ ^ 2)) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun ρ hρ => ?_
          have hge : sE ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := by
            have hsq : sE ^ 2 ≤ x ^ 2 + ρ ^ 2 := by
              have h1 : ρ0 ^ 2 ≤ ρ ^ 2 := sq_le_sq' (by linarith [hρ0_nn, hρ.1]) hρ.1.le
              have h2 : sE ^ 2 ≤ (max |x| sE) ^ 2 :=
                sq_le_sq' (by linarith [hsE, le_max_right |x| sE]) (le_max_right |x| sE)
              linarith
            calc sE = Real.sqrt (sE ^ 2) := (Real.sqrt_sq hsE.le).symm
              _ ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := Real.sqrt_le_sqrt hsq
          simp only [h, ite_eq_left hge, div_eq_mul_inv, mul_assoc]
        have hint_1 : IntegrableOn (fun ρ : ℝ => ρ * h (Real.sqrt (x ^ 2 + ρ ^ 2))) (Set.Ioc 0 ρ0) := by
          rw [integrableOn_Ioc_iff_integrableOn_Ioo]
          refine (integrableOn_zero (μ := volume) (s := Set.Ioo 0 ρ0)).congr_fun (fun ρ hρ => ?_) measurableSet_Ioo
          have hlt : Real.sqrt (x ^ 2 + ρ ^ 2) < sE := by
            have hρ0_pos : 0 < ρ0 := lt_trans hρ.1 hρ.2
            have hlt_x : |x| < sE := by
              by_contra hge
              have : ρ0 = 0 := by simp [ρ0, hge]
              linarith
            have hsq : x ^ 2 + ρ ^ 2 < E := by
              have h1 : ρ ^ 2 < ρ0 ^ 2 := sq_lt_sq' (by linarith [hρ.1]) hρ.2
              have h2 : x ^ 2 + ρ0 ^ 2 = E := by
                rw [hρ0_sq, max_eq_right hlt_x.le, Real.sq_sqrt hE.le]
              linarith
            exact Real.sqrt_lt_sqrt (by positivity) hsq
          simp only [h, ite_eq_right (not_le_of_gt hlt), mul_zero]
        have hint_2_rhs : ContinuousOn
            (fun ρ : ℝ => (ρ / Real.sqrt (x ^ 2 + ρ ^ 2)) * f0 (Real.sqrt (x ^ 2 + ρ ^ 2)))
            (Set.Icc ρ0 R) := by
          refine (continuousOn_id.div
            (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).continuousOn ?_).mul
            (hf0_cont.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))).continuousOn
          intro ρ hρ
          have hpos : 0 < x ^ 2 + ρ ^ 2 := by
            have h1 : ρ0 ^ 2 ≤ ρ ^ 2 := sq_le_sq' (by linarith [hρ0_nn, hρ.1]) hρ.1
            have h2 : 0 < (max |x| sE) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hsE (le_max_right _ _))
            linarith
          exact (Real.sqrt_pos.mpr hpos).ne'
        have hint_2 : IntegrableOn (fun ρ : ℝ => ρ * h (Real.sqrt (x ^ 2 + ρ ^ 2))) (Set.Ioc ρ0 R) := by
          refine (hint_2_rhs.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self).congr_fun
            (fun ρ hρ => ?_) measurableSet_Ioc
          have hge : sE ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := by
            have hsq : sE ^ 2 ≤ x ^ 2 + ρ ^ 2 := by
              have h1 : ρ0 ^ 2 ≤ ρ ^ 2 := sq_le_sq' (by linarith [hρ0_nn, hρ.1]) hρ.1.le
              have h2 : sE ^ 2 ≤ (max |x| sE) ^ 2 :=
                sq_le_sq' (by linarith [hsE, le_max_right |x| sE]) (le_max_right |x| sE)
              linarith
            calc sE = Real.sqrt (sE ^ 2) := (Real.sqrt_sq hsE.le).symm
              _ ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := Real.sqrt_le_sqrt hsq
          simp only [h, ite_eq_left hge, div_eq_mul_inv, mul_assoc]
        have hint_3 : IntegrableOn (fun ρ : ℝ => ρ * h (Real.sqrt (x ^ 2 + ρ ^ 2))) (Set.Ioi R) := by
          refine (integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun (fun ρ (hρ : R < ρ) => ?_) measurableSet_Ioi
          have hgeR : R ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := by
            calc R ≤ ρ := hρ.le
              _ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq (lt_trans hR hρ).le).symm
              _ ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
          rw [hh_supp _ hgeR, mul_zero]
        rw [hpart, setIntegral_union hd1 (measurableSet_Ioc.union measurableSet_Ioi) hint_1 (hint_2.union hint_3),
          setIntegral_union hd2 measurableSet_Ioi hint_2 hint_3, hzero1, hzero3, zero_add, add_zero,
          hmid_eq, ← intervalIntegral.integral_of_le hρ0_le_R]
      -- Substitute u = √(x^2 + ρ^2) on [ρ0, R]
      have hsub : (∫ ρ in ρ0..R, (ρ / Real.sqrt (x ^ 2 + ρ ^ 2)) * f0 (Real.sqrt (x ^ 2 + ρ ^ 2))) =
          ∫ u in (max |x| sE)..(Real.sqrt (x ^ 2 + R ^ 2)), f0 u := by
        let φ : ℝ → ℝ := fun ρ => Real.sqrt (x ^ 2 + ρ ^ 2)
        let φ' : ℝ → ℝ := fun ρ => ρ / Real.sqrt (x ^ 2 + ρ ^ 2)
        have hpos_on : ∀ ρ ∈ Set.uIcc ρ0 R, 0 < x ^ 2 + ρ ^ 2 := by
          intro ρ hρ
          rw [Set.uIcc_of_le hρ0_le_R] at hρ
          have h1 : ρ0 ^ 2 ≤ ρ ^ 2 := sq_le_sq' (by linarith [hρ0_nn, hρ.1]) hρ.1
          have h2 : 0 < (max |x| sE) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hsE (le_max_right _ _))
          linarith
        have hφ_deriv : ∀ ρ ∈ Set.uIcc ρ0 R, HasDerivAt φ (φ' ρ) ρ := by
          intro ρ hρ
          have h1 : HasDerivAt (fun r : ℝ => x ^ 2 + r ^ 2) (2 * ρ) ρ := by
            simpa using (hasDerivAt_pow 2 ρ).const_add (x ^ 2)
          refine (h1.sqrt (hpos_on ρ hρ).ne').congr_deriv ?_
          dsimp only [φ']; field_simp
        have hφ'_cont : ContinuousOn φ' (Set.uIcc ρ0 R) :=
          continuousOn_id.div
            (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).continuousOn
            (fun ρ hρ => (Real.sqrt_pos.mpr (hpos_on ρ hρ)).ne')
        have hcomp := intervalIntegral.integral_comp_mul_deriv hφ_deriv hφ'_cont hf0_cont
        have hφ0 : φ ρ0 = max |x| sE := by
          dsimp only [φ]
          rw [hρ0_sq, Real.sqrt_sq (le_trans hsE.le (le_max_right _ _))]
        rw [hφ0] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun ρ _ => by
          dsimp only [Function.comp_apply, φ, φ']; ring
      have hR_eq : (∫ u in Set.Ioi (max |x| sE), f0 u) =
          ∫ u in (max |x| sE)..(Real.sqrt (x ^ 2 + R ^ 2)), f0 u := by
        rw [intervalIntegral.integral_of_le hm_le_end]
        have hU : Set.Ioi (max |x| sE) =
            Set.Ioc (max |x| sE) (Real.sqrt (x ^ 2 + R ^ 2)) ∪ Set.Ioi (Real.sqrt (x ^ 2 + R ^ 2)) := by
          ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          constructor
          · intro h0; rcases le_or_gt u (Real.sqrt (x ^ 2 + R ^ 2)) with hle | hgt
            · exact Or.inl ⟨h0, hle⟩
            · exact Or.inr hgt
          · rintro (⟨h0, _⟩ | hgt); exact h0; linarith
        have hD : Disjoint (Set.Ioc (max |x| sE) (Real.sqrt (x ^ 2 + R ^ 2)))
            (Set.Ioi (Real.sqrt (x ^ 2 + R ^ 2))) :=
          Set.disjoint_left.mpr fun u h1 h2 => not_lt_of_ge h1.2 h2
        have hzero : ∫ u in Set.Ioi (Real.sqrt (x ^ 2 + R ^ 2)), f0 u = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun u hu => hf0_supp u (le_trans hR_le_end (le_of_lt hu))
        rw [hU, setIntegral_union hD measurableSet_Ioi
          (hf0_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)
          ((integrableOn_zero (μ := volume) (s := Set.Ioi _)).congr_fun
            (fun u hu => (hf0_supp u (le_trans hR_le_end (le_of_lt hu))).symm) measurableSet_Ioi),
          hzero, add_zero]
      rw [hL_eq, hsub, hR_eq]
  simp_rw [hinner, integral_const_mul]
  -- Swap x and u integrals to get 4π ∫_{sE}^∞ u f0 u = 2 * radialMarginal1D f0 sE
  by_cases hRle_sE : R ≤ sE
  · have hL0 : ∫ x : ℝ, ∫ u in Set.Ioi (max |x| sE), f0 u = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
        hf0_supp u (le_trans hRle_sE (le_trans (le_max_right _ _) (le_of_lt hu)))
    have hR0 : radialMarginal1D f0 sE = 0 := by
      unfold radialMarginal1D
      rw [abs_of_pos hsE, setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
        rw [hf0_supp u (le_trans hRle_sE (le_of_lt hu)), mul_zero], mul_zero]
    rw [hL0, hR0, mul_zero, mul_zero]
  · push Not at hRle_sE
    -- Restrict outer x-integral to Icc (-R) R
    have hx_restrict : (∫ x : ℝ, ∫ u in Set.Ioi (max |x| sE), f0 u) =
        ∫ x in Set.Icc (-R) R, ∫ u in Set.Ioc sE R, if |x| < u then f0 u else 0 := by
      have h1 : (∫ x : ℝ, ∫ u in Set.Ioi (max |x| sE), f0 u) =
          ∫ x in Set.Icc (-R) R, ∫ u in Set.Ioi (max |x| sE), f0 u := by
        rw [← integral_indicator measurableSet_Icc]
        congr 1; funext x
        by_cases hx : x ∈ Set.Icc (-R) R
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hge : R ≤ |x| := by
            by_contra hlt; push Not at hlt; exact hx (abs_le.mp hlt.le)
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
            hf0_supp u (le_trans hge (le_trans (le_max_left _ _) (le_of_lt hu)))
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      have hU : Set.Ioi (max |x| sE) =
          (Set.Ioc sE R ∩ Set.Ioi |x|) ∪ (Set.Ioi R ∩ Set.Ioi (max |x| sE)) := by
        ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff]
        constructor
        · intro ⟨h1, h2⟩
          rcases le_or_gt u R with hle | hgt
          · exact Or.inl ⟨⟨h2, hle⟩, h1⟩
          · exact Or.inr ⟨hgt, h1, h2⟩
        · rintro (⟨⟨h2, _⟩, h1⟩ | ⟨_, h1, h2⟩) <;> exact ⟨h1, h2⟩
      have hD : Disjoint (Set.Ioc sE R ∩ Set.Ioi |x|) (Set.Ioi R ∩ Set.Ioi (max |x| sE)) :=
        Set.disjoint_left.mpr fun u h1 h2 => not_lt_of_ge h1.1.2 h2.1
      have hmeas2 : MeasurableSet (Set.Ioi R ∩ Set.Ioi (max |x| sE)) :=
        measurableSet_Ioi.inter measurableSet_Ioi
      have hzero : ∫ u in Set.Ioi R ∩ Set.Ioi (max |x| sE), f0 u = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu => hf0_supp u (le_of_lt hu.1)
      have hint2 : IntegrableOn f0 (Set.Ioi R ∩ Set.Ioi (max |x| sE)) :=
        (integrableOn_zero (μ := volume) (s := _)).congr_fun
          (fun u hu => (hf0_supp u (le_of_lt hu.1)).symm) hmeas2
      rw [hU, setIntegral_union hD hmeas2
        ((hf0_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self).mono_set
          Set.inter_subset_left) hint2, hzero, add_zero]
      rw [← setIntegral_indicator measurableSet_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      by_cases hlt : |x| < u
      · have hm : u ∈ Set.Ioi |x| := hlt
        rw [Set.indicator_of_mem hm, ite_eq_left hlt]
      · have hnm : u ∉ Set.Ioi |x| := hlt
        rw [Set.indicator_of_notMem hnm, ite_eq_right hlt]
    rw [hx_restrict]
    -- Apply Fubini on finite-measure rectangle Icc (-R) R ×ˢ Ioc sE R
    have hprod_int : Integrable (fun p : ℝ × ℝ => if |p.1| < p.2 then f0 p.2 else 0)
        ((volume.restrict (Set.Icc (-R) R)).prod (volume.restrict (Set.Ioc sE R))) := by
      have _ : IsFiniteMeasure (volume.restrict (Set.Icc (-R) R)) :=
        ⟨by simp⟩
      have _ : IsFiniteMeasure (volume.restrict (Set.Ioc sE R)) :=
        ⟨by simp⟩
      have hmeas : Measurable (fun p : ℝ × ℝ => if |p.1| < p.2 then f0 p.2 else 0) :=
        Measurable.ite (isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd).measurableSet
          (hf0_cont.measurable.comp measurable_snd) measurable_const
      refine (integrable_const (max Mf 0)).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs]
      split_ifs with hlt
      · exact hf0_bd p.2 (le_trans (abs_nonneg p.1) hlt.le)
      · rw [abs_zero]; exact le_max_right _ _
    rw [integral_integral_swap hprod_int]
    have hinner_u : ∀ u ∈ Set.Ioc sE R,
        (∫ x in Set.Icc (-R) R, if |x| < u then f0 u else 0) = 2 * u * f0 u := by
      intro u hu
      have hu_pos : 0 < u := lt_trans hsE hu.1
      have hset : (fun x : ℝ => if |x| < u then f0 u else 0) =
          (Set.Ioo (-u) u).indicator (fun _ => f0 u) := by
        funext x
        by_cases hlt : |x| < u
        · have hm : x ∈ Set.Ioo (-u) u := abs_lt.mp hlt
          rw [ite_eq_left hlt, Set.indicator_of_mem hm]
        · have hnm : x ∉ Set.Ioo (-u) u := fun hm => hlt (abs_lt.mpr hm)
          rw [ite_eq_right hlt, Set.indicator_of_notMem hnm]
      rw [hset, setIntegral_indicator measurableSet_Ioo]
      have hinter : Set.Icc (-R) R ∩ Set.Ioo (-u) u = Set.Ioo (-u) u := by
        refine Set.inter_eq_right.mpr fun x hx => ⟨by linarith [hx.1, hu.2], by linarith [hx.2, hu.2]⟩
      rw [hinter, setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hinner_u]
    have hRHS_eq : radialMarginal1D f0 sE = 2 * Real.pi * ∫ u in Set.Ioc sE R, u * f0 u := by
      unfold radialMarginal1D
      rw [abs_of_pos hsE]
      congr 1
      have hU : Set.Ioi sE = Set.Ioc sE R ∪ Set.Ioi R := by
        ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro h0; rcases le_or_gt u R with hle | hgt
          · exact Or.inl ⟨h0, hle⟩
          · exact Or.inr hgt
        · rintro (⟨h0, _⟩ | hgt); exact h0; linarith
      have hD : Disjoint (Set.Ioc sE R) (Set.Ioi R) :=
        Set.disjoint_left.mpr fun u h1 h2 => not_lt_of_ge h1.2 h2
      have hzero : ∫ u in Set.Ioi R, u * f0 u = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
          rw [hf0_supp u (le_of_lt hu), mul_zero]
      have hint_Ioc : IntegrableOn (fun u : ℝ => u * f0 u) (Set.Ioc sE R) :=
        (continuous_id.mul hf0_cont).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
      have hint_Ioi : IntegrableOn (fun u : ℝ => u * f0 u) (Set.Ioi R) :=
        (integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun
          (fun u hu => by rw [hf0_supp u (le_of_lt hu), mul_zero]) measurableSet_Ioi
      rw [hU, setIntegral_union hD measurableSet_Ioi hint_Ioc hint_Ioi, hzero, add_zero]
    rw [hRHS_eq]
    have hmul2 : (∫ u in Set.Ioc sE R, 2 * u * f0 u) = 2 * ∫ u in Set.Ioc sE R, u * f0 u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => by ring
    rw [hmul2]; ring

/-- Smoothness, support, parity, normalization, and 2D-slice identity for `radialMarginal1D η0`. -/
private lemma radialMarginal1D_smooth_props (m : ℕ) (L δ0 : ℝ) (η0 : ℝ → ℝ)
    (hL : 0 < L) (hδ0 : 0 < δ0)
    (hη_smooth : ContDiff ℝ (2 * m + 2) (fun v : Vec3 => η0 ‖v‖))
    (hη_nn : ∀ u, 0 ≤ η0 u)
    (hη_supp : ∀ u, u ≤ L ∨ L + δ0 ≤ u → η0 u = 0)
    (hη_int : ∫ v : Vec3, η0 ‖v‖ = 1) :
    ContDiff ℝ (2 * m + 3) (radialMarginal1D η0) ∧
    (∀ s, 0 ≤ radialMarginal1D η0 s) ∧
    (∀ s, L + δ0 ≤ |s| → radialMarginal1D η0 s = 0) ∧
    (∀ s, radialMarginal1D η0 (-s) = radialMarginal1D η0 s) ∧
    (∫ s : ℝ, radialMarginal1D η0 s = 1) ∧
    (∀ x : ℝ, ∫ p : ℝ × ℝ, η0 (Real.sqrt (x ^ 2 + p.1 ^ 2 + p.2 ^ 2)) = radialMarginal1D η0 x) := by
  let ι1 : ℝ →L[ℝ] Vec3 :=
    { toFun := fun s => WithLp.toLp 2 ![s, 0, 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp
      cont := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        (continuous_pi fun i => by
          fin_cases i
          · exact continuous_id
          · exact continuous_const
          · exact continuous_const) }
  have hnorm_ι1 : ∀ s : ℝ, ‖ι1 s‖ = |s| := fun s => by
    rw [EuclideanSpace.norm_eq]
    have h0 : (ι1 s) 0 = s := rfl
    have h1 : (ι1 s) 1 = 0 := rfl
    have h2 : (ι1 s) 2 = 0 := rfl
    simp only [Fin.sum_univ_three, h0, h1, h2, Real.norm_eq_abs, sq_abs, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq_eq_abs s
  have hη_abs_smooth : ContDiff ℝ (2 * m + 2) (fun s : ℝ => η0 |s|) := by
    have heq : (fun s : ℝ => η0 |s|) = (fun v : Vec3 => η0 ‖v‖) ∘ ι1 :=
      funext fun s => by simp [hnorm_ι1]
    rw [heq]
    exact hη_smooth.comp ι1.contDiff
  have hη_cont : Continuous η0 := by
    have hcont_abs : Continuous (fun u => η0 |u|) := hη_abs_smooth.continuous
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : 0 < u
    · refine hcont_abs.continuousAt.congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds hu] with v (hv : 0 < v)
      rw [abs_of_pos hv]
    · have hlt : u < L := by linarith
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt] with v (hv : v < L)
      exact (hη_supp v (Or.inl hv.le)).symm
  have hslice : ∀ x : ℝ,
      ∫ p : ℝ × ℝ, η0 (Real.sqrt (x ^ 2 + p.1 ^ 2 + p.2 ^ 2)) = radialMarginal1D η0 x :=
    fun x => integral_prod_radial_polar η0 hη_cont (L + δ0) (by linarith)
      (fun u hu => hη_supp u (Or.inr hu)) x
  have hnn : ∀ s, 0 ≤ radialMarginal1D η0 s := fun s => by
    unfold radialMarginal1D
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u hu => ?_)
    exact mul_nonneg (le_trans (abs_nonneg s) (le_of_lt hu)) (hη_nn u)
  have hsupp : ∀ s, L + δ0 ≤ |s| → radialMarginal1D η0 s = 0 := fun s hs => by
    unfold radialMarginal1D
    rw [setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
      rw [hη_supp u (Or.inr (le_trans hs (le_of_lt hu))), mul_zero], mul_zero]
  have heven : ∀ s, radialMarginal1D η0 (-s) = radialMarginal1D η0 s := fun s => by
    unfold radialMarginal1D; rw [abs_neg]
  have hint1 : ∫ s : ℝ, radialMarginal1D η0 s = 1 := by
    rw [← hη_int]
    have hmp := volume_preserving_vec3Prod
    rw [← hmp.symm.integral_comp']
    have hrew : (fun p : ℝ × (ℝ × ℝ) => η0 ‖vec3ProdEquiv.symm p‖) =
        fun p => η0 (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) :=
      funext fun p => by rw [norm_vec3ProdEquiv_symm]
    rw [hrew]
    have h_int3 : Integrable (fun p : ℝ × (ℝ × ℝ) => η0 (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) := by
      have hcont3 : Continuous (fun p : ℝ × (ℝ × ℝ) => η0 (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) :=
        hη_cont.comp (Real.continuous_sqrt.comp (by fun_prop))
      refine hcont3.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -(L + δ0)) (b := L + δ0)).prod
          ((isCompact_Icc (a := -(L + δ0)) (b := L + δ0)).prod
            (isCompact_Icc (a := -(L + δ0)) (b := L + δ0)))) ?_
      intro p hp
      rw [Function.mem_support] at hp
      have hlt : Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) < L + δ0 := by
        by_contra hge; push Not at hge; exact hp (hη_supp _ (Or.inr hge))
      have h1 : |p.1| ≤ L + δ0 := by
        calc |p.1| = Real.sqrt (p.1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2])
          _ ≤ L + δ0 := hlt.le
      have h2 : |p.2.1| ≤ L + δ0 := by
        calc |p.2.1| = Real.sqrt (p.2.1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2])
          _ ≤ L + δ0 := hlt.le
      have h3 : |p.2.2| ≤ L + δ0 := by
        calc |p.2.2| = Real.sqrt (p.2.2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1])
          _ ≤ L + δ0 := hlt.le
      exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    congr 1; funext x; exact (hslice x).symm
  have hderiv : ∀ s : ℝ, HasDerivAt (radialMarginal1D η0) (-(2 * Real.pi) * s * η0 |s|) s := by
    intro s
    have hInterval : ∀ x : ℝ, |x| ≤ L + δ0 + 1 →
        radialMarginal1D η0 x = 2 * Real.pi * ∫ u in |x|..(L + δ0 + 1), u * η0 u := by
      intro x hx
      unfold radialMarginal1D
      congr 1
      rw [intervalIntegral.integral_of_le hx]
      have hU : Set.Ioi |x| = Set.Ioc |x| (L + δ0 + 1) ∪ Set.Ioi (L + δ0 + 1) := by
        ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro h0; rcases le_or_gt u (L + δ0 + 1) with hle | hgt
          · exact Or.inl ⟨h0, hle⟩
          · exact Or.inr hgt
        · rintro (⟨h0, _⟩ | hgt); exact h0; linarith
      have hD : Disjoint (Set.Ioc |x| (L + δ0 + 1)) (Set.Ioi (L + δ0 + 1)) :=
        Set.disjoint_left.mpr fun u h1 h2 => not_lt_of_ge h1.2 h2
      have hzero : ∫ u in Set.Ioi (L + δ0 + 1), u * η0 u = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u (hu : L + δ0 + 1 < u) => by
          rw [hη_supp u (Or.inr (by linarith)), mul_zero]
      have hint_Ioc : IntegrableOn (fun u : ℝ => u * η0 u) (Set.Ioc |x| (L + δ0 + 1)) :=
        (continuous_id.mul hη_cont).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
      have hint_Ioi : IntegrableOn (fun u : ℝ => u * η0 u) (Set.Ioi (L + δ0 + 1)) :=
        (integrableOn_zero (μ := volume) (s := Set.Ioi (L + δ0 + 1))).congr_fun
          (fun u (hu : L + δ0 + 1 < u) => by rw [hη_supp u (Or.inr (by linarith)), mul_zero]) measurableSet_Ioi
      rw [hU, setIntegral_union hD measurableSet_Ioi hint_Ioc hint_Ioi, hzero, add_zero]
    by_cases hsmall : |s| < L
    · have hconst : ∀ᶠ x in nhds s, radialMarginal1D η0 x = radialMarginal1D η0 0 := by
        filter_upwards [(isOpen_Ioo (a := -L) (b := L)).mem_nhds (abs_lt.mp hsmall)] with x hx
        have hx_abs : |x| < L := abs_lt.mpr hx
        rw [hInterval x (by linarith), hInterval 0 (by rw [abs_zero]; linarith), abs_zero]
        congr 1
        have hzero : ∫ u in (0 : ℝ)..|x|, u * η0 u = 0 := by
          rw [intervalIntegral.integral_of_le (abs_nonneg x)]
          refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
          rw [hη_supp u (Or.inl (by linarith [hu.2])), mul_zero]
        have hcη : Continuous (fun u : ℝ => u * η0 u) := continuous_id.mul hη_cont
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hcη.intervalIntegrable (μ := volume) 0 |x|)
          (hcη.intervalIntegrable (μ := volume) |x| (L + δ0 + 1))
        linarith
      have h0 := (hasDerivAt_const s (radialMarginal1D η0 0)).congr_of_eventuallyEq hconst
      rw [hη_supp |s| (Or.inl hsmall.le), mul_zero]
      exact h0
    · by_cases hbig : L + δ0 < |s|
      · have hzero_ev : ∀ᶠ x in nhds s, radialMarginal1D η0 x = 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hbig] with x hx
          exact hsupp x (le_of_lt hx)
        have h0 := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hzero_ev
        rw [hη_supp |s| (Or.inr hbig.le), mul_zero]
        exact h0
      · push Not at hsmall hbig
        rcases le_or_gt 0 s with hs_nn | hs_neg
        · have hs_pos : 0 < s := by rw [abs_of_nonneg hs_nn] at hsmall; linarith
          have hs_lt : s < L + δ0 + 1 := by rw [abs_of_nonneg hs_nn] at hbig; linarith
          have heq_ev : ∀ᶠ x in nhds s,
              radialMarginal1D η0 x = 2 * Real.pi * ∫ u in x..(L + δ0 + 1), u * η0 u := by
            filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := L + δ0 + 1)).mem_nhds ⟨hs_pos, hs_lt⟩] with x hx
            rw [hInterval x (by rw [abs_of_pos hx.1]; linarith [hx.2]), abs_of_pos hx.1]
          have hftc := intervalIntegral.integral_hasDerivAt_left
            ((continuous_id.mul hη_cont).intervalIntegrable s (L + δ0 + 1))
            ((continuous_id.mul hη_cont).stronglyMeasurableAtFilter volume (nhds s))
            (continuous_id.mul hη_cont).continuousAt
          have h1 := (hftc.const_mul (2 * Real.pi)).congr_of_eventuallyEq heq_ev
          refine h1.congr_deriv ?_
          dsimp only [Pi.mul_apply, id_eq]
          rw [abs_of_pos hs_pos]; ring
        · have hs_gt : -(L + δ0 + 1) < s := by rw [abs_of_neg hs_neg] at hbig; linarith
          have heq_ev : ∀ᶠ x in nhds s,
              radialMarginal1D η0 x = 2 * Real.pi * ∫ u in (-x)..(L + δ0 + 1), u * η0 u := by
            filter_upwards [(isOpen_Ioo (a := -(L + δ0 + 1)) (b := 0)).mem_nhds ⟨hs_gt, hs_neg⟩] with x hx
            rw [hInterval x (by rw [abs_of_neg hx.2]; linarith [hx.1]), abs_of_neg hx.2]
          have hftc := intervalIntegral.integral_hasDerivAt_left
            ((continuous_id.mul hη_cont).intervalIntegrable (-s) (L + δ0 + 1))
            ((continuous_id.mul hη_cont).stronglyMeasurableAtFilter volume (nhds (-s)))
            (continuous_id.mul hη_cont).continuousAt
          have hchain := (hftc.comp s (hasDerivAt_neg s)).const_mul (2 * Real.pi)
          have h1 := hchain.congr_of_eventuallyEq heq_ev
          refine h1.congr_deriv ?_
          dsimp only [Pi.mul_apply, id_eq]
          rw [abs_of_neg hs_neg]; ring
  have hsmooth : ContDiff ℝ (2 * m + 3) (radialMarginal1D η0) := by
    have hdeg : (2 * m + 3 : WithTop ℕ∞) = ((2 * m + 2 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
    rw [hdeg, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hderiv s).differentiableAt, ?_, ?_⟩
    · intro h
      have hne : ((2 * m : ℕ) : WithTop ℕ∞) ≠ ⊤ := WithTop.coe_ne_top
      exact absurd (by simpa using h) hne
    · have hdeq : deriv (radialMarginal1D η0) = fun s => -(2 * Real.pi) * s * η0 |s| :=
        funext fun s => (hderiv s).deriv
      rw [hdeq]
      exact (contDiff_const.mul contDiff_id).mul hη_abs_smooth
  exact ⟨hsmooth, hnn, hsupp, heven, hint1, hslice⟩

/-- For any vector `v : Vec3`, there exists `R ∈ SO(3)` rotating `(0, 0, ‖v‖)` to `v`. -/
private lemma exists_SO3_mulVec_e2 (v : Vec3) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      WithLp.toLp 2 (R.1.mulVec (WithLp.toLp 2 ![0, 0, ‖v‖]).ofLp) = v := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨1, ?_⟩
    ext i; fin_cases i <;> simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u0 : ℝ := v 0 / ‖v‖
    let u1 : ℝ := v 1 / ‖v‖
    let u2 : ℝ := v 2 / ‖v‖
    have hnorm_sq : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = ‖v‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq v
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h; linarith
    have hu_sq : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1 := by
      dsimp only [u0, u1, u2]; field_simp [hvn.ne']; linarith
    by_cases hs0 : u0 ^ 2 + u1 ^ 2 = 0
    · have hu0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
      have hu1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
      have hv0 : v 0 = 0 := (div_eq_zero_iff.mp hu0).resolve_right hvn.ne'
      have hv1 : v 1 = 0 := (div_eq_zero_iff.mp hu1).resolve_right hvn.ne'
      rcases sq_eq_one_iff.mp (show u2 ^ 2 = 1 by linarith) with hu2_pos | hu2_neg
      · refine ⟨1, ?_⟩
        ext i; fin_cases i
        · simp [hv0]
        · simp [hv1]
        · simp only [OneMemClass.coe_one, Matrix.one_mulVec]
          exact ((div_eq_one_iff_eq hvn.ne').mp hu2_pos).symm
      · let R0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]
        have hR0 : R0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
          rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
          refine ⟨?_, ?_⟩
          · ext i j; fin_cases i <;> fin_cases j <;> simp [R0]
          · simp [R0, Matrix.det_diagonal, Fin.prod_univ_three]
        refine ⟨⟨R0, hR0⟩, ?_⟩
        ext i; fin_cases i
        · simp [R0, Matrix.mulVec_diagonal, hv0]
        · simp [R0, Matrix.mulVec_diagonal, hv1]
        · simp [R0, Matrix.mulVec_diagonal]
          have h := (div_eq_iff hvn.ne').mp hu2_neg; linarith
    · have hs_pos_sq : 0 < u0 ^ 2 + u1 ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hs0)
      let s : ℝ := Real.sqrt (u0 ^ 2 + u1 ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_pos_sq
      have hs_sq : s ^ 2 = u0 ^ 2 + u1 ^ 2 := Real.sq_sqrt hs_pos_sq.le
      let Rmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
        ![u1 / s, u0 * u2 / s, u0],
        ![-u0 / s, u1 * u2 / s, u1],
        ![0, -s, u2]]
      have hR_orth : Rmat * Rmat.transpose = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, Rmat]
        · field_simp [hs_pos.ne']; nlinarith
        · field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination u0 * u1 * hu_sq
        · field_simp [hs_pos.ne']; ring
        · field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination u1 * u0 * hu_sq
        · field_simp [hs_pos.ne']; nlinarith
        · field_simp [hs_pos.ne']; ring
        · field_simp [hs_pos.ne']; ring
        · field_simp [hs_pos.ne']; ring
        · linarith
      have hR_det : Rmat.det = 1 := by
        simp [Rmat, Matrix.det_fin_three]
        field_simp [hs_pos.ne']
        nlinarith
      have hR_mem : Rmat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
        rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
        exact ⟨hR_orth, hR_det⟩
      refine ⟨⟨Rmat, hR_mem⟩, ?_⟩
      ext i; fin_cases i <;>
        simp [Rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · dsimp only [u0]; field_simp [hvn.ne']
      · dsimp only [u1]; field_simp [hvn.ne']
      · dsimp only [u2]; field_simp [hvn.ne']

/-- Characteristic function of the uniform `SO(3)` orbit of `c` equals `sincJ0 (‖k‖ * ‖c‖)`. -/
private lemma haarSO3_charFun_eq_sincJ0 (k c : Vec3) :
    (∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      Complex.exp (Complex.I * (inner ℝ k (WithLp.toLp 2 (R.1.mulVec c.ofLp)) : ℂ))
      ∂(haarSO 3)) = (sincJ0 (‖k‖ * ‖c‖) : ℂ) := by
  let cr : Vec3 → Matrix (Fin 3) (Fin 3) ℝ := fun v =>
    Matrix.of ![![0, -(v 2), v 1], ![v 2, 0, -(v 0)], ![-(v 1), v 0, 0]]
  have hcr_inner : ∀ u v : Vec3, skewInner (cr u) (cr v) = inner ℝ u v := fun u v => by
    unfold skewInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, cr,
      Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp; ring
  have hcr_e2 : ∀ a : ℝ, cr (WithLp.toLp 2 ![0, 0, a]) = blockSkew 1 (fun _ => a) := fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cr, blockSkew]
  have hcr_conj : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Vec3),
      R.1 * cr u * R.1.transpose = cr (WithLp.toLp 2 (R.1.mulVec u.ofLp)) := by
    intro R u
    have hdet : R.1.det = 1 := R.2.2
    have horth : R.1.transpose * R.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using R.2.1.1
    have hadj : R.1.adjugate = R.1.transpose := by
      calc R.1.adjugate = (R.1.transpose * R.1) * R.1.adjugate := by rw [horth, Matrix.one_mul]
        _ = R.1.transpose * (R.1 * R.1.adjugate) := by rw [Matrix.mul_assoc]
        _ = R.1.transpose := by rw [Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
    have hcof : ∀ a b : Fin 3, R.1.adjugate a b = R.1 b a := fun a b => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hadj a) b
    have h20 : R.1 2 0 = R.1 0 1 * R.1 1 2 - R.1 0 2 * R.1 1 1 := by
      have h := hcof 0 2; simp only [Matrix.adjugate_apply, Matrix.det_fin_three,
        Matrix.updateRow_apply, Pi.single_apply, Fin.isValue] at h; norm_num at h; linarith
    have h21 : R.1 2 1 = -(R.1 0 0 * R.1 1 2 - R.1 0 2 * R.1 1 0) := by
      have h := hcof 1 2; simp only [Matrix.adjugate_apply, Matrix.det_fin_three,
        Matrix.updateRow_apply, Pi.single_apply, Fin.isValue] at h; norm_num at h; linarith
    have h22 : R.1 2 2 = R.1 0 0 * R.1 1 1 - R.1 0 1 * R.1 1 0 := by
      have h := hcof 2 2; simp only [Matrix.adjugate_apply, Matrix.det_fin_three,
        Matrix.updateRow_apply, Pi.single_apply, Fin.isValue] at h; norm_num at h; linarith
    have h10 : R.1 1 0 = -(R.1 0 1 * R.1 2 2 - R.1 0 2 * R.1 2 1) := by
      have h := hcof 0 1; simp only [Matrix.adjugate_apply, Matrix.det_fin_three,
        Matrix.updateRow_apply, Pi.single_apply, Fin.isValue] at h; norm_num at h; linarith
    have h11 : R.1 1 1 = R.1 0 0 * R.1 2 2 - R.1 0 2 * R.1 2 0 := by
      have h := hcof 1 1; simp only [Matrix.adjugate_apply, Matrix.det_fin_three,
        Matrix.updateRow_apply, Pi.single_apply, Fin.isValue] at h; norm_num at h; linarith
    have h12 : R.1 1 2 = -(R.1 0 0 * R.1 2 1 - R.1 0 1 * R.1 2 0) := by
      have h := hcof 2 1; simp only [Matrix.adjugate_apply, Matrix.det_fin_three,
        Matrix.updateRow_apply, Pi.single_apply, Fin.isValue] at h; norm_num at h; linarith
    have h00 : R.1 0 0 = R.1 1 1 * R.1 2 2 - R.1 1 2 * R.1 2 1 := by
      have h := hcof 0 0; simp only [Matrix.adjugate_apply, Matrix.det_fin_three,
        Matrix.updateRow_apply, Pi.single_apply, Fin.isValue] at h; norm_num at h; linarith
    have h01 : R.1 0 1 = -(R.1 1 0 * R.1 2 2 - R.1 1 2 * R.1 2 0) := by
      have h := hcof 1 0; simp only [Matrix.adjugate_apply, Matrix.det_fin_three,
        Matrix.updateRow_apply, Pi.single_apply, Fin.isValue] at h; norm_num at h; linarith
    have h02 : R.1 0 2 = R.1 1 0 * R.1 2 1 - R.1 1 1 * R.1 2 0 := by
      have h := hcof 2 0; simp only [Matrix.adjugate_apply, Matrix.det_fin_three,
        Matrix.updateRow_apply, Pi.single_apply, Fin.isValue] at h; norm_num at h; linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, cr, Matrix.mulVec, dotProduct]
    · ring
    · linear_combination (u 0) * h20 + (u 1) * h21 + (u 2) * h22
    · linear_combination -(u 0) * h10 - (u 1) * h11 - (u 2) * h12
    · linear_combination -(u 0) * h20 - (u 1) * h21 - (u 2) * h22
    · ring
    · linear_combination (u 0) * h00 + (u 1) * h01 + (u 2) * h02
    · linear_combination (u 0) * h10 + (u 1) * h11 + (u 2) * h12
    · linear_combination -(u 0) * h00 - (u 1) * h01 - (u 2) * h02
    · ring
  have hex_S : ∀ v : Vec3, ∃ S : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      S.1 * blockSkew 1 (fun _ => ‖v‖) * S.1.transpose = cr v := by
    intro v
    rcases exists_SO3_mulVec_e2 v with ⟨R, hR⟩
    exact ⟨R, by rw [← hcr_e2 ‖v‖, hcr_conj, hR]⟩
  have _ : (haarSO 3).IsHaarMeasure := by unfold haarSO; infer_instance
  have hRight : (haarSO 3).IsMulRightInvariant := by
    refine ⟨fun g => ?_⟩
    let μ' := (haarSO 3).map (· * g)
    have hcr : Continuous (fun x : Matrix.specialOrthogonalGroup (Fin 3) ℝ => x * g) :=
      continuous_id.mul continuous_const
    have _ : IsProbabilityMeasure μ' :=
      ⟨by rw [Measure.map_apply hcr.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have _ : μ'.IsMulLeftInvariant := ⟨fun a => by
      have hcl : Continuous (fun x : Matrix.specialOrthogonalGroup (Fin 3) ℝ => a * x) :=
        continuous_const.mul continuous_id
      simp only [μ']
      rw [Measure.map_map hcl.measurable hcr.measurable]
      have hcomp : (a * ·) ∘ (· * g) = (· * g) ∘ (a * ·) := funext fun x => (mul_assoc a x g).symm
      rw [hcomp, ← Measure.map_map hcr.measurable hcl.measurable,
        MeasureTheory.map_mul_left_eq_self (haarSO 3) a]⟩
    have _ : μ'.IsOpenPosMeasure := ⟨fun U hU hne => by
      simp only [μ']
      rw [Measure.map_apply hcr.measurable hU.measurableSet]
      exact ne_of_gt ((hU.preimage hcr).measure_pos (haarSO 3)
        (by rcases hne with ⟨x, hx⟩; exact ⟨x * g⁻¹, by simpa using hx⟩))⟩
    have _ : μ'.IsHaarMeasure := {}
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ' (haarSO 3)
  rcases hex_S k with ⟨Sk, hSk⟩
  rcases hex_S c with ⟨Sc, hSc⟩
  have hrew : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      inner ℝ k (WithLp.toLp 2 (R.1.mulVec c.ofLp)) =
        skewInner ((Sk⁻¹ * R * Sc).1 * blockSkew 1 (fun _ => ‖c‖) * (Sk⁻¹ * R * Sc).1.transpose)
          (blockSkew 1 (fun _ => ‖k‖)) := by
    intro R
    rw [← hcr_inner, ← hcr_conj R c, ← hSk, ← hSc]
    have hsk_conj : ∀ (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (A B : Matrix (Fin 3) (Fin 3) ℝ),
        skewInner (Q.1 * A * Q.1.transpose) (Q.1 * B * Q.1.transpose) = skewInner A B := by
      intro Q A B
      have hQQ : Q.1.transpose * Q.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Q.2.1.1
      unfold skewInner
      congr 1
      calc Matrix.trace ((Q.1 * A * Q.1.transpose) * (Q.1 * B * Q.1.transpose))
          = Matrix.trace ((Q.1 * A * (Q.1.transpose * Q.1) * B) * Q.1.transpose) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Q.1.transpose * (Q.1 * A * (Q.1.transpose * Q.1) * B)) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (A * B) := by
              rw [hQQ, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
    have hsymm : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, skewInner A B = skewInner B A := fun A B => by
      unfold skewInner; rw [Matrix.trace_mul_comm]
    rw [hsymm]
    have h1 := hsk_conj Sk⁻¹
      (R.1 * (Sc.1 * blockSkew 1 (fun _ => ‖c‖) * Sc.1.transpose) * R.1.transpose)
      (Sk.1 * blockSkew 1 (fun _ => ‖k‖) * Sk.1.transpose)
    rw [← h1]
    have hSk_inv : Sk⁻¹.1 = Sk.1.transpose := rfl
    have hSk_orth : Sk.1.transpose * Sk.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Sk.2.1.1
    have hB2 : Sk⁻¹.1 * (Sk.1 * blockSkew 1 (fun _ => ‖k‖) * Sk.1.transpose) * Sk⁻¹.1.transpose =
        blockSkew 1 (fun _ => ‖k‖) := by
      rw [hSk_inv, Matrix.transpose_transpose]
      calc Sk.1.transpose * (Sk.1 * blockSkew 1 (fun _ => ‖k‖) * Sk.1.transpose) * Sk.1
          = (Sk.1.transpose * Sk.1) * blockSkew 1 (fun _ => ‖k‖) * (Sk.1.transpose * Sk.1) := by
              simp only [Matrix.mul_assoc]
        _ = blockSkew 1 (fun _ => ‖k‖) := by rw [hSk_orth, Matrix.one_mul, Matrix.mul_one]
    rw [hB2]
    congr 1
    simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  simp_rw [hrew]
  have h1 : (∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      Complex.exp (Complex.I *
        (skewInner ((Sk⁻¹ * R * Sc).1 * blockSkew 1 (fun _ => ‖c‖) * (Sk⁻¹ * R * Sc).1.transpose)
          (blockSkew 1 (fun _ => ‖k‖)) : ℂ)) ∂(haarSO 3)) =
      ∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        Complex.exp (Complex.I * (1 : ℂ) *
          (skewInner (R.1 * blockSkew 1 (fun _ => Real.sqrt (‖c‖ ^ 2)) * R.1.transpose)
            (blockSkew 1 (fun _ => Real.sqrt (‖k‖ ^ 2))) : ℂ)) ∂(haarSO 3) := by
    have hmul_r := integral_mul_right_eq_self (μ := haarSO 3)
      (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
        Complex.exp (Complex.I *
          (skewInner ((Sk⁻¹ * R).1 * blockSkew 1 (fun _ => ‖c‖) * (Sk⁻¹ * R).1.transpose)
            (blockSkew 1 (fun _ => ‖k‖)) : ℂ))) Sc
    have hmul_l := integral_mul_left_eq_self (μ := haarSO 3)
      (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
        Complex.exp (Complex.I *
          (skewInner (R.1 * blockSkew 1 (fun _ => ‖c‖) * R.1.transpose)
            (blockSkew 1 (fun _ => ‖k‖)) : ℂ))) Sk⁻¹
    have hassoc : (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
        Complex.exp (Complex.I *
          (skewInner ((Sk⁻¹ * R * Sc).1 * blockSkew 1 (fun _ => ‖c‖) * (Sk⁻¹ * R * Sc).1.transpose)
            (blockSkew 1 (fun _ => ‖k‖)) : ℂ))) =
        fun R => Complex.exp (Complex.I *
          (skewInner ((Sk⁻¹ * (R * Sc)).1 * blockSkew 1 (fun _ => ‖c‖) * (Sk⁻¹ * (R * Sc)).1.transpose)
            (blockSkew 1 (fun _ => ‖k‖)) : ℂ)) := by
      funext R; rw [mul_assoc Sk⁻¹ R Sc]
    rw [hassoc, hmul_r, hmul_l]
    congr 1; funext R
    simp only [Real.sqrt_sq (norm_nonneg c), Real.sqrt_sq (norm_nonneg k), mul_one]
  rw [h1]
  have hp2 := part2_orbital_integral 1 (fun _ => ‖c‖ ^ 2) (fun _ => ‖k‖ ^ 2) 1
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hp2' : (∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      Complex.exp (Complex.I * (1 : ℂ) *
        (skewInner (R.1 * blockSkew 1 (fun _ => Real.sqrt (‖c‖ ^ 2)) * R.1.transpose)
          (blockSkew 1 (fun _ => Real.sqrt (‖k‖ ^ 2))) : ℂ)) ∂(haarSO 3)) =
      (harishChandraH 1 (fun _ => ‖c‖ ^ 2) (fun _ => ‖k‖ ^ 2) 1 : ℂ) := by
    simpa using hp2
  rw [hp2']
  congr 1
  have h1det := (part1_det_identity 1 (fun _ => ‖c‖ ^ 2) (fun _ => ‖k‖ ^ 2) 1 le_rfl
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).2
    (fun a b _ => Subsingleton.elim a b) (fun a b _ => Subsingleton.elim a b) one_ne_zero
  rw [h1det]
  have hV1 : ∀ x : Fin 1 → ℝ, vandermondeProd 1 x = 1 := fun x => by
    unfold vandermondeProd
    rw [Fin.prod_univ_one]
    apply Finset.prod_eq_one; intro j hj
    have hlt := (Finset.mem_filter.mp hj).2
    exact absurd (Subsingleton.elim 0 j ▸ hlt) (lt_irrefl _)
  rw [hV1, hV1, Matrix.det_fin_one, Fin.prod_univ_one]
  simp only [Matrix.of_apply, one_mul, Fin.val_zero, pow_zero, Nat.mul_zero, zero_add,
    Nat.factorial_one, Nat.cast_one, div_one, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), mul_comm ‖c‖ ‖k‖]

end Part2RadialAndSphere

/-! ## Part 3: Convolution, Fourier Inversion, Recoil Moments, and Theorem 5 -/

section Part3AlmostCoincidentHalos

attribute [local instance] haarSO_isProbabilityMeasure haarSO_isMulLeftInvariant

private lemma haarSO3_isMulRightInvariant : (haarSO 3).IsMulRightInvariant := by
  have _ : (haarSO 3).IsHaarMeasure := by unfold haarSO; infer_instance
  refine ⟨fun g => ?_⟩
  let μ' := (haarSO 3).map (· * g)
  have hcr : Continuous (fun x : Matrix.specialOrthogonalGroup (Fin 3) ℝ => x * g) :=
    continuous_id.mul continuous_const
  have _ : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply hcr.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : μ'.IsMulLeftInvariant := ⟨fun a => by
    have hcl : Continuous (fun x : Matrix.specialOrthogonalGroup (Fin 3) ℝ => a * x) :=
      continuous_const.mul continuous_id
    simp only [μ']
    rw [Measure.map_map hcl.measurable hcr.measurable]
    have hcomp : (a * ·) ∘ (· * g) = (· * g) ∘ (a * ·) := funext fun x => (mul_assoc a x g).symm
    rw [hcomp, ← Measure.map_map hcr.measurable hcl.measurable,
      MeasureTheory.map_mul_left_eq_self (haarSO 3) a]⟩
  have _ : μ'.IsOpenPosMeasure := ⟨fun U hU hne => by
    simp only [μ']
    rw [Measure.map_apply hcr.measurable hU.measurableSet]
    exact ne_of_gt ((hU.preimage hcr).measure_pos (haarSO 3)
      (by rcases hne with ⟨x, hx⟩; exact ⟨x * g⁻¹, by simpa using hx⟩))⟩
  have _ : μ'.IsHaarMeasure := {}
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ' (haarSO 3)

private lemma continuous_so3_act_vec (v : Vec3) :
    Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
      WithLp.toLp 2 (R.1.mulVec v.ofLp)) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i => by
      change Continuous fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
        ∑ j : Fin 3, R.1 i j * v.ofLp j
      exact continuous_finsetSum _ fun j _ =>
        Continuous.mul (f := fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ => R.1 i j) (g := fun _ => v.ofLp j)
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)) continuous_const)

/-- Uniform probability measure on the 3D sphere of radius `|ρ|`. -/
private noncomputable def sphereMeasure (ρ : ℝ) : Measure Vec3 :=
  (haarSO 3).map (fun R => WithLp.toLp 2 (R.1.mulVec (WithLp.toLp 2 ![0, 0, ρ]).ofLp))

private lemma sphereMeasure_isProbabilityMeasure (ρ : ℝ) :
    IsProbabilityMeasure (sphereMeasure ρ) := by
  unfold sphereMeasure
  have hc := continuous_so3_act_vec (WithLp.toLp 2 ![0, 0, ρ])
  exact ⟨by rw [Measure.map_apply hc.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma sphereMeasure_so3_invariant (ρ : ℝ) (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (sphereMeasure ρ).map (fun z : Vec3 => WithLp.toLp 2 (Q.1.mulVec z.ofLp)) = sphereMeasure ρ := by
  unfold sphereMeasure
  have hc1 : Continuous (fun z : Vec3 => WithLp.toLp 2 (Q.1.mulVec z.ofLp)) :=
    (so3LinearIsometryEquiv Q).continuous
  have hc2 := continuous_so3_act_vec (WithLp.toLp 2 ![0, 0, ρ])
  rw [Measure.map_map hc1.measurable hc2.measurable]
  have hcomp : (fun z : Vec3 => WithLp.toLp 2 (Q.1.mulVec z.ofLp)) ∘
      (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
        WithLp.toLp 2 (R.1.mulVec (WithLp.toLp 2 ![0, 0, ρ]).ofLp)) =
      (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
        WithLp.toLp 2 (R.1.mulVec (WithLp.toLp 2 ![0, 0, ρ]).ofLp)) ∘ (Q * ·) := by
    funext R
    ext i
    simp [Matrix.mulVec_mulVec]
  have hmul_l : Continuous (fun x : Matrix.specialOrthogonalGroup (Fin 3) ℝ => Q * x) :=
    continuous_const.mul continuous_id
  rw [hcomp, ← Measure.map_map hc2.measurable hmul_l.measurable,
    MeasureTheory.map_mul_left_eq_self (haarSO 3) Q]

private lemma sphereMeasure_support (ρ : ℝ) (hρ : 0 ≤ ρ) :
    sphereMeasure ρ (Metric.closedBall (0 : Vec3) ρ)ᶜ = 0 := by
  unfold sphereMeasure
  have hc := continuous_so3_act_vec (WithLp.toLp 2 ![0, 0, ρ])
  rw [Measure.map_apply hc.measurable Metric.isClosed_closedBall.measurableSet.compl]
  have hempty : (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
      WithLp.toLp 2 (R.1.mulVec (WithLp.toLp 2 ![0, 0, ρ]).ofLp)) ⁻¹'
      (Metric.closedBall (0 : Vec3) ρ)ᶜ = ∅ := by
    ext R
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_not]
    have hnorm : ‖WithLp.toLp 2 (R.1.mulVec (WithLp.toLp 2 ![0, 0, ρ]).ofLp)‖ =
        ‖WithLp.toLp 2 (![0, 0, ρ] : Fin 3 → ℝ)‖ := (so3LinearIsometryEquiv R).norm_map _
    rw [hnorm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, Real.sqrt_sq hρ]
  rw [hempty, measure_empty]

private lemma sphereMeasure_eq_map_neg_orbit (a : Vec3) :
    sphereMeasure ‖a‖ =
      (haarSO 3).map (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
        -WithLp.toLp 2 (R.1.mulVec a.ofLp)) := by
  have _ : (haarSO 3).IsMulRightInvariant := haarSO3_isMulRightInvariant
  rcases exists_SO3_mulVec_e2 (-a) with ⟨S, hS⟩
  rw [norm_neg] at hS
  have hc1 := continuous_so3_act_vec (WithLp.toLp 2 ![0, 0, ‖a‖])
  have hc2 : Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
      -WithLp.toLp 2 (R.1.mulVec a.ofLp)) := (continuous_so3_act_vec a).neg
  have hcomp : (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
      WithLp.toLp 2 (R.1.mulVec (WithLp.toLp 2 ![0, 0, ‖a‖]).ofLp)) ∘ (· * S) =
      (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
        -WithLp.toLp 2 (R.1.mulVec a.ofLp)) := by
    funext R
    dsimp only [Function.comp_apply]
    have h1 : WithLp.toLp 2 ((R * S).1.mulVec (WithLp.toLp 2 ![0, 0, ‖a‖]).ofLp) =
        WithLp.toLp 2 (R.1.mulVec (-a).ofLp) := by
      rw [← hS]
      ext i; simp [Matrix.mulVec_mulVec]
    rw [h1]
    ext i; simp [Matrix.mulVec_neg]
  have hmul_r : Continuous (fun x : Matrix.specialOrthogonalGroup (Fin 3) ℝ => x * S) :=
    continuous_id.mul continuous_const
  unfold sphereMeasure
  conv_lhs =>
    rw [← MeasureTheory.map_mul_right_eq_self (haarSO 3) S,
      Measure.map_map hc1.measurable hmul_r.measurable, hcomp]

private lemma sphereMeasure_charFun (ρ : ℝ) (hρ : 0 ≤ ρ) (k : Vec3) :
    (∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂(sphereMeasure ρ)) =
      (sincJ0 (‖k‖ * ρ) : ℂ) := by
  unfold sphereMeasure
  have hc := continuous_so3_act_vec (WithLp.toLp 2 ![0, 0, ρ])
  have hmeas : AEStronglyMeasurable
      (fun z : Vec3 => Complex.exp (Complex.I * (inner ℝ k z : ℂ)))
      ((haarSO 3).map (fun R => WithLp.toLp 2 (R.1.mulVec (WithLp.toLp 2 ![0, 0, ρ]).ofLp))) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable
  rw [integral_map hc.measurable.aemeasurable hmeas, haarSO3_charFun_eq_sincJ0]
  have hnorm : ‖(WithLp.toLp 2 ![0, 0, ρ] : Vec3)‖ = ρ := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, Real.sqrt_sq hρ]
  rw [hnorm]

/-- Convolution of two measures on `Vec3`. -/
private noncomputable def convMeasure (μ ν : Measure Vec3) : Measure Vec3 :=
  (μ.prod ν).map (fun p : Vec3 × Vec3 => p.1 + p.2)

private lemma convMeasure_isProbabilityMeasure (μ ν : Measure Vec3)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (convMeasure μ ν) := by
  unfold convMeasure
  exact ⟨by
    rw [Measure.map_apply continuous_add.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

private lemma convMeasure_so3_invariant (μ ν : Measure Vec3)
    [SFinite μ] [SFinite ν]
    (hμ : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      μ.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = μ)
    (hν : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ν.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = ν)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (convMeasure μ ν).map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = convMeasure μ ν := by
  unfold convMeasure
  let fR : Vec3 → Vec3 := fun z => WithLp.toLp 2 (R.1.mulVec z.ofLp)
  have hfR : Continuous fR := (so3LinearIsometryEquiv R).continuous
  rw [Measure.map_map hfR.measurable continuous_add.measurable]
  have hcomp : fR ∘ (fun p : Vec3 × Vec3 => p.1 + p.2) =
      (fun p : Vec3 × Vec3 => p.1 + p.2) ∘ (Prod.map fR fR) := by
    funext ⟨x, y⟩
    exact (so3LinearIsometryEquiv R).map_add x y
  rw [hcomp, ← Measure.map_map continuous_add.measurable (hfR.prodMap hfR).measurable,
    ← Measure.map_prod_map μ ν hfR.measurable hfR.measurable, hμ R, hν R]

private lemma convMeasure_support (μ ν : Measure Vec3) [SFinite μ] [SFinite ν]
    {R1 R2 : ℝ}
    (hμ : μ (Metric.closedBall (0 : Vec3) R1)ᶜ = 0)
    (hν : ν (Metric.closedBall (0 : Vec3) R2)ᶜ = 0) :
    convMeasure μ ν (Metric.closedBall (0 : Vec3) (R1 + R2))ᶜ = 0 := by
  unfold convMeasure
  rw [Measure.map_apply continuous_add.measurable Metric.isClosed_closedBall.measurableSet.compl]
  have hsub : (fun p : Vec3 × Vec3 => p.1 + p.2) ⁻¹' (Metric.closedBall (0 : Vec3) (R1 + R2))ᶜ ⊆
      ((Metric.closedBall (0 : Vec3) R1)ᶜ ×ˢ Set.univ) ∪
      (Set.univ ×ˢ (Metric.closedBall (0 : Vec3) R2)ᶜ) := by
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hxy
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, Set.mem_univ, and_true, true_and, not_or, not_not] at hnot
    exact hxy (le_trans (norm_add_le x y) (add_le_add hnot.1 hnot.2))
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, hμ, zero_mul]
  · rw [Measure.prod_prod, hν, mul_zero]

private lemma convMeasure_charFun (μ ν : Measure Vec3)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : Vec3) :
    (∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂(convMeasure μ ν)) =
      (∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂μ) *
      (∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂ν) := by
  unfold convMeasure
  have hcont : Continuous (fun z : Vec3 => Complex.exp (Complex.I * (inner ℝ k z : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  rw [integral_map continuous_add.measurable.aemeasurable hcont.aestronglyMeasurable]
  have hsplit : ∀ p : Vec3 × Vec3,
      Complex.exp (Complex.I * (inner ℝ k (p.1 + p.2) : ℂ)) =
        Complex.exp (Complex.I * (inner ℝ k p.1 : ℂ)) *
        Complex.exp (Complex.I * (inner ℝ k p.2 : ℂ)) := by
    intro ⟨x, y⟩
    rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  simp_rw [hsplit]
  exact integral_prod_mul
    (fun x : Vec3 => Complex.exp (Complex.I * (inner ℝ k x : ℂ)))
    (fun y : Vec3 => Complex.exp (Complex.I * (inner ℝ k y : ℂ)))

private lemma convMeasure_assoc (μ ν τ : Measure Vec3)
    [SFinite μ] [SFinite ν] [SFinite τ] :
    convMeasure (convMeasure μ ν) τ = convMeasure μ (convMeasure ν τ) := by
  unfold convMeasure
  have h1 : ((μ.prod ν).map (fun p : Vec3 × Vec3 => p.1 + p.2)).prod τ =
      ((μ.prod ν).prod τ).map (Prod.map (fun p : Vec3 × Vec3 => p.1 + p.2) id) := by
    simpa [Measure.map_id] using
      Measure.map_prod_map (μ.prod ν) τ continuous_add.measurable measurable_id
  have h2 : μ.prod ((ν.prod τ).map (fun p : Vec3 × Vec3 => p.1 + p.2)) =
      (μ.prod (ν.prod τ)).map (Prod.map id (fun p : Vec3 × Vec3 => p.1 + p.2)) := by
    simpa [Measure.map_id] using
      Measure.map_prod_map μ (ν.prod τ) measurable_id continuous_add.measurable
  rw [h1, h2, Measure.map_map continuous_add.measurable (continuous_add.prodMap continuous_id).measurable,
    Measure.map_map continuous_add.measurable (continuous_id.prodMap continuous_add).measurable,
    ← Measure.prodAssoc_prod (μ := μ) (ν := ν) (τ := τ),
    Measure.map_map ((continuous_add.comp (continuous_id.prodMap continuous_add)).measurable)
      (MeasurableEquiv.prodAssoc).measurable]
  congr 1
  funext ⟨⟨x, y⟩, z⟩
  exact add_assoc x y z

private lemma convMeasure_comm (μ ν : Measure Vec3) [SFinite μ] [SFinite ν] :
    convMeasure μ ν = convMeasure ν μ := by
  unfold convMeasure
  rw [← Measure.prod_swap (μ := ν) (ν := μ),
    Measure.map_map continuous_add.measurable continuous_swap.measurable]
  congr 1
  funext ⟨x, y⟩
  exact add_comm y x

/-- Recoil integral of `convMeasure ν η_meas` for any `SO(3)`-invariant compactly supported
probability measure `ν` and smooth radial probability density `η0`. -/
private lemma recoilSpectrum_conv_eq (m : ℕ) (L δ0 Rν : ℝ) (η0 : ℝ → ℝ)
    (hL : 0 < L) (hδ0 : 0 < δ0) (hRν : 0 ≤ Rν)
    (hη_smooth : ContDiff ℝ (2 * m + 2) (fun v : Vec3 => η0 ‖v‖))
    (hη_nn : ∀ u, 0 ≤ η0 u)
    (hη_supp : ∀ u, u ≤ L ∨ L + δ0 ≤ u → η0 u = 0)
    (hη_int : ∫ v : Vec3, η0 ‖v‖ = 1)
    (ν : Measure Vec3) [IsProbabilityMeasure ν]
    (hν_so3 : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ν.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = ν)
    (hν_supp : ν (Metric.closedBall (0 : Vec3) Rν)ᶜ = 0)
    (E : ℝ) (hE : 0 < E) :
    (∫ w : Vec3, recoilKernel E (‖w‖ ^ 2)
      ∂(convMeasure ν (volume.withDensity fun v : Vec3 => ENNReal.ofReal (η0 ‖v‖)))) =
      2 * ∫ z : Vec3, radialMarginal1D η0 (Real.sqrt E - z 0) ∂ν := by
  let η_meas : Measure Vec3 := volume.withDensity fun v : Vec3 => ENNReal.ofReal (η0 ‖v‖)
  have hη_cont3 : Continuous (fun v : Vec3 => η0 ‖v‖) := hη_smooth.continuous
  have hη_int_vol : Integrable (fun v : Vec3 => η0 ‖v‖) := by
    have hball : volume (Metric.closedBall (0 : Vec3) (L + δ0)) ≠ ⊤ :=
      (isCompact_closedBall (0 : Vec3) (L + δ0)).measure_lt_top.ne
    have hrc : ContinuousOn (fun v : Vec3 => η0 ‖v‖) (Metric.closedBall (0 : Vec3) (L + δ0)) :=
      hη_cont3.continuousOn
    rcases (isCompact_closedBall (0 : Vec3) (L + δ0)).exists_bound_of_continuousOn hrc with ⟨M, hM⟩
    refine ((integrableOn_const (C := M) (hs := hball)).integrable_indicator Metric.isClosed_closedBall.measurableSet).mono'
      hη_cont3.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ Metric.closedBall (0 : Vec3) (L + δ0)
    · rw [Set.indicator_of_mem hv]; exact hM v hv
    · rw [Set.indicator_of_notMem hv]
      have hge : L + δ0 ≤ ‖v‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hv; exact hv.le
      rw [hη_supp _ (Or.inr hge), norm_zero]
  have hη_prob : IsProbabilityMeasure η_meas := by
    refine ⟨?_⟩
    simp only [η_meas]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hη_int_vol (Filter.Eventually.of_forall fun v => hη_nn ‖v‖),
      hη_int, ENNReal.ofReal_one]
  -- Bound on η0
  rcases (isCompact_closedBall (0 : Vec3) (L + δ0)).exists_bound_of_continuousOn hη_cont3.continuousOn with
    ⟨Mη, hMη⟩
  have hη_bd : ∀ v : Vec3, ‖η0 ‖v‖‖ ≤ max Mη 0 := fun v => by
    by_cases hv : v ∈ Metric.closedBall (0 : Vec3) (L + δ0)
    · exact le_trans (hMη v hv) (le_max_left _ _)
    · have hge : L + δ0 ≤ ‖v‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hv; exact hv.le
      rw [hη_supp _ (Or.inr hge), norm_zero]; exact le_max_right _ _
  -- Define smoothed radial density f w = ∫ z, η0 ‖w - z‖ ∂ν
  let f : Vec3 → ℝ := fun w => ∫ z : Vec3, η0 ‖w - z‖ ∂ν
  let f0 : ℝ → ℝ := fun u => f (WithLp.toLp 2 ![0, 0, u])
  have hf_cont : Continuous f := by
    refine continuous_of_dominated (bound := fun _ : Vec3 => max Mη 0) ?_ ?_ (integrable_const _) ?_
    · intro w
      exact (hη_cont3.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · intro w; exact Filter.Eventually.of_forall fun z => hη_bd (w - z)
    · exact Filter.Eventually.of_forall fun z =>
        hη_cont3.comp (continuous_id.sub continuous_const)
  have hf0_cont : Continuous f0 :=
    hf_cont.comp ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id]))
  have hf_rot : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (w : Vec3),
      f (WithLp.toLp 2 (R.1.mulVec w.ofLp)) = f w := by
    intro R w
    dsimp only [f]
    have hmap := hν_so3 R
    conv_lhs => rw [← hmap]
    have hcR : Continuous (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) :=
      (so3LinearIsometryEquiv R).continuous
    have hmeas_w : AEStronglyMeasurable
        (fun z : Vec3 => η0 ‖WithLp.toLp 2 (R.1.mulVec w.ofLp) - z‖)
        (ν.map fun z => WithLp.toLp 2 (R.1.mulVec z.ofLp)) :=
      (hη_cont3.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    rw [integral_map hcR.measurable.aemeasurable hmeas_w]
    congr 1; funext z
    have hnorm : ‖WithLp.toLp 2 (R.1.mulVec w.ofLp) - WithLp.toLp 2 (R.1.mulVec z.ofLp)‖ = ‖w - z‖ := by
      have := (so3LinearIsometryEquiv R).norm_map (w - z)
      rw [(so3LinearIsometryEquiv R).map_sub] at this
      exact this
    rw [hnorm]
  have hf_rad : ∀ w : Vec3, f w = f0 ‖w‖ := by
    intro w
    rcases exists_SO3_mulVec_e2 w with ⟨R, hR⟩
    conv_lhs => rw [← hR]
    rw [hf_rot R]
  have hf_supp_vec : ∀ w : Vec3, L + δ0 + Rν ≤ ‖w‖ → f w = 0 := by
    intro w hw
    dsimp only [f]
    refine integral_eq_zero_of_ae ?_
    have hae : ∀ᵐ z ∂ν, z ∈ Metric.closedBall (0 : Vec3) Rν := by
      rw [ae_iff]; convert hν_supp using 1
    filter_upwards [hae] with z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    have hge : L + δ0 ≤ ‖w - z‖ := by
      have := norm_sub_norm_le w z
      linarith
    exact hη_supp _ (Or.inr hge)
  have hf0_supp : ∀ u : ℝ, L + δ0 + Rν + 1 ≤ u → f0 u = 0 := by
    intro u hu
    apply hf_supp_vec
    have hu_nn : 0 ≤ u := by linarith
    have hnorm : ‖(WithLp.toLp 2 ![0, 0, u] : Vec3)‖ = u := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, Real.sqrt_sq hu_nn]
    rw [hnorm]; linarith
  -- Step 1: Identify the convolution integral with ∫ w, recoilKernel E ‖w‖^2 * f w ∂volume
  have hk_meas : Measurable (fun w : Vec3 => recoilKernel E (‖w‖ ^ 2)) := by
    unfold recoilKernel
    have hset : MeasurableSet {w : Vec3 | 0 < ‖w‖ ^ 2 ∧ 0 < E ∧ E ≤ ‖w‖ ^ 2} :=
      (measurableSet_lt measurable_const (continuous_norm.pow 2).measurable).inter
        ((MeasurableSet.const _).inter (measurableSet_le measurable_const (continuous_norm.pow 2).measurable))
    exact Measurable.ite hset
      (Real.continuous_sqrt.measurable.comp (continuous_norm.pow 2).measurable).inv measurable_const
  have hk_bd : ∀ w : Vec3, ‖recoilKernel E (‖w‖ ^ 2)‖ ≤ (Real.sqrt E)⁻¹ := fun w => by
    rw [Real.norm_eq_abs]; unfold recoilKernel
    split_ifs with h
    · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_anti₀ (Real.sqrt_pos.mpr hE) (Real.sqrt_le_sqrt h.2.2)
    · rw [abs_zero]; positivity
  have hStep1 : (∫ w : Vec3, recoilKernel E (‖w‖ ^ 2) ∂(convMeasure ν η_meas)) =
      ∫ w : Vec3, recoilKernel E (‖w‖ ^ 2) * f w := by
    unfold convMeasure
    rw [integral_map continuous_add.measurable.aemeasurable hk_meas.aestronglyMeasurable]
    have hint_prod : Integrable (fun p : Vec3 × Vec3 => recoilKernel E (‖p.1 + p.2‖ ^ 2)) (ν.prod η_meas) :=
      (integrable_const (Real.sqrt E)⁻¹).mono'
        (hk_meas.comp continuous_add.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => hk_bd (p.1 + p.2))
    rw [integral_prod _ hint_prod]
    have hinner_eq : ∀ z : Vec3,
        (∫ s : Vec3, recoilKernel E (‖z + s‖ ^ 2) ∂η_meas) =
          ∫ w : Vec3, recoilKernel E (‖w‖ ^ 2) * η0 ‖w - z‖ := by
      intro z
      simp only [η_meas]
      have hdm : Measurable (fun v : Vec3 => ENNReal.ofReal (η0 ‖v‖)) :=
        ENNReal.measurable_ofReal.comp hη_cont3.measurable
      rw [integral_withDensity_eq_integral_toReal_smul hdm
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hrew : (fun s : Vec3 => (ENNReal.ofReal (η0 ‖s‖)).toReal • recoilKernel E (‖z + s‖ ^ 2)) =
          fun s => recoilKernel E (‖s + z‖ ^ 2) * η0 ‖s‖ := by
        funext s
        rw [ENNReal.toReal_ofReal (hη_nn ‖s‖), smul_eq_mul, mul_comm, add_comm z s]
      rw [hrew]
      have htr := integral_sub_right_eq_self (μ := (volume : Measure Vec3))
        (fun w : Vec3 => recoilKernel E (‖w + z‖ ^ 2) * η0 ‖w‖) z
      simpa [sub_add_cancel] using htr.symm
    simp_rw [hinner_eq]
    -- Apply Fubini to swap z (∂ν) and w (∂volume)
    have hjoint : Integrable (fun p : Vec3 × Vec3 => recoilKernel E (‖p.2‖ ^ 2) * η0 ‖p.2 - p.1‖)
        (ν.prod volume) := by
      have hmeas_j : AEStronglyMeasurable
          (fun p : Vec3 × Vec3 => recoilKernel E (‖p.2‖ ^ 2) * η0 ‖p.2 - p.1‖) (ν.prod volume) :=
        ((hk_meas.comp measurable_snd).mul
          (hη_cont3.measurable.comp (continuous_snd.sub continuous_fst).measurable)).aestronglyMeasurable
      refine (integrable_prod_iff hmeas_j).mpr ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
      · have hdom : Integrable (fun w : Vec3 => (Real.sqrt E)⁻¹ * η0 ‖w - z‖) volume :=
          (hη_int_vol.comp_sub_right (μ := (volume : Measure Vec3)) z).const_mul (Real.sqrt E)⁻¹
        refine hdom.mono' ((hk_meas.mul (hη_cont3.measurable.comp (continuous_id.sub continuous_const).measurable)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun w => ?_)
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hη_nn _)]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hk_bd w) (hη_nn _)
      · have hconst : Integrable (fun _ : Vec3 => (Real.sqrt E)⁻¹ * 1) ν := integrable_const _
        refine hconst.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
        · exact (hmeas_j.norm.integral_prod_right')
        · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          calc ∫ w : Vec3, ‖recoilKernel E (‖w‖ ^ 2) * η0 ‖w - z‖‖
              ≤ ∫ w : Vec3, (Real.sqrt E)⁻¹ * η0 ‖w - z‖ := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                  ((hη_int_vol.comp_sub_right z).const_mul _) (Filter.Eventually.of_forall fun w => ?_)
                simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hη_nn _)]
                exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hk_bd w) (hη_nn _)
            _ = (Real.sqrt E)⁻¹ * ∫ w : Vec3, η0 ‖w - z‖ := integral_const_mul _ _
            _ = (Real.sqrt E)⁻¹ * 1 := by rw [integral_sub_right_eq_self (fun w : Vec3 => η0 ‖w‖) z, hη_int]
    rw [integral_integral_swap hjoint]
    congr 1; funext w
    rw [integral_const_mul]
  -- Step 2: Use integral_vec3_radial_recoil on f0
  rw [hStep1]
  simp_rw [hf_rad]
  rw [integral_vec3_radial_recoil f0 hf0_cont (L + δ0 + Rν + 1) (by linarith) hf0_supp E hE]
  congr 1
  -- Step 3: Compute radialMarginal1D f0 (Real.sqrt E) via 2D polar + Fubini + translation + hslice
  have hslice_η := (radialMarginal1D_smooth_props m L δ0 η0 hL hδ0 hη_smooth hη_nn hη_supp hη_int).2.2.2.2.2
  have hpol := integral_prod_radial_polar f0 hf0_cont (L + δ0 + Rν + 1) (by linarith) hf0_supp (Real.sqrt E)
  change radialMarginal1D f0 (Real.sqrt E) = _
  conv_lhs => unfold radialMarginal1D
  rw [← hpol]
  have hrew_f0 : ∀ p : ℝ × ℝ,
      f0 (Real.sqrt ((Real.sqrt E) ^ 2 + p.1 ^ 2 + p.2 ^ 2)) =
        f (WithLp.toLp 2 ![Real.sqrt E, p.1, p.2]) := fun p => by
    rw [hf_rad]
    congr 1
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  simp_rw [hrew_f0]
  -- Swap ∫ p : ℝ × ℝ and ∫ z : Vec3
  have hjoint2 : Integrable
      (fun q : (ℝ × ℝ) × Vec3 => η0 ‖WithLp.toLp 2 ![Real.sqrt E, q.1.1, q.1.2] - q.2‖)
      (volume.prod ν) := by
    let B2 : Set (ℝ × ℝ) := Set.Icc (-(L + δ0 + Rν)) (L + δ0 + Rν) ×ˢ Set.Icc (-(L + δ0 + Rν)) (L + δ0 + Rν)
    have hB2_meas : MeasurableSet B2 := measurableSet_Icc.prod measurableSet_Icc
    have hB2_fin : volume B2 ≠ ⊤ := by
      simp only [B2, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hdom : Integrable ((B2 ×ˢ Metric.closedBall (0 : Vec3) Rν).indicator
        fun _ : (ℝ × ℝ) × Vec3 => max Mη 0) (volume.prod ν) := by
      refine (integrableOn_const (C := max Mη 0) (hs := ?_)).integrable_indicator
        (hB2_meas.prod Metric.isClosed_closedBall.measurableSet)
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hB2_fin (measure_ne_top ν _)
    have hcont2 : Continuous (fun q : (ℝ × ℝ) × Vec3 =>
        η0 ‖WithLp.toLp 2 ![Real.sqrt E, q.1.1, q.1.2] - q.2‖) := by
      refine hη_cont3.comp (((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_fst.comp continuous_fst
          · exact continuous_snd.comp continuous_fst)).sub continuous_snd)
    refine hdom.mono' hcont2.aestronglyMeasurable ?_
    have hae_z : ∀ᵐ z ∂ν, z ∈ Metric.closedBall (0 : Vec3) Rν := by
      rw [ae_iff]; convert hν_supp using 1
    have hae_prod : ∀ᵐ q : (ℝ × ℝ) × Vec3 ∂(volume.prod ν), q.2 ∈ Metric.closedBall (0 : Vec3) Rν := by
      rw [Measure.ae_prod_iff_ae_ae (measurable_snd Metric.isClosed_closedBall.measurableSet)]
      exact Filter.Eventually.of_forall fun _ => hae_z
    filter_upwards [hae_prod] with q hq2
    by_cases hq1 : q.1 ∈ B2
    · rw [Set.indicator_of_mem (Set.mk_mem_prod hq1 hq2)]
      exact hη_bd _
    · rw [Set.indicator_of_notMem (fun h => hq1 h.1)]
      simp only [Metric.mem_closedBall, dist_zero_right] at hq2
      have hge : L + δ0 ≤ ‖WithLp.toLp 2 ![Real.sqrt E, q.1.1, q.1.2] - q.2‖ := by
        have hnot : L + δ0 + Rν < |q.1.1| ∨ L + δ0 + Rν < |q.1.2| := by
          by_contra hall; push Not at hall
          exact hq1 ⟨abs_le.mp hall.1, abs_le.mp hall.2⟩
        have hnorm_v : L + δ0 + Rν ≤ ‖(WithLp.toLp 2 ![Real.sqrt E, q.1.1, q.1.2] : Vec3)‖ := by
          rw [EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          rcases hnot with h1 | h2
          · calc L + δ0 + Rν ≤ |q.1.1| := h1.le
              _ = Real.sqrt (q.1.1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt ((Real.sqrt E) ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sqrt E), sq_nonneg q.1.2])
          · calc L + δ0 + Rν ≤ |q.1.2| := h2.le
              _ = Real.sqrt (q.1.2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt ((Real.sqrt E) ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sqrt E), sq_nonneg q.1.1])
        have := norm_sub_norm_le (WithLp.toLp 2 ![Real.sqrt E, q.1.1, q.1.2]) q.2
        linarith
      rw [hη_supp _ (Or.inr hge), norm_zero]
  rw [integral_integral_swap hjoint2]
  congr 1; funext z
  have hnorm_sub : ∀ p : ℝ × ℝ,
      ‖WithLp.toLp 2 ![Real.sqrt E, p.1, p.2] - z‖ =
        Real.sqrt ((Real.sqrt E - z 0) ^ 2 + (p.1 - z 1) ^ 2 + (p.2 - z 2) ^ 2) := fun p => by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  simp_rw [hnorm_sub]
  have htr : (∫ p : ℝ × ℝ, η0 (Real.sqrt ((Real.sqrt E - z 0) ^ 2 + (p.1 - z 1) ^ 2 + (p.2 - z 2) ^ 2))) =
      ∫ p : ℝ × ℝ, η0 (Real.sqrt ((Real.sqrt E - z 0) ^ 2 + p.1 ^ 2 + p.2 ^ 2)) := by
    exact integral_sub_right_eq_self
      (fun p : ℝ × ℝ => η0 (Real.sqrt ((Real.sqrt E - z 0) ^ 2 + p.1 ^ 2 + p.2 ^ 2))) (z 1, z 2)
  rw [htr, hslice_η]

/-- Shifted recoil integral of `convMeasure ν η_meas` reduces to convolving `ν` with
`sphereMeasure ‖a‖` by `SO(3)` rotational averaging. -/
private lemma recoilSpectrum_shift_conv_eq (m : ℕ) (L δ0 Rν : ℝ) (η0 : ℝ → ℝ)
    (hL : 0 < L) (hδ0 : 0 < δ0) (hRν : 0 ≤ Rν)
    (hη_smooth : ContDiff ℝ (2 * m + 2) (fun v : Vec3 => η0 ‖v‖))
    (hη_nn : ∀ u, 0 ≤ η0 u)
    (hη_supp : ∀ u, u ≤ L ∨ L + δ0 ≤ u → η0 u = 0)
    (hη_int : ∫ v : Vec3, η0 ‖v‖ = 1)
    (ν : Measure Vec3) [IsProbabilityMeasure ν]
    (hν_so3 : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ν.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = ν)
    (hν_supp : ν (Metric.closedBall (0 : Vec3) Rν)ᶜ = 0)
    (a : Vec3) (E : ℝ) (hE : 0 < E) :
    (∫ w : Vec3, recoilKernel E (‖w - a‖ ^ 2)
      ∂(convMeasure ν (volume.withDensity fun v : Vec3 => ENNReal.ofReal (η0 ‖v‖)))) =
      2 * ∫ z : Vec3, radialMarginal1D η0 (Real.sqrt E - z 0) ∂(convMeasure ν (sphereMeasure ‖a‖)) := by
  let η_meas : Measure Vec3 := volume.withDensity fun v : Vec3 => ENNReal.ofReal (η0 ‖v‖)
  have hη_cont3 : Continuous (fun v : Vec3 => η0 ‖v‖) := hη_smooth.continuous
  have hη_int_vol : Integrable (fun v : Vec3 => η0 ‖v‖) := by
    have hball : volume (Metric.closedBall (0 : Vec3) (L + δ0)) ≠ ⊤ :=
      (isCompact_closedBall (0 : Vec3) (L + δ0)).measure_lt_top.ne
    rcases (isCompact_closedBall (0 : Vec3) (L + δ0)).exists_bound_of_continuousOn hη_cont3.continuousOn with ⟨M, hM⟩
    refine ((integrableOn_const (C := M) (hs := hball)).integrable_indicator Metric.isClosed_closedBall.measurableSet).mono'
      hη_cont3.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ Metric.closedBall (0 : Vec3) (L + δ0)
    · rw [Set.indicator_of_mem hv]; exact hM v hv
    · rw [Set.indicator_of_notMem hv]
      have hge : L + δ0 ≤ ‖v‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hv; exact hv.le
      rw [hη_supp _ (Or.inr hge), norm_zero]
  have _ : IsProbabilityMeasure η_meas := ⟨by
    simp only [η_meas]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hη_int_vol (Filter.Eventually.of_forall fun v => hη_nn ‖v‖),
      hη_int, ENNReal.ofReal_one]⟩
  have hη_so3 : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      η_meas.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = η_meas := by
    intro R
    let eR := so3LinearIsometryEquiv R
    ext s hs
    change (η_meas.map eR) s = η_meas s
    rw [Measure.map_apply eR.continuous.measurable hs]
    simp only [η_meas, withDensity_apply _ (eR.continuous.measurable hs), withDensity_apply _ hs]
    have hmp := so3_volume_preserving R
    rw [← hmp.setLIntegral_comp_preimage_emb eR.toHomeomorph.measurableEmbedding _ s]
    refine setLIntegral_congr_fun (eR.continuous.measurable hs) fun v _ => ?_
    have hn : ‖eR v‖ = ‖v‖ := eR.norm_map v
    change ENNReal.ofReal (η0 ‖v‖) = ENNReal.ofReal (η0 ‖eR v‖)
    rw [hn]
  let σ := convMeasure ν η_meas
  have _ : IsProbabilityMeasure σ := convMeasure_isProbabilityMeasure ν η_meas
  have hσ_so3 : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      σ.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = σ :=
    convMeasure_so3_invariant ν η_meas hν_so3 hη_so3
  have hk_meas : Measurable (fun w : Vec3 => recoilKernel E (‖w‖ ^ 2)) := by
    unfold recoilKernel
    have hset : MeasurableSet {w : Vec3 | 0 < ‖w‖ ^ 2 ∧ 0 < E ∧ E ≤ ‖w‖ ^ 2} :=
      (measurableSet_lt measurable_const (continuous_norm.pow 2).measurable).inter
        ((MeasurableSet.const _).inter (measurableSet_le measurable_const (continuous_norm.pow 2).measurable))
    exact Measurable.ite hset
      (Real.continuous_sqrt.measurable.comp (continuous_norm.pow 2).measurable).inv measurable_const
  have hk_bd : ∀ w : Vec3, ‖recoilKernel E (‖w‖ ^ 2)‖ ≤ (Real.sqrt E)⁻¹ := fun w => by
    rw [Real.norm_eq_abs]; unfold recoilKernel
    split_ifs with h
    · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_anti₀ (Real.sqrt_pos.mpr hE) (Real.sqrt_le_sqrt h.2.2)
    · rw [abs_zero]; positivity
  -- Rotational invariance: integral is independent of R ∈ SO(3)
  have hrot_eq : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (∫ w : Vec3, recoilKernel E (‖w - a‖ ^ 2) ∂σ) =
        ∫ w : Vec3, recoilKernel E (‖w + (-WithLp.toLp 2 (R.1.mulVec a.ofLp))‖ ^ 2) ∂σ := by
    intro R
    conv_rhs => rw [← hσ_so3 R]
    have hcr : Continuous (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) :=
      (so3LinearIsometryEquiv R).continuous
    have hkm : AEStronglyMeasurable
        (fun w : Vec3 => recoilKernel E (‖w + (-WithLp.toLp 2 (R.1.mulVec a.ofLp))‖ ^ 2))
        (σ.map fun z => WithLp.toLp 2 (R.1.mulVec z.ofLp)) :=
      (hk_meas.comp (continuous_id.add continuous_const).measurable).aestronglyMeasurable
    rw [integral_map hcr.measurable.aemeasurable hkm]
    congr 1; funext w
    have hn : ‖WithLp.toLp 2 (R.1.mulVec w.ofLp) + (-WithLp.toLp 2 (R.1.mulVec a.ofLp))‖ = ‖w - a‖ := by
      rw [← sub_eq_add_neg]
      have := (so3LinearIsometryEquiv R).norm_map (w - a)
      rw [(so3LinearIsometryEquiv R).map_sub] at this
      exact this
    rw [hn]
  -- Average over haarSO 3
  have havg : (∫ w : Vec3, recoilKernel E (‖w - a‖ ^ 2) ∂σ) =
      ∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (∫ w : Vec3, recoilKernel E (‖w + (-WithLp.toLp 2 (R.1.mulVec a.ofLp))‖ ^ 2) ∂σ) ∂(haarSO 3) := by
    simp_rw [← hrot_eq]
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [havg]
  have hcont_neg : Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
      -WithLp.toLp 2 (R.1.mulVec a.ofLp)) := (continuous_so3_act_vec a).neg
  have hmap_sp : (∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (∫ w : Vec3, recoilKernel E (‖w + (-WithLp.toLp 2 (R.1.mulVec a.ofLp))‖ ^ 2) ∂σ) ∂(haarSO 3)) =
      ∫ u : Vec3, (∫ w : Vec3, recoilKernel E (‖w + u‖ ^ 2) ∂σ) ∂(sphereMeasure ‖a‖) := by
    rw [sphereMeasure_eq_map_neg_orbit a]
    have hsm : StronglyMeasurable (fun u : Vec3 => ∫ w : Vec3, recoilKernel E (‖w + u‖ ^ 2) ∂σ) :=
      StronglyMeasurable.integral_prod_left
        (hk_meas.comp continuous_add.measurable).stronglyMeasurable
    rw [integral_map hcont_neg.measurable.aemeasurable hsm.aestronglyMeasurable]
  rw [hmap_sp]
  have _ : IsProbabilityMeasure (sphereMeasure ‖a‖) := sphereMeasure_isProbabilityMeasure ‖a‖
  have hint_prod : Integrable (fun p : Vec3 × Vec3 => recoilKernel E (‖p.2 + p.1‖ ^ 2))
      ((sphereMeasure ‖a‖).prod σ) :=
    (integrable_const (Real.sqrt E)⁻¹).mono'
      (hk_meas.comp (continuous_snd.add continuous_fst).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hk_bd (p.2 + p.1))
  rw [← integral_prod _ hint_prod]
  have hconv_eq : (∫ p : Vec3 × Vec3, recoilKernel E (‖p.2 + p.1‖ ^ 2) ∂((sphereMeasure ‖a‖).prod σ)) =
      ∫ w : Vec3, recoilKernel E (‖w‖ ^ 2) ∂(convMeasure (convMeasure ν (sphereMeasure ‖a‖)) η_meas) := by
    have hcomm : (∫ p : Vec3 × Vec3, recoilKernel E (‖p.2 + p.1‖ ^ 2) ∂((sphereMeasure ‖a‖).prod σ)) =
        ∫ w : Vec3, recoilKernel E (‖w‖ ^ 2) ∂(convMeasure (sphereMeasure ‖a‖) σ) := by
      unfold convMeasure
      rw [integral_map continuous_add.measurable.aemeasurable hk_meas.aestronglyMeasurable]
      congr 1; funext p; rw [add_comm]
    rw [hcomm]
    have heq_m : convMeasure (sphereMeasure ‖a‖) σ = convMeasure (convMeasure ν (sphereMeasure ‖a‖)) η_meas := by
      dsimp only [σ]
      rw [← convMeasure_assoc, convMeasure_comm (sphereMeasure ‖a‖) ν]
    rw [heq_m]
  rw [hconv_eq]
  have _ : IsProbabilityMeasure (convMeasure ν (sphereMeasure ‖a‖)) :=
    convMeasure_isProbabilityMeasure ν (sphereMeasure ‖a‖)
  exact recoilSpectrum_conv_eq m L δ0 (Rν + ‖a‖) η0 hL hδ0 (by positivity) hη_smooth hη_nn hη_supp hη_int
    (convMeasure ν (sphereMeasure ‖a‖))
    (convMeasure_so3_invariant ν (sphereMeasure ‖a‖) hν_so3 (sphereMeasure_so3_invariant ‖a‖))
    (convMeasure_support ν (sphereMeasure ‖a‖) hν_supp (sphereMeasure_support ‖a‖ (norm_nonneg a)))
    E hE

/-- Differentiation under the integral sign for a 1D coordinate convolution against a finite measure. -/
private lemma hasDerivAt_integral_shift (φ : ℝ → ℝ) (Rφ : ℝ) (_hRφ : 0 < Rφ)
    (hφ_c1 : ContDiff ℝ 1 φ) (hφ_supp : ∀ s, Rφ ≤ |s| → φ s = 0)
    (ν : Measure Vec3) [IsFiniteMeasure ν] (s0 : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ z : Vec3, φ (s - z 0) ∂ν)
      (∫ z : Vec3, deriv φ (s0 - z 0) ∂ν) s0 := by
  have hd_cont : Continuous (deriv φ) := hφ_c1.continuous_deriv le_rfl
  have hd_supp : ∀ s, Rφ < |s| → deriv φ s = 0 := by
    intro s hs
    have hev : φ =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with x hx
      exact hφ_supp x hx.le
    exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-Rφ) Rφ) hd_cont.continuousOn with ⟨Md, hMd⟩
  have hd_bd : ∀ x : ℝ, ‖deriv φ x‖ ≤ max Md 0 := fun x => by
    by_cases hx : |x| ≤ Rφ
    · exact le_trans (hMd x (abs_le.mp hx)) (le_max_left _ _)
    · rw [hd_supp x (lt_of_not_ge hx), norm_zero]; exact le_max_right _ _
  rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-Rφ) Rφ) hφ_c1.continuous.continuousOn with
    ⟨Mφ, hMφ⟩
  have hφ_bd : ∀ x : ℝ, ‖φ x‖ ≤ max Mφ 0 := fun x => by
    by_cases hx : |x| ≤ Rφ
    · exact le_trans (hMφ x (abs_le.mp hx)) (le_max_left _ _)
    · rw [hφ_supp x (le_of_not_ge hx), norm_zero]; exact le_max_right _ _
  have hF_meas : ∀ᶠ s in nhds s0, AEStronglyMeasurable (fun z : Vec3 => φ (s - z 0)) ν :=
    Filter.Eventually.of_forall fun s =>
      (hφ_c1.continuous.comp (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).aestronglyMeasurable
  have hF_int : Integrable (fun z : Vec3 => φ (s0 - z 0)) ν :=
    (integrable_const (max Mφ 0)).mono'
      (hφ_c1.continuous.comp (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hφ_bd _)
  have hF'_meas : AEStronglyMeasurable (fun z : Vec3 => deriv φ (s0 - z 0)) ν :=
    (hd_cont.comp (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂ν, ∀ s ∈ Metric.ball s0 1, ‖deriv φ (s - z 0)‖ ≤ max Md 0 :=
    Filter.Eventually.of_forall fun z s _ => hd_bd (s - z 0)
  have hdiff : ∀ᵐ z ∂ν, ∀ s ∈ Metric.ball s0 1,
      HasDerivAt (fun t : ℝ => φ (t - z 0)) (deriv φ (s - z 0)) s :=
    Filter.Eventually.of_forall fun z s _ => by
      have h1 := ((hφ_c1.differentiable one_ne_zero) (s - z 0)).hasDerivAt
      have h2 := h1.comp s ((hasDerivAt_id s).sub_const (z 0))
      simpa only [Function.comp_def, id_eq, mul_one] using h2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s0 zero_lt_one)
    hF_meas hF_int hF'_meas hbound (integrable_const _) hdiff).2

/-- `C²` regularity and compact support of `s ↦ ∫ z, φ (s - z 0) ∂ν`. -/
private lemma conv_coord0_c2_and_supp (φ : ℝ → ℝ) (Rφ Rν : ℝ) (hRφ : 0 < Rφ) (_hRν : 0 ≤ Rν)
    (hφ_c2 : ContDiff ℝ 2 φ) (hφ_supp : ∀ s, Rφ ≤ |s| → φ s = 0)
    (ν : Measure Vec3) [IsFiniteMeasure ν]
    (hν_supp : ν (Metric.closedBall (0 : Vec3) Rν)ᶜ = 0) :
    ContDiff ℝ 2 (fun s : ℝ => ∫ z : Vec3, φ (s - z 0) ∂ν) ∧
    (∀ s : ℝ, Rφ + Rν ≤ |s| → (∫ z : Vec3, φ (s - z 0) ∂ν) = 0) := by
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_c2.of_le (by norm_num)
  have hd_c1 : ContDiff ℝ 1 (deriv φ) := by
    have hdeg : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
    rw [hdeg, contDiff_succ_iff_deriv] at hφ_c2
    exact hφ_c2.2.2
  have hd_supp : ∀ s, Rφ + 1 ≤ |s| → deriv φ s = 0 := by
    intro s hs
    have hev : φ =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (by linarith : Rφ < |s|)] with x hx
      exact hφ_supp x hx.le
    exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  have hd2_cont : Continuous (deriv (deriv φ)) := hd_c1.continuous_deriv le_rfl
  have hd2_supp : ∀ s, Rφ + 1 < |s| → deriv (deriv φ) s = 0 := by
    intro s hs
    have hev : deriv φ =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with x hx
      exact hd_supp x hx.le
    exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-(Rφ + 1)) (Rφ + 1)) hd2_cont.continuousOn with
    ⟨M2, hM2⟩
  have hd2_bd : ∀ x : ℝ, ‖deriv (deriv φ) x‖ ≤ max M2 0 := fun x => by
    by_cases hx : |x| ≤ Rφ + 1
    · exact le_trans (hM2 x (abs_le.mp hx)) (le_max_left _ _)
    · rw [hd2_supp x (lt_of_not_ge hx), norm_zero]; exact le_max_right _ _
  have h1 := hasDerivAt_integral_shift φ Rφ hRφ hφ_c1 hφ_supp ν
  have h2 := hasDerivAt_integral_shift (deriv φ) (Rφ + 1) (by linarith) hd_c1 hd_supp ν
  have hc2 : ContDiff ℝ 2 (fun s : ℝ => ∫ z : Vec3, φ (s - z 0) ∂ν) := by
    have hdeg2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
    rw [hdeg2, contDiff_succ_iff_deriv]
    refine ⟨fun s => (h1 s).differentiableAt, by simp, ?_⟩
    have hdeq1 : deriv (fun s : ℝ => ∫ z : Vec3, φ (s - z 0) ∂ν) =
        fun s : ℝ => ∫ z : Vec3, deriv φ (s - z 0) ∂ν := funext fun s => (h1 s).deriv
    rw [hdeq1]
    have hdeg1 : ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 := by norm_num
    rw [hdeg1, contDiff_succ_iff_deriv]
    refine ⟨fun s => (h2 s).differentiableAt, by simp, ?_⟩
    have hdeq2 : deriv (fun s : ℝ => ∫ z : Vec3, deriv φ (s - z 0) ∂ν) =
        fun s : ℝ => ∫ z : Vec3, deriv (deriv φ) (s - z 0) ∂ν := funext fun s => (h2 s).deriv
    rw [hdeq2, Nat.cast_zero, contDiff_zero]
    refine continuous_of_dominated (bound := fun _ : Vec3 => max M2 0) ?_ ?_ (integrable_const _) ?_
    · intro s
      exact (hd2_cont.comp (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).aestronglyMeasurable
    · intro s; exact Filter.Eventually.of_forall fun z => hd2_bd _
    · exact Filter.Eventually.of_forall fun z =>
        hd2_cont.comp (continuous_id.sub continuous_const)
  refine ⟨hc2, fun s hs => ?_⟩
  refine integral_eq_zero_of_ae ?_
  have hae : ∀ᵐ z ∂ν, z ∈ Metric.closedBall (0 : Vec3) Rν := by
    rw [ae_iff]; convert hν_supp using 1
  filter_upwards [hae] with z hz
  simp only [Metric.mem_closedBall, dist_zero_right] at hz
  have hz0 : |z 0| ≤ Rν := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0) hz
  have hge : Rφ ≤ |s - z 0| := by
    have := abs_sub_abs_le_abs_sub s (z 0)
    linarith
  exact hφ_supp _ hge

/-- 1D Fourier transform of a coordinate convolution `s ↦ ∫ z, φ (s - z 0) ∂ν`. -/
private lemma fourier_conv_coord0 (φ : ℝ → ℝ) (Rφ : ℝ) (_hRφ : 0 < Rφ)
    (hφ_cont : Continuous φ) (hφ_supp : ∀ s, Rφ ≤ |s| → φ s = 0)
    (ν : Measure Vec3) [IsFiniteMeasure ν] (ξ : ℝ) :
    𝓕 (fun s : ℝ => ((∫ z : Vec3, φ (s - z 0) ∂ν : ℝ) : ℂ)) ξ =
      (∫ z : Vec3, Complex.exp (Complex.I * (inner ℝ (WithLp.toLp 2 ![-2 * Real.pi * ξ, 0, 0]) z : ℂ)) ∂ν) *
        𝓕 (fun s : ℝ => (φ s : ℂ)) ξ := by
  have hφ_int : Integrable φ := by
    rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-Rφ) Rφ) hφ_cont.continuousOn with ⟨M, hM⟩
    refine ((integrableOn_const (C := M) (s := Set.Icc (-Rφ) Rφ) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).mono' hφ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Set.Icc (-Rφ) Rφ
    · rw [Set.indicator_of_mem hs]; exact hM s hs
    · rw [Set.indicator_of_notMem hs]
      have hge : Rφ ≤ |s| := by
        by_contra hlt; push Not at hlt; exact hs (abs_le.mp hlt.le)
      rw [hφ_supp s hge, norm_zero]
  simp_rw [Real.fourier_eq', RCLike.inner_apply, conj_trivial, mul_comm ξ]
  have hmove : ∀ s : ℝ,
      Complex.exp (↑(-2 * Real.pi * (s * ξ)) * Complex.I) • ((∫ z : Vec3, φ (s - z 0) ∂ν : ℝ) : ℂ) =
        ∫ z : Vec3, Complex.exp (↑(-2 * Real.pi * (s * ξ)) * Complex.I) * (φ (s - z 0) : ℂ) ∂ν := by
    intro s
    rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-Rφ) Rφ) hφ_cont.continuousOn with ⟨Mφ, hMφ⟩
    have hint_z : Integrable (fun z : Vec3 => φ (s - z 0)) ν :=
      (integrable_const (max Mφ 0)).mono'
        (hφ_cont.comp (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          by_cases hz : |s - z 0| ≤ Rφ
          · exact le_trans (hMφ _ (abs_le.mp hz)) (le_max_left _ _)
          · rw [hφ_supp _ (le_of_not_ge hz), norm_zero]; exact le_max_right _ _)
    have hclm : ((∫ z : Vec3, φ (s - z 0) ∂ν : ℝ) : ℂ) = ∫ z : Vec3, (φ (s - z 0) : ℂ) ∂ν := by
      simpa [Complex.ofRealCLM_apply] using (ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_z).symm
    rw [smul_eq_mul, hclm, ← integral_const_mul]
  simp_rw [hmove]
  have hjoint : Integrable
      (fun p : ℝ × Vec3 => Complex.exp (↑(-2 * Real.pi * (p.1 * ξ)) * Complex.I) * (φ (p.1 - p.2 0) : ℂ))
      (volume.prod ν) := by
    have hcont : Continuous
        (fun p : ℝ × Vec3 => Complex.exp (↑(-2 * Real.pi * (p.1 * ξ)) * Complex.I) * (φ (p.1 - p.2 0) : ℂ)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.mul continuous_const))).mul
          continuous_const)).mul
        (Complex.continuous_ofReal.comp
          (hφ_cont.comp (continuous_fst.sub ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_snd))))
    refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
    · have hnorm_eq : ∀ s : ℝ,
          ‖Complex.exp (↑(-2 * Real.pi * (s * ξ)) * Complex.I) * (φ (s - z 0) : ℂ)‖ = ‖φ (s - z 0)‖ := fun s => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
      refine (hφ_int.comp_sub_right (z 0)).norm.mono'
        (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s => by rw [hnorm_eq])
    · have hnorm_int : ∀ z : Vec3,
          ∫ s : ℝ, ‖Complex.exp (↑(-2 * Real.pi * (s * ξ)) * Complex.I) * (φ (s - z 0) : ℂ)‖ =
            ∫ s : ℝ, ‖φ s‖ := fun z => by
        have hrew : (fun s : ℝ => ‖Complex.exp (↑(-2 * Real.pi * (s * ξ)) * Complex.I) * (φ (s - z 0) : ℂ)‖) =
            fun s => ‖φ (s - z 0)‖ := funext fun s => by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
        rw [hrew, integral_sub_right_eq_self (fun s : ℝ => ‖φ s‖) (z 0)]
      simp_rw [hnorm_int]
      exact integrable_const _
  rw [integral_integral_swap hjoint]
  have hinner : ∀ z : Vec3,
      (∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * (s * ξ)) * Complex.I) * (φ (s - z 0) : ℂ)) =
        Complex.exp (Complex.I * (inner ℝ (WithLp.toLp 2 ![-2 * Real.pi * ξ, 0, 0]) z : ℂ)) *
          ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * (s * ξ)) * Complex.I) • (φ s : ℂ) := by
    intro z
    rw [← integral_add_right_eq_self
      (fun s : ℝ => Complex.exp (↑(-2 * Real.pi * (s * ξ)) * Complex.I) * (φ (s - z 0) : ℂ)) (z 0)]
    have hinner_val : inner ℝ (WithLp.toLp 2 ![-2 * Real.pi * ξ, 0, 0]) z = -2 * Real.pi * ξ * z 0 := by
      simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [hinner_val, ← integral_const_mul]
    congr 1; funext s
    rw [add_sub_cancel_right, smul_eq_mul]
    conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hinner]
  rw [integral_mul_const]

/-- Two `C²` compactly supported real functions with identical 1D Fourier transforms are equal. -/
private lemma fourier_eq_implies_eq (f g : ℝ → ℝ) (R : ℝ) (_hR : 0 < R)
    (hf_c2 : ContDiff ℝ 2 f) (hg_c2 : ContDiff ℝ 2 g)
    (hf_supp : ∀ s, R ≤ |s| → f s = 0) (hg_supp : ∀ s, R ≤ |s| → g s = 0)
    (heq : ∀ ξ : ℝ, 𝓕 (fun s : ℝ => (f s : ℂ)) ξ = 𝓕 (fun s : ℝ => (g s : ℂ)) ξ) :
    ∀ s : ℝ, f s = g s := by
  have hint_c2 : ∀ (h : ℝ → ℝ), ContDiff ℝ 2 h → (∀ s, R ≤ |s| → h s = 0) →
      Integrable (fun s : ℝ => (h s : ℂ)) ∧ Integrable (𝓕 (fun s : ℝ => (h s : ℂ))) := by
    intro h hc2 hsupp
    let hC : ℝ → ℂ := fun s => (h s : ℂ)
    have hhC_c2 : ContDiff ℝ 2 hC := Complex.ofRealCLM.contDiff.comp hc2
    have hsupp_iter : ∀ k ≤ 2, ∀ s : ℝ, R + 1 ≤ |s| → iteratedDeriv k hC s = 0 := by
      intro k _ s hs
      have hopen : IsOpen {x : ℝ | R < |x|} := isOpen_lt continuous_const continuous_abs
      have h0 : ∀ n : ℕ, ∀ x ∈ {x : ℝ | R < |x|}, iteratedDeriv n hC x = 0 := by
        intro n
        induction n with
        | zero => intro x hx; simp [hC, hsupp x hx.le]
        | succ n ih =>
          intro x hx
          rw [iteratedDeriv_succ]
          have hev : iteratedDeriv n hC =ᶠ[nhds x] fun _ => (0 : ℂ) := by
            filter_upwards [hopen.mem_nhds hx] with y hy; exact ih y hy
          exact ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev).deriv
      exact h0 k s (by simp only [Set.mem_ofPred_eq]; linarith)
    have hint_k : ∀ k ≤ 2, Integrable (iteratedDeriv k hC) := by
      intro k hk
      have hck : Continuous (iteratedDeriv k hC) := hhC_c2.continuous_iteratedDeriv k (by exact_mod_cast hk)
      rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-(R + 1)) (R + 1)) hck.continuousOn with ⟨M, hM⟩
      refine ((integrableOn_const (C := M) (s := Set.Icc (-(R + 1)) (R + 1)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).mono' hck.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Set.Icc (-(R + 1)) (R + 1)
      · rw [Set.indicator_of_mem hs]; exact hM s hs
      · rw [Set.indicator_of_notMem hs]
        have hge : R + 1 ≤ |s| := by
          by_contra hlt; push Not at hlt; exact hs (abs_le.mp hlt.le)
        rw [hsupp_iter k hk s hge, norm_zero]
    let C_f : ℝ := (∫ x : ℝ, ‖hC x‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv 2 hC x‖
    have hbd_f : ∀ u : ℝ, ‖𝓕 hC u‖ ≤ C_f * (1 + u ^ 2)⁻¹ := by
      intro u
      have h1 := Real.one_add_sq_mul_norm_fourier_le hhC_c2 hint_k u
      have hpos : 0 < 1 + u ^ 2 := by positivity
      exact (le_mul_inv_iff₀ hpos).mpr (by rw [mul_comm]; exact h1)
    have hf_cont : Continuous (𝓕 hC) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) (hint_k 0 (by omega))
    have hf_int : Integrable (𝓕 hC) := by
      refine (integrable_inv_one_add_sq.const_mul C_f).mono'
        hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
      simpa [mul_comm] using hbd_f u
    exact ⟨by simpa using hint_k 0 (by omega), hf_int⟩
  have ⟨hf_int, hFf_int⟩ := hint_c2 f hf_c2 hf_supp
  have ⟨hg_int, hFg_int⟩ := hint_c2 g hg_c2 hg_supp
  have hinv_f := (Complex.continuous_ofReal.comp hf_c2.continuous).fourierInv_fourier_eq hf_int hFf_int
  have hinv_g := (Complex.continuous_ofReal.comp hg_c2.continuous).fourierInv_fourier_eq hg_int hFg_int
  have hfun_eq : (fun s : ℝ => (f s : ℂ)) = fun s : ℝ => (g s : ℂ) := by
    change Complex.ofReal ∘ f = Complex.ofReal ∘ g
    rw [← hinv_f, ← hinv_g, show 𝓕 (Complex.ofReal ∘ f) = 𝓕 (Complex.ofReal ∘ g) from funext heq]
  intro s
  exact Complex.ofReal_injective (congrFun hfun_eq s)

/-- `iteratedDeriv` commutes with constant translation `s ↦ f (s - a)`. -/
private lemma iteratedDeriv_comp_sub_const (f : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ => f (s - a)) = fun s => iteratedDeriv n f (s - a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact deriv_comp_sub_const (iteratedDeriv n f) a s

/-- `iteratedDeriv` of an even function of even order is even. -/
private lemma iteratedDeriv_even_of_even (f : ℝ → ℝ) (heven : ∀ s, f (-s) = f s) :
    ∀ n : ℕ, ∀ s : ℝ, iteratedDeriv n f (-s) = (-1 : ℝ) ^ n * iteratedDeriv n f s := by
  intro n
  induction n with
  | zero => intro s; simp [heven s]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ]
    have hcomp : (fun x : ℝ => iteratedDeriv n f (-x)) = fun x => (-1 : ℝ) ^ n * iteratedDeriv n f x :=
      funext ih
    have hd1 : deriv (fun x : ℝ => iteratedDeriv n f (-x)) s = -deriv (iteratedDeriv n f) (-s) :=
      deriv_comp_neg (iteratedDeriv n f) s
    have hd2 : deriv (fun x : ℝ => (-1 : ℝ) ^ n * iteratedDeriv n f x) s =
        (-1 : ℝ) ^ n * deriv (iteratedDeriv n f) s := deriv_const_mul_field _
    rw [hcomp] at hd1
    rw [hd2] at hd1
    rw [pow_succ]
    linarith

/-- Repeated integration by parts for `∫_a^b s^d f^{(n)}(s) ds` when `f^{(k)}(a) = f^{(k)}(b) = 0`
for all `k < n`. -/
private lemma iteratedDeriv_ibp_vanish_boundary (n : ℕ) :
    ∀ (d : ℕ) (a b : ℝ) (f : ℝ → ℝ),
      ContDiff ℝ n f →
      (∀ k < n, iteratedDeriv k f a = 0 ∧ iteratedDeriv k f b = 0) →
      (d < n → ∫ s in a..b, s ^ d * iteratedDeriv n f s = 0) ∧
      (d = n → ∫ s in a..b, s ^ d * iteratedDeriv n f s =
        (-1 : ℝ) ^ n * (Nat.factorial n : ℝ) * ∫ s in a..b, f s) := by
  induction n with
  | zero =>
    intro d a b f _ _
    refine ⟨fun hlt => absurd hlt (Nat.not_lt_zero d), fun heq => ?_⟩
    subst heq; simp
  | succ n ih =>
    intro d a b f hcf hvan
    have hcf_n : ContDiff ℝ n f := hcf.of_le (by exact_mod_cast Nat.le_succ n)
    have hvan_n : ∀ k < n, iteratedDeriv k f a = 0 ∧ iteratedDeriv k f b = 0 :=
      fun k hk => hvan k (Nat.lt_succ_of_lt hk)
    have hfn_deriv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f s) s := fun s _ => by
      rw [iteratedDeriv_succ]
      exact ((contDiff_nat_iff_iteratedDeriv.mp hcf).2 n (Nat.lt_succ_self n) s).hasDerivAt
    have hfn'_int : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a b :=
      (hcf.continuous_iteratedDeriv (n + 1) le_rfl).intervalIntegrable a b
    cases d with
    | zero =>
      refine ⟨fun _ => ?_, fun h => absurd h (Nat.zero_ne_add_one n)⟩
      simp only [pow_zero, one_mul]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hfn_deriv hfn'_int,
        (hvan n (Nat.lt_succ_self n)).2, (hvan n (Nat.lt_succ_self n)).1, sub_self]
    | succ d =>
      have hu_deriv : ∀ s ∈ Set.uIcc a b,
          HasDerivAt (fun x : ℝ => x ^ (d + 1)) (((d + 1 : ℕ) : ℝ) * s ^ d) s := fun s _ => by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (d + 1) s
      have hu'_int : IntervalIntegrable (fun s : ℝ => ((d + 1 : ℕ) : ℝ) * s ^ d) volume a b :=
        (continuous_const.mul (continuous_pow d)).intervalIntegrable a b
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hfn_deriv hu'_int hfn'_int
      rw [(hvan n (Nat.lt_succ_self n)).2, (hvan n (Nat.lt_succ_self n)).1,
        mul_zero, mul_zero, sub_self, zero_sub] at hibp
      have hpull : (∫ s in a..b, ((d + 1 : ℕ) : ℝ) * s ^ d * iteratedDeriv n f s) =
          ((d + 1 : ℕ) : ℝ) * ∫ s in a..b, s ^ d * iteratedDeriv n f s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => by ring
      rw [hpull] at hibp
      have hih := ih d a b f hcf_n hvan_n
      refine ⟨fun hlt => ?_, fun heq => ?_⟩
      · rw [hibp, hih.1 (Nat.lt_of_succ_lt_succ hlt), mul_zero, neg_zero]
      · have hdn : d = n := Nat.succ.inj heq
        subst hdn
        rw [hibp, hih.2 rfl, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        ring

/-- Norm and squared-norm bounds for `twoCycleVel cfg α δ`. -/
private lemma twoCycleVel_norm_props (cfg : TwoCycleConfig) (α δ : ℝ) :
    ‖twoCycleVel cfg α δ‖ ≤ cfg.a + cfg.b ∧
    |‖twoCycleVel cfg α δ‖ ^ 2 - (cfg.a ^ 2 + cfg.b ^ 2)| ≤ 2 * cfg.a * cfg.b := by
  let u : Vec3 := Real.cos α • cfg.e1 + Real.sin α • cfg.e2
  let v : Vec3 := Real.cos δ • cfg.e1 + Real.sin δ • cfg.e3
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [u]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, real_inner_comm cfg.e1 cfg.e2]
    simp only [conj_trivial, real_inner_self_eq_norm_sq, cfg.he1, cfg.he2, cfg.h12]
    have := Real.cos_sq_add_sin_sq α
    nlinarith
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, real_inner_comm cfg.e1 cfg.e3]
    simp only [conj_trivial, real_inner_self_eq_norm_sq, cfg.he1, cfg.he3, cfg.h13]
    have := Real.cos_sq_add_sin_sq δ
    nlinarith
  have hu : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hdef : twoCycleVel cfg α δ = cfg.a • u + cfg.b • v := rfl
  refine ⟨?_, ?_⟩
  · rw [hdef]
    calc ‖cfg.a • u + cfg.b • v‖ ≤ ‖cfg.a • u‖ + ‖cfg.b • v‖ := norm_add_le _ _
      _ = cfg.a * ‖u‖ + cfg.b * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg cfg.ha.le, Real.norm_of_nonneg cfg.hb.le]
      _ = cfg.a + cfg.b := by rw [hu, hv, mul_one, mul_one]
  · rw [hdef, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, real_inner_comm u v]
    simp only [conj_trivial, real_inner_self_eq_norm_sq, hu_sq, hv_sq]
    have hdiff : cfg.a * (cfg.a * 1) + cfg.a * (cfg.b * inner ℝ u v) +
        (cfg.b * (cfg.a * inner ℝ u v) + cfg.b * (cfg.b * 1)) - (cfg.a ^ 2 + cfg.b ^ 2) =
        2 * cfg.a * cfg.b * inner ℝ u v := by ring
    rw [hdiff, abs_mul, abs_of_pos (mul_pos (mul_pos two_pos cfg.ha) cfg.hb)]
    have hcs : |inner ℝ u v| ≤ 1 := by
      calc |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
        _ = 1 := by rw [hu, hv, mul_one]
    nlinarith [mul_pos cfg.ha cfg.hb]

end Part3AlmostCoincidentHalos

/-! ## Helper Lemmas for Theorem 5 (Fourier Equality & Recoil Moments) -/

section Thm5Helpers

attribute [local instance] haarSO_isProbabilityMeasure haarSO_isMulLeftInvariant

/-- Step B of Theorem 5: global equality `G_L = G_R` on `ℝ` via 1D Fourier inversion and the
confluent alternating identity. -/
private lemma thm5_fourier_eq_aux
    (K : ℕ) (hK : 1 ≤ K) (A0 lamMax L δ0 H r : ℝ)
    (hA0_pos : 0 < A0) (hlamMax : 0 < lamMax) (hL_pos : 0 < L) (hδ0 : 0 < δ0)
    (hH_nn : 0 ≤ H) (hr_nn : 0 ≤ r)
    (X : Fin (2 * K + 1) → ℝ) (hX_mono : StrictMono X)
    (hX_nn : ∀ i, 0 ≤ X i) (hX_le : ∀ i, X i ≤ lamMax)
    (η0 : ℝ → ℝ)
    (hp_smooth : ContDiff ℝ (2 * (2 * K) + 3) (radialMarginal1D η0))
    (hp_supp : ∀ s, L + δ0 ≤ |s| → radialMarginal1D η0 s = 0)
    (μZ : Fin (2 * K + 1) → Measure Vec3)
    (hμZ_prob : ∀ i, IsProbabilityMeasure (μZ i))
    (hμZ_supp : ∀ i, μZ i (Metric.closedBall (0 : Vec3) H)ᶜ = 0)
    (hμZ_cf : ∀ i (k : Vec3),
      ∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂(μZ i) =
        (harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) ‖k‖ : ℂ))
    (μR : Measure Vec3) [IsProbabilityMeasure μR]
    (hμR_supp : μR (Metric.closedBall (0 : Vec3) (max (Real.sqrt A0) r * ∑ i, Real.sqrt (X i)))ᶜ = 0)
    (hμR_cf : ∀ k : Vec3,
      ∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂μR =
        (harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) ‖k‖ : ℂ)) :
    let m : ℕ := 2 * K
    let ν : Fin (2 * K + 1) → Measure Vec3 := fun i =>
      convMeasure (μZ i) (sphereMeasure (Real.sqrt (X i) * r))
    ∀ s : ℝ,
      (∑ i : Fin (2 * K + 1), confluentWeight X i * ∫ z : Vec3, radialMarginal1D η0 (s - z 0) ∂(ν i)) =
      ((r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
        ∫ z : Vec3, iteratedDeriv (2 * m) (radialMarginal1D η0) (s - z 0) ∂μR := by
  intro m ν
  let G_L : ℝ → ℝ := fun s =>
    ∑ i : Fin (2 * K + 1), confluentWeight X i * ∫ z : Vec3, radialMarginal1D η0 (s - z 0) ∂(ν i)
  let G_R : ℝ → ℝ := fun s =>
    ((r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
      ∫ z : Vec3, iteratedDeriv (2 * m) (radialMarginal1D η0) (s - z 0) ∂μR
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    @convMeasure_isProbabilityMeasure (μZ i) (sphereMeasure _) (hμZ_prob i) (sphereMeasure_isProbabilityMeasure _)
  have hν_supp : ∀ i, ν i (Metric.closedBall (0 : Vec3) (H + Real.sqrt (X i) * r))ᶜ = 0 := fun i => by
    have _ := hμZ_prob i
    have _ := sphereMeasure_isProbabilityMeasure (Real.sqrt (X i) * r)
    exact convMeasure_support (μZ i) (sphereMeasure (Real.sqrt (X i) * r))
      (hμZ_supp i) (sphereMeasure_support _ (by positivity))
  let Rmax : ℝ := L + δ0 + H + Real.sqrt lamMax * r + max (Real.sqrt A0) r * ∑ i, Real.sqrt (X i) + 2
  have hRmax : 0 < Rmax := by dsimp only [Rmax]; positivity
  have hp_c2 : ContDiff ℝ 2 (radialMarginal1D η0) := hp_smooth.of_le (by norm_cast; omega)
  have hGL_c2 : ContDiff ℝ 2 G_L := by
    dsimp only [G_L]
    refine ContDiff.sum fun i _ => ContDiff.mul contDiff_const ?_
    have _ := hν_prob i
    exact (conv_coord0_c2_and_supp (radialMarginal1D η0) (L + δ0) (H + Real.sqrt (X i) * r)
      (by linarith) (by positivity) hp_c2 hp_supp (ν i) (hν_supp i)).1
  have hGL_supp : ∀ s : ℝ, Rmax ≤ |s| → G_L s = 0 := by
    intro s hs
    dsimp only [G_L]
    refine Finset.sum_eq_zero fun i _ => ?_
    have _ := hν_prob i
    have hzero := (conv_coord0_c2_and_supp (radialMarginal1D η0) (L + δ0) (H + Real.sqrt (X i) * r)
      (by linarith) (by positivity) hp_c2 hp_supp (ν i) (hν_supp i)).2 s (by
        have hle : Real.sqrt (X i) * r ≤ Real.sqrt lamMax * r :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hX_le i)) hr_nn
        have hnonneg : 0 ≤ max (Real.sqrt A0) r * ∑ j, Real.sqrt (X j) :=
          mul_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_left _ _))
            (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        dsimp only [Rmax] at hs; linarith)
    rw [hzero, mul_zero]
  have hp2m_c2 : ContDiff ℝ 2 (iteratedDeriv (2 * m) (radialMarginal1D η0)) := by
    have hiter_add : ∀ k : ℕ, iteratedDeriv k (iteratedDeriv (2 * m) (radialMarginal1D η0)) =
        iteratedDeriv (k + 2 * m) (radialMarginal1D η0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]
    change ContDiff ℝ (2 : ℕ) (iteratedDeriv (2 * m) (radialMarginal1D η0))
    rw [contDiff_nat_iff_iteratedDeriv]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [hiter_add k]
      exact hp_smooth.continuous_iteratedDeriv (k + 2 * m) (by exact_mod_cast (by dsimp only [m]; omega : k + 2 * m ≤ 2 * (2 * K) + 3))
    · rw [hiter_add k]
      exact (contDiff_nat_iff_iteratedDeriv.mp hp_smooth).2 (k + 2 * m) (by dsimp only [m]; omega)
  have hp_deriv_supp : ∀ n : ℕ, ∀ s : ℝ, L + δ0 + 1 ≤ |s| → iteratedDeriv n (radialMarginal1D η0) s = 0 := by
    have hopen : IsOpen {x : ℝ | L + δ0 < |x|} := isOpen_lt continuous_const continuous_abs
    have h0 : ∀ n : ℕ, ∀ x ∈ {x : ℝ | L + δ0 < |x|}, iteratedDeriv n (radialMarginal1D η0) x = 0 := by
      intro n
      induction n with
      | zero => intro x hx; exact hp_supp x hx.le
      | succ n ih =>
        intro x hx
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv n (radialMarginal1D η0) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hx] with y hy; exact ih y hy
        exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    intro n s hs
    exact h0 n s (by simp only [Set.mem_ofPred_eq]; linarith)
  have hp2m_supp : ∀ s : ℝ, L + δ0 + 1 ≤ |s| → iteratedDeriv (2 * m) (radialMarginal1D η0) s = 0 :=
    hp_deriv_supp (2 * m)
  have hrad_nn : 0 ≤ max (Real.sqrt A0) r * ∑ i, Real.sqrt (X i) :=
    mul_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_left _ _))
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hGR_c2 : ContDiff ℝ 2 G_R := by
    dsimp only [G_R]
    refine ContDiff.mul contDiff_const ?_
    exact (conv_coord0_c2_and_supp (iteratedDeriv (2 * m) (radialMarginal1D η0)) (L + δ0 + 1)
      (max (Real.sqrt A0) r * ∑ i, Real.sqrt (X i)) (by linarith) hrad_nn hp2m_c2 hp2m_supp
      μR hμR_supp).1
  have hGR_supp : ∀ s : ℝ, Rmax ≤ |s| → G_R s = 0 := by
    intro s hs
    dsimp only [G_R]
    have hzero := (conv_coord0_c2_and_supp (iteratedDeriv (2 * m) (radialMarginal1D η0)) (L + δ0 + 1)
      (max (Real.sqrt A0) r * ∑ i, Real.sqrt (X i)) (by linarith) hrad_nn hp2m_c2 hp2m_supp
      μR hμR_supp).2 s (by
        have : 0 ≤ Real.sqrt lamMax * r := by positivity
        dsimp only [Rmax] at hs; linarith)
    rw [hzero, mul_zero]
  refine fourier_eq_implies_eq G_L G_R Rmax hRmax hGL_c2 hGR_c2 hGL_supp hGR_supp fun ξ => ?_
  let kξ : Vec3 := WithLp.toLp 2 ![-2 * Real.pi * ξ, 0, 0]
  have hkξ_norm : ‖kξ‖ = |2 * Real.pi * ξ| := by
    rw [EuclideanSpace.norm_eq]
    simp [kξ, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
  -- Fourier transform of G_L
  have hF_GL : 𝓕 (fun s : ℝ => (G_L s : ℂ)) ξ =
      (∑ i : Fin (2 * K + 1),
        ((confluentWeight X i *
          harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) (2 * Real.pi * ξ) *
          sincJ0 ((2 * Real.pi * ξ) * Real.sqrt (X i) * r) : ℝ) : ℂ)) *
      𝓕 (fun s : ℝ => (radialMarginal1D η0 s : ℂ)) ξ := by
    have hsum_push : (fun s : ℝ => (G_L s : ℂ)) =
        fun s => ∑ i : Fin (2 * K + 1),
          (confluentWeight X i : ℂ) * ((∫ z : Vec3, radialMarginal1D η0 (s - z 0) ∂(ν i) : ℝ) : ℂ) := by
      funext s; simp [G_L]
    rw [hsum_push]
    simp_rw [Real.fourier_eq', RCLike.inner_apply, conj_trivial]
    have hint_term : ∀ i : Fin (2 * K + 1),
        Integrable (fun s : ℝ =>
          Complex.exp (↑(-2 * Real.pi * (ξ * s)) * Complex.I) •
            ((confluentWeight X i : ℂ) * ((∫ z : Vec3, radialMarginal1D η0 (s - z 0) ∂(ν i) : ℝ) : ℂ))) := by
      intro i
      have _ := hν_prob i
      have hc := conv_coord0_c2_and_supp (radialMarginal1D η0) (L + δ0) (H + Real.sqrt (X i) * r)
        (by linarith) (by positivity) hp_c2 hp_supp (ν i) (hν_supp i)
      let R_i := L + δ0 + (H + Real.sqrt (X i) * r)
      have hci : Continuous (fun s : ℝ =>
          Complex.exp (↑(-2 * Real.pi * (ξ * s)) * Complex.I) •
            ((confluentWeight X i : ℂ) * ((∫ z : Vec3, radialMarginal1D η0 (s - z 0) ∂(ν i) : ℝ) : ℂ))) :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul
            continuous_const)).smul
          (continuous_const.mul (Complex.continuous_ofReal.comp hc.1.continuous))
      rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R_i) R_i) hci.continuousOn with ⟨Mi, hMi⟩
      refine ((integrableOn_const (C := Mi) (s := Set.Icc (-R_i) R_i)
        (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
        hci.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Set.Icc (-R_i) R_i
      · rw [Set.indicator_of_mem hs]; exact hMi s hs
      · rw [Set.indicator_of_notMem hs]
        have hge : R_i ≤ |s| := by
          by_contra hlt; push Not at hlt; exact hs (abs_le.mp hlt.le)
        rw [hc.2 s hge, Complex.ofReal_zero, mul_zero, smul_zero, norm_zero]
    have hrew_sum : (fun s : ℝ =>
        Complex.exp (↑(-2 * Real.pi * (ξ * s)) * Complex.I) •
          ∑ i : Fin (2 * K + 1),
            (confluentWeight X i : ℂ) * ((∫ z : Vec3, radialMarginal1D η0 (s - z 0) ∂(ν i) : ℝ) : ℂ)) =
        fun s => ∑ i : Fin (2 * K + 1),
          Complex.exp (↑(-2 * Real.pi * (ξ * s)) * Complex.I) •
            ((confluentWeight X i : ℂ) * ((∫ z : Vec3, radialMarginal1D η0 (s - z 0) ∂(ν i) : ℝ) : ℂ)) := by
      funext s; rw [Finset.smul_sum]
    rw [hrew_sum, integral_finsetSum _ (fun i _ => hint_term i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have _ := hμZ_prob i
    have _ := sphereMeasure_isProbabilityMeasure (Real.sqrt (X i) * r)
    have _ := hν_prob i
    have hpull_c : (∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * (ξ * s)) * Complex.I) •
          ((confluentWeight X i : ℂ) * ((∫ z : Vec3, radialMarginal1D η0 (s - z 0) ∂(ν i) : ℝ) : ℂ))) =
        (confluentWeight X i : ℂ) * 𝓕 (fun s : ℝ => ((∫ z : Vec3, radialMarginal1D η0 (s - z 0) ∂(ν i) : ℝ) : ℂ)) ξ := by
      rw [Real.fourier_eq', ← integral_const_mul]
      congr 1; funext s; simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring
    rw [hpull_c, fourier_conv_coord0 (radialMarginal1D η0) (L + δ0) (by linarith) hp_smooth.continuous hp_supp (ν i) ξ]
    have hcf_ν : (∫ z : Vec3, Complex.exp (Complex.I * (inner ℝ kξ z : ℂ)) ∂(ν i)) =
        (harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) (2 * Real.pi * ξ) : ℂ) *
          (sincJ0 ((2 * Real.pi * ξ) * Real.sqrt (X i) * r) : ℂ) := by
      dsimp only [ν]
      rw [convMeasure_charFun, hμZ_cf i kξ, sphereMeasure_charFun _ (by positivity) kξ, hkξ_norm]
      have hH_abs : harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) |2 * Real.pi * ξ| =
          harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) (2 * Real.pi * ξ) := by
        rcases le_or_gt 0 (2 * Real.pi * ξ) with hge | hlt
        · rw [abs_of_nonneg hge]
        · rw [abs_of_neg hlt, harishChandraH_neg_t]
      have hS_abs : sincJ0 (|2 * Real.pi * ξ| * (Real.sqrt (X i) * r)) =
          sincJ0 ((2 * Real.pi * ξ) * Real.sqrt (X i) * r) := by
        have hsinc_neg : ∀ u : ℝ, sincJ0 (-u) = sincJ0 u := fun u => by
          unfold sincJ0
          by_cases hu : u = 0
          · subst hu; simp
          · have hu' : -u ≠ 0 := neg_ne_zero.mpr hu
            rw [ite_eq_right hu', ite_eq_right hu, Real.sin_neg, neg_div_neg_eq]
        rcases le_or_gt 0 (2 * Real.pi * ξ) with hge | hlt
        · rw [abs_of_nonneg hge]; congr 1; ring
        · rw [abs_of_neg hlt, show -(2 * Real.pi * ξ) * (Real.sqrt (X i) * r) =
            -((2 * Real.pi * ξ) * Real.sqrt (X i) * r) by ring, hsinc_neg]
      rw [hH_abs, hS_abs]
    change (confluentWeight X i : ℂ) * ((∫ z : Vec3, Complex.exp (Complex.I * (inner ℝ kξ z : ℂ)) ∂(ν i)) *
        𝓕 (fun s : ℝ => (radialMarginal1D η0 s : ℂ)) ξ) = _
    rw [hcf_ν, Real.fourier_eq']
    simp_rw [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  -- Fourier transform of G_R
  have hF_GR : 𝓕 (fun s : ℝ => (G_R s : ℂ)) ξ =
      (((-(2 * Real.pi * ξ) ^ 2) ^ (2 * K) * (r ^ 2 - A0) ^ (2 * K) /
          (Nat.factorial (4 * K + 1) : ℝ) *
          harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) (2 * Real.pi * ξ) : ℝ) : ℂ) *
      𝓕 (fun s : ℝ => (radialMarginal1D η0 s : ℂ)) ξ := by
    have hpull_r : 𝓕 (fun s : ℝ => (G_R s : ℂ)) ξ =
        (((r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ) : ℝ) : ℂ) *
          𝓕 (fun s : ℝ => ((∫ z : Vec3, iteratedDeriv (2 * m) (radialMarginal1D η0) (s - z 0) ∂μR : ℝ) : ℂ)) ξ := by
      simp_rw [Real.fourier_eq', G_R]
      rw [← integral_const_mul]
      congr 1; funext s; simp only [Complex.ofReal_mul, smul_eq_mul]; ring
    rw [hpull_r, fourier_conv_coord0 (iteratedDeriv (2 * m) (radialMarginal1D η0)) (L + δ0 + 1) (by linarith)
      hp2m_c2.continuous hp2m_supp μR ξ]
    have hcf_rhs : (∫ z : Vec3, Complex.exp (Complex.I * (inner ℝ kξ z : ℂ)) ∂μR) =
        (harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) (2 * Real.pi * ξ) : ℂ) := by
      rw [hμR_cf kξ, hkξ_norm]
      rcases le_or_gt 0 (2 * Real.pi * ξ) with hge | hlt
      · rw [abs_of_nonneg hge]
      · rw [abs_of_neg hlt, harishChandraH_neg_t]
    have hF_deriv : 𝓕 (fun s : ℝ => Complex.ofReal (iteratedDeriv (2 * m) (radialMarginal1D η0) s)) ξ =
        (((-(2 * Real.pi * ξ) ^ 2) ^ (2 * K) : ℝ) : ℂ) *
          𝓕 (fun s : ℝ => (radialMarginal1D η0 s : ℂ)) ξ := by
      let pC : ℝ → ℂ := fun s => (radialMarginal1D η0 s : ℂ)
      have hpC_smooth : ContDiff ℝ (2 * m : ℕ) pC :=
        Complex.ofRealCLM.contDiff.comp (hp_smooth.of_le (by norm_cast; omega))
      have hp_sm_nat : ContDiff ℝ ((2 * (2 * K) + 3 : ℕ) : WithTop ℕ∞) (radialMarginal1D η0) := by
        exact_mod_cast hp_smooth
      have hiter_eq : ∀ n ≤ 2 * m,
          iteratedDeriv n pC = fun s => Complex.ofReal (iteratedDeriv n (radialMarginal1D η0) s) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn
          funext s
          rw [iteratedDeriv_succ, iteratedDeriv_succ, ih (Nat.le_of_succ_le hn)]
          have hd := ((contDiff_nat_iff_iteratedDeriv.mp hp_sm_nat).2 n (by dsimp only [m] at hn; omega) s).hasDerivAt
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd).deriv
      have hint_n : ∀ n ≤ 2 * m, Integrable (iteratedDeriv n pC) := by
        intro n hn
        rw [hiter_eq n hn]
        have hcn : Continuous (fun s : ℝ => Complex.ofReal (iteratedDeriv n (radialMarginal1D η0) s)) :=
          Complex.continuous_ofReal.comp (hp_smooth.continuous_iteratedDeriv n
            (by exact_mod_cast (by dsimp only [m] at hn; omega : n ≤ 2 * (2 * K) + 3)))
        rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-(L + δ0 + 1)) (L + δ0 + 1))
          hcn.continuousOn with ⟨Mn, hMn⟩
        refine ((integrableOn_const (C := Mn) (s := Set.Icc (-(L + δ0 + 1)) (L + δ0 + 1))
          (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
          hcn.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
        by_cases hs : s ∈ Set.Icc (-(L + δ0 + 1)) (L + δ0 + 1)
        · rw [Set.indicator_of_mem hs]; exact hMn s hs
        · rw [Set.indicator_of_notMem hs]
          have hge : L + δ0 + 1 ≤ |s| := by
            by_contra hlt; push Not at hlt; exact hs (abs_le.mp hlt.le)
          rw [hp_deriv_supp n s hge, Complex.ofReal_zero, norm_zero]
      have hfi := congrFun (Real.fourier_iteratedDeriv hpC_smooth
        (fun n hn => hint_n n (by exact_mod_cast hn)) (le_rfl : ((2 * m : ℕ) : ℕ∞) ≤ ((2 * m : ℕ) : ℕ∞))) ξ
      rw [hiter_eq (2 * m) le_rfl] at hfi
      rw [hfi, smul_eq_mul]
      congr 1
      have hm_eq : 2 * m = 2 * (2 * K) := rfl
      rw [hm_eq, pow_mul]
      push_cast
      congr 1
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * hI2
    change (((r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ) : ℝ) : ℂ) *
        ((∫ z : Vec3, Complex.exp (Complex.I * (inner ℝ kξ z : ℂ)) ∂μR) *
          𝓕 (fun s : ℝ => Complex.ofReal (iteratedDeriv (2 * m) (radialMarginal1D η0) s)) ξ) = _
    rw [hcf_rhs, hF_deriv]
    have hm2 : 2 * m + 1 = 4 * K + 1 := by omega
    rw [hm2]
    push_cast; ring
  rw [hF_GL, hF_GR]
  congr 1
  have hid := confluent_alternating_identity K X A0 r (2 * Real.pi * ξ) hK hX_mono hX_nn hA0_pos hr_nn
  have hidC := congrArg Complex.ofReal hid
  simpa [Complex.ofReal_sum] using hidC

/-- Step D of Theorem 5: exact signed recoil moments `M_j = 0` (`j < m`) and
`M_m = h * (r ^ 2 - A0) ^ m` via `E = s^2` substitution, evenness, and `2m`-fold IBP. -/
private lemma thm5_recoil_moments_aux
    (m : ℕ) (h U L δ0 A0 r Mr : ℝ)
    (hh : 0 < h) (hU_pos : 0 < U) (hL_pos : 0 < L) (hδ0 : 0 < δ0) (hMr_nn : 0 ≤ Mr)
    (η0 : ℝ → ℝ)
    (hp_smooth : ContDiff ℝ (2 * m + 3) (radialMarginal1D η0))
    (hp_supp : ∀ s, L + δ0 ≤ |s| → radialMarginal1D η0 s = 0)
    (hp_even : ∀ s, radialMarginal1D η0 (-s) = radialMarginal1D η0 s)
    (hp_int1 : ∫ s : ℝ, radialMarginal1D η0 s = 1)
    (μR : Measure Vec3) [IsProbabilityMeasure μR]
    (hμR_so3 : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      μR.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = μR)
    (hμR_supp : μR (Metric.closedBall (0 : Vec3) Mr)ᶜ = 0)
    (D : ℝ → ℝ)
    (hD_eq : ∀ E : ℝ, 0 < E →
      D E = 2 * h * (((r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
        ∫ z : Vec3, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂μR))
    (hD_zero : ∀ s : ℝ, Real.sqrt U < s → D (s ^ 2) = 0) :
    ∀ j : ℕ,
      (j < m → recoilMoment U j D = 0) ∧
      (j = m → recoilMoment U j D = h * (r ^ 2 - A0) ^ m) := by
  let G_R : ℝ → ℝ := fun s =>
    ((r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
      ∫ z : Vec3, iteratedDeriv (2 * m) (radialMarginal1D η0) (s - z 0) ∂μR
  have hp2m_cont : Continuous (iteratedDeriv (2 * m) (radialMarginal1D η0)) :=
    hp_smooth.continuous_iteratedDeriv (2 * m) (by norm_cast; omega)
  have hp_deriv_supp : ∀ n : ℕ, ∀ s : ℝ, L + δ0 + 1 ≤ |s| → iteratedDeriv n (radialMarginal1D η0) s = 0 := by
    have hopen : IsOpen {x : ℝ | L + δ0 < |x|} := isOpen_lt continuous_const continuous_abs
    have h0 : ∀ n : ℕ, ∀ x ∈ {x : ℝ | L + δ0 < |x|}, iteratedDeriv n (radialMarginal1D η0) x = 0 := by
      intro n
      induction n with
      | zero => intro x hx; exact hp_supp x hx.le
      | succ n ih =>
        intro x hx
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv n (radialMarginal1D η0) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hx] with y hy; exact ih y hy
        exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    intro n s hs
    exact h0 n s (by simp only [Set.mem_ofPred_eq]; linarith)
  have hGR_cont : Continuous G_R := by
    rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-(L + δ0 + 1)) (L + δ0 + 1))
      hp2m_cont.continuousOn with ⟨M, hM⟩
    have hbd : ∀ x : ℝ, ‖iteratedDeriv (2 * m) (radialMarginal1D η0) x‖ ≤ max M 0 := fun x => by
      by_cases hx : |x| ≤ L + δ0 + 1
      · exact le_trans (hM x (abs_le.mp hx)) (le_max_left _ _)
      · rw [hp_deriv_supp (2 * m) x (le_of_not_ge hx), norm_zero]; exact le_max_right _ _
    refine continuous_const.mul (continuous_of_dominated (bound := fun _ : Vec3 => max M 0) ?_ ?_
      (integrable_const _) ?_)
    · intro s; exact (hp2m_cont.comp (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).aestronglyMeasurable
    · intro s; exact Filter.Eventually.of_forall fun z => hbd _
    · exact Filter.Eventually.of_forall fun z => hp2m_cont.comp (continuous_id.sub continuous_const)
  have hGR_even : ∀ s : ℝ, G_R (-s) = G_R s := by
    intro s
    dsimp only [G_R]
    congr 1
    let RnegMat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -1, 1]
    have hRneg_mem : RnegMat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [RnegMat]
      · simp [RnegMat, Matrix.det_diagonal, Fin.prod_univ_three]
    let Rneg : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨RnegMat, hRneg_mem⟩
    conv_lhs => rw [← hμR_so3 Rneg]
    have hcr : Continuous (fun z : Vec3 => WithLp.toLp 2 (Rneg.1.mulVec z.ofLp)) :=
      (so3LinearIsometryEquiv Rneg).continuous
    have hmeas_g : AEStronglyMeasurable
        (fun z : Vec3 => iteratedDeriv (2 * m) (radialMarginal1D η0) (-s - z 0))
        (μR.map fun z => WithLp.toLp 2 (Rneg.1.mulVec z.ofLp)) :=
      (hp2m_cont.comp (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).aestronglyMeasurable
    rw [integral_map hcr.measurable.aemeasurable hmeas_g]
    congr 1; funext z
    have hz0 : (WithLp.toLp 2 (Rneg.1.mulVec z.ofLp) : Vec3) 0 = -(z 0) := by
      simp [Rneg, RnegMat, Matrix.mulVec_diagonal]
    rw [hz0]
    have hneg_arg : -s - -(z 0) = -(s - z 0) := by ring
    rw [hneg_arg, iteratedDeriv_even_of_even (radialMarginal1D η0) hp_even (2 * m)]
    simp
  have hGR_zero_out : ∀ s : ℝ, Real.sqrt U < |s| → G_R s = 0 := by
    have hGR_zero_pos : ∀ s : ℝ, Real.sqrt U < s → G_R s = 0 := by
      intro s hs
      have hs_pos : 0 < s := lt_of_le_of_lt (Real.sqrt_nonneg U) hs
      have h1 := hD_eq (s ^ 2) (sq_pos_of_pos hs_pos)
      rw [hD_zero s hs, Real.sqrt_sq hs_pos.le] at h1
      have h2h : (2 * h : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1.symm).resolve_left h2h
    intro s hs
    rcases le_or_gt 0 s with hge | hlt
    · exact hGR_zero_pos s (by rwa [abs_of_nonneg hge] at hs)
    · rw [← hGR_even s]
      exact hGR_zero_pos (-s) (by rwa [abs_of_neg hlt] at hs)
  intro j
  -- Step 1: E = s^2 substitution + evenness
  have hmom_eval : recoilMoment U j D = (2 * (j : ℝ) + 1) * h *
      ∫ s in (-Real.sqrt U)..(Real.sqrt U), s ^ (2 * j) * G_R s := by
    have hcongr_Ioc : (∫ E in (0 : ℝ)..U, E ^ ((j : ℝ) - 1 / 2) * D E) =
        ∫ E in (0 : ℝ)..U, E ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R (Real.sqrt E)) := by
      rw [intervalIntegral.integral_of_le hU_pos.le, intervalIntegral.integral_of_le hU_pos.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun E hE => ?_
      rw [hD_eq E hE.1]
    have hint_U : IntervalIntegrable (fun E : ℝ => E ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R (Real.sqrt E))) volume 0 U := by
      have hrpow : IntervalIntegrable (fun E : ℝ => E ^ ((j : ℝ) - 1 / 2)) volume 0 U :=
        intervalIntegral.intervalIntegrable_rpow' (by
          have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith)
      exact hrpow.mul_continuousOn (continuous_const.mul (hGR_cont.comp Real.continuous_sqrt)).continuousOn
    have hsub_eps : ∀ ε : ℝ, 0 < ε → ε ≤ Real.sqrt U →
        (∫ E in (ε ^ 2)..U, E ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R (Real.sqrt E))) =
          ∫ s in ε..(Real.sqrt U), 4 * h * s ^ (2 * j) * G_R s := by
      intro ε hε hε_le
      have hderiv : ∀ s ∈ Set.uIcc ε (Real.sqrt U), HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s :=
        fun s _ => by simpa using hasDerivAt_pow 2 s
      have hcont_f : ContinuousOn (fun E : ℝ => E ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R (Real.sqrt E)))
          ((fun x : ℝ => x ^ 2) '' Set.uIcc ε (Real.sqrt U)) := by
        refine ContinuousOn.mul ?_ (continuous_const.mul (hGR_cont.comp Real.continuous_sqrt)).continuousOn
        intro E hE
        rcases hE with ⟨s, hs, rfl⟩
        rw [Set.uIcc_of_le hε_le] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
        exact (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (sq_pos_of_pos hs_pos).ne')).continuousWithinAt
      have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv (continuous_const.mul continuous_id).continuousOn hcont_f
      rw [Real.sq_sqrt hU_pos.le] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hε_le] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
      dsimp only [Function.comp_apply]
      rw [Real.sqrt_sq hs_pos.le]
      have hrpow_eq : (s ^ 2) ^ ((j : ℝ) - 1 / 2) * (2 * s) = 2 * s ^ (2 * j) := by
        have h1 : (s ^ 2) ^ ((j : ℝ) - 1 / 2) = s ^ (2 * ((j : ℝ) - 1 / 2)) := by
          rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]; norm_cast
        rw [h1]
        have h2 : s ^ (2 * ((j : ℝ) - 1 / 2)) * s = s ^ (2 * ((j : ℝ) - 1 / 2) + 1) := by
          rw [Real.rpow_add hs_pos, Real.rpow_one]
        have hexp : 2 * ((j : ℝ) - 1 / 2) + 1 = ((2 * j : ℕ) : ℝ) := by push_cast; ring
        calc s ^ (2 * ((j : ℝ) - 1 / 2)) * (2 * s)
            = 2 * (s ^ (2 * ((j : ℝ) - 1 / 2)) * s) := by ring
          _ = 2 * s ^ ((2 * j : ℕ) : ℝ) := by rw [h2, hexp]
          _ = 2 * s ^ (2 * j) := by rw [Real.rpow_natCast]
      calc (s ^ 2) ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R s) * (2 * s)
          = ((s ^ 2) ^ ((j : ℝ) - 1 / 2) * (2 * s)) * (2 * h * G_R s) := by ring
        _ = 4 * h * s ^ (2 * j) * G_R s := by rw [hrpow_eq]; ring
    have hlimL : Tendsto (fun ε : ℝ => ∫ E in (ε ^ 2)..U, E ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R (Real.sqrt E)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ E in (0 : ℝ)..U, E ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R (Real.sqrt E)))) := by
      have hcont_int : ContinuousOn (fun a : ℝ => ∫ E in a..U, E ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R (Real.sqrt E)))
          (Set.Icc 0 U) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval' hint_U (a := U) (by simp [hU_pos.le])
        have hneg : (fun a : ℝ => ∫ E in a..U, E ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R (Real.sqrt E))) =
            fun a => -(∫ E in U..a, E ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R (Real.sqrt E))) := funext fun a => by
          rw [intervalIntegral.integral_symm]
        rw [hneg]
        exact h1.neg.mono (by rw [Set.uIcc_of_le hU_pos.le])
      have hsq_tend : Tendsto (fun ε : ℝ => ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Icc 0 U)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using ((continuous_pow 2 : Continuous fun x : ℝ => x ^ 2).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr hU_pos)] with ε hε
        exact ⟨sq_nonneg ε, by
          have := sq_le_sq' (by linarith [hε.1, Real.sqrt_nonneg U]) hε.2.le
          rwa [Real.sq_sqrt hU_pos.le] at this⟩
      exact (hcont_int 0 ⟨le_rfl, hU_pos.le⟩).tendsto.comp hsq_tend
    have hlimR : Tendsto (fun ε : ℝ => ∫ s in ε..(Real.sqrt U), 4 * h * s ^ (2 * j) * G_R s)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ s in (0 : ℝ)..(Real.sqrt U), 4 * h * s ^ (2 * j) * G_R s)) := by
      have hc : Continuous (fun s : ℝ => 4 * h * s ^ (2 * j) * G_R s) :=
        (continuous_const.mul (continuous_pow (2 * j))).mul hGR_cont
      have h1 : Continuous (fun a : ℝ => ∫ s in a..(Real.sqrt U), 4 * h * s ^ (2 * j) * G_R s) := by
        have hsym : (fun a : ℝ => ∫ s in a..(Real.sqrt U), 4 * h * s ^ (2 * j) * G_R s) =
            fun a => -(∫ s in (Real.sqrt U)..a, 4 * h * s ^ (2 * j) * G_R s) := funext fun a => by
          rw [intervalIntegral.integral_symm]
        rw [hsym]
        exact (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) (Real.sqrt U)).neg
      exact (h1.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlimR' : Tendsto (fun ε : ℝ => ∫ E in (ε ^ 2)..U, E ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R (Real.sqrt E)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ s in (0 : ℝ)..(Real.sqrt U), 4 * h * s ^ (2 * j) * G_R s)) := by
      refine hlimR.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr hU_pos)] with ε hε
      exact (hsub_eps ε hε.1 hε.2.le).symm
    have heq_0U : (∫ E in (0 : ℝ)..U, E ^ ((j : ℝ) - 1 / 2) * (2 * h * G_R (Real.sqrt E))) =
        ∫ s in (0 : ℝ)..(Real.sqrt U), 4 * h * s ^ (2 * j) * G_R s :=
      tendsto_nhds_unique hlimL hlimR'
    have heven_int : (∫ s in (-Real.sqrt U)..(0 : ℝ), s ^ (2 * j) * G_R s) =
        ∫ s in (0 : ℝ)..(Real.sqrt U), s ^ (2 * j) * G_R s := by
      have hcomp := intervalIntegral.integral_comp_neg (f := fun s : ℝ => s ^ (2 * j) * G_R s)
        (a := 0) (b := Real.sqrt U)
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [hGR_even s, Even.neg_pow (even_two_mul j)]
    have hsplit : (∫ s in (-Real.sqrt U)..(Real.sqrt U), s ^ (2 * j) * G_R s) =
        2 * ∫ s in (0 : ℝ)..(Real.sqrt U), s ^ (2 * j) * G_R s := by
      have hint_ev : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => s ^ (2 * j) * G_R s) volume a b :=
        fun a b => ((continuous_pow (2 * j)).mul hGR_cont).intervalIntegrable a b
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_ev (-Real.sqrt U) 0) (hint_ev 0 (Real.sqrt U)),
        heven_int]; ring
    unfold recoilMoment
    rw [hcongr_Ioc, heq_0U]
    have hpull4 : (∫ s in (0 : ℝ)..(Real.sqrt U), 4 * h * s ^ (2 * j) * G_R s) =
        (4 * h) * ∫ s in (0 : ℝ)..(Real.sqrt U), s ^ (2 * j) * G_R s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hpull4, hsplit]; ring
  -- Step 2: Extend to [-R_big, R_big], swap integrals, and apply 2m-fold IBP
  let R_big : ℝ := Real.sqrt U + Mr + L + δ0 + 2
  have hsU_le : Real.sqrt U ≤ R_big := by dsimp only [R_big]; linarith
  have hRbig_nn : 0 ≤ R_big := by dsimp only [R_big]; linarith [Real.sqrt_nonneg U]
  have hext : (∫ s in (-Real.sqrt U)..(Real.sqrt U), s ^ (2 * j) * G_R s) =
      ∫ s in (-R_big)..R_big, s ^ (2 * j) * G_R s := by
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => s ^ (2 * j) * G_R s) volume a b :=
      fun a b => ((continuous_pow (2 * j)).mul hGR_cont).intervalIntegrable a b
    have hleft0 : (∫ s in (-R_big)..(-Real.sqrt U), s ^ (2 * j) * G_R s) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      rw [hGR_zero_out s (by rw [abs_of_neg (lt_of_lt_of_le hs.2 (by linarith [Real.sqrt_nonneg U]))]; linarith [hs.2]), mul_zero]
    have hright0 : (∫ s in (Real.sqrt U)..R_big, s ^ (2 * j) * G_R s) = 0 := by
      rw [intervalIntegral.integral_of_le hsU_le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      rw [hGR_zero_out s (by rw [abs_of_pos (lt_of_le_of_lt (Real.sqrt_nonneg U) hs.1)]; exact hs.1), mul_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-R_big) (-Real.sqrt U)) (hint (-Real.sqrt U) R_big),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-Real.sqrt U) (Real.sqrt U)) (hint (Real.sqrt U) R_big),
      hleft0, hright0, zero_add, add_zero]
  have hswap : (∫ s in (-R_big)..R_big, s ^ (2 * j) * G_R s) =
      ((r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
        ∫ z : Vec3, (∫ s in (-R_big)..R_big, s ^ (2 * j) * iteratedDeriv (2 * m) (radialMarginal1D η0) (s - z 0)) ∂μR := by
    have hpull : (∫ s in (-R_big)..R_big, s ^ (2 * j) * G_R s) =
        ((r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
          ∫ s in (-R_big)..R_big,
            (∫ z : Vec3, s ^ (2 * j) * iteratedDeriv (2 * m) (radialMarginal1D η0) (s - z 0) ∂μR) := by
      dsimp only [G_R]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [integral_const_mul]; ring
    rw [hpull]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (by linarith : -R_big ≤ R_big)]
    have hjoint : Integrable
        (fun p : ℝ × Vec3 => p.1 ^ (2 * j) * iteratedDeriv (2 * m) (radialMarginal1D η0) (p.1 - p.2 0))
        ((volume.restrict (Set.Ioc (-R_big) R_big)).prod μR) := by
      have hcont_p : Continuous (fun p : ℝ × Vec3 =>
          p.1 ^ (2 * j) * iteratedDeriv (2 * m) (radialMarginal1D η0) (p.1 - p.2 0)) :=
        (continuous_fst.pow (2 * j)).mul
          (hp2m_cont.comp (continuous_fst.sub ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_snd)))
      rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-(L + δ0 + 1)) (L + δ0 + 1))
        hp2m_cont.continuousOn with ⟨M, hM⟩
      have hbd : ∀ x : ℝ, ‖iteratedDeriv (2 * m) (radialMarginal1D η0) x‖ ≤ max M 0 := fun x => by
        by_cases hx : |x| ≤ L + δ0 + 1
        · exact le_trans (hM x (abs_le.mp hx)) (le_max_left _ _)
        · rw [hp_deriv_supp (2 * m) x (le_of_not_ge hx), norm_zero]; exact le_max_right _ _
      have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (-R_big) R_big)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine (integrable_const (R_big ^ (2 * j) * max M 0)).mono' hcont_p.aestronglyMeasurable ?_
      have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ioc (-R_big) R_big)), s ∈ Set.Ioc (-R_big) R_big :=
        ae_restrict_mem measurableSet_Ioc
      have hae_p : ∀ᵐ p ∂((volume.restrict (Set.Ioc (-R_big) R_big)).prod μR),
          p.1 ∈ Set.Ioc (-R_big) R_big := by
        rw [Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)]
        filter_upwards [hae_s] with s hs
        exact Filter.Eventually.of_forall fun _ => hs
      filter_upwards [hae_p] with ⟨s, z⟩ hs
      rw [norm_mul, norm_pow, Real.norm_eq_abs]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hs.1.le, hs.2⟩) _)
        (hbd _) (norm_nonneg _) (pow_nonneg hRbig_nn _)
    exact integral_integral_swap hjoint
  have hae_z : ∀ᵐ z ∂μR, z ∈ Metric.closedBall (0 : Vec3) Mr := by
    rw [ae_iff]; convert hμR_supp using 1
  have hibp_ae : ∀ z ∈ Metric.closedBall (0 : Vec3) Mr,
      (j < m → (∫ s in (-R_big)..R_big, s ^ (2 * j) * iteratedDeriv (2 * m) (radialMarginal1D η0) (s - z 0)) = 0) ∧
      (j = m → (∫ s in (-R_big)..R_big, s ^ (2 * j) * iteratedDeriv (2 * m) (radialMarginal1D η0) (s - z 0)) =
        (Nat.factorial (2 * m) : ℝ)) := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    have hz0 : |z 0| ≤ Mr := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0) hz
    let fz : ℝ → ℝ := fun s => radialMarginal1D η0 (s - z 0)
    have hfz_cf : ContDiff ℝ (2 * m : ℕ) fz :=
      (hp_smooth.of_le (by norm_cast; omega)).comp (contDiff_id.sub contDiff_const)
    have hiter_fz : ∀ k : ℕ, iteratedDeriv k fz = fun s => iteratedDeriv k (radialMarginal1D η0) (s - z 0) :=
      fun k => iteratedDeriv_comp_sub_const (radialMarginal1D η0) (z 0) k
    have hvan : ∀ k < 2 * m, iteratedDeriv k fz (-R_big) = 0 ∧ iteratedDeriv k fz R_big = 0 := by
      intro k _
      rw [hiter_fz k]
      refine ⟨hp_deriv_supp k (-R_big - z 0) ?_, hp_deriv_supp k (R_big - z 0) ?_⟩
      · have := abs_sub_abs_le_abs_sub (-R_big) (z 0)
        rw [abs_neg, abs_of_pos (by dsimp only [R_big]; linarith [Real.sqrt_nonneg U])] at this
        dsimp only [R_big] at this; linarith [Real.sqrt_nonneg U]
      · have := abs_sub_abs_le_abs_sub R_big (z 0)
        rw [abs_of_pos (by dsimp only [R_big]; linarith [Real.sqrt_nonneg U])] at this
        dsimp only [R_big] at this; linarith [Real.sqrt_nonneg U]
    have hibp := iteratedDeriv_ibp_vanish_boundary (2 * m) (2 * j) (-R_big) R_big fz hfz_cf hvan
    rw [hiter_fz (2 * m)] at hibp
    refine ⟨fun hlt => hibp.1 (by omega), fun heq => ?_⟩
    rw [hibp.2 (by omega), Even.neg_one_pow (even_two_mul m), one_mul]
    have hint_p1 : (∫ s in (-R_big)..R_big, fz s) = 1 := by
      have hsub_tr := intervalIntegral.integral_comp_sub_right (f := radialMarginal1D η0) (a := -R_big) (b := R_big) (d := z 0)
      change (∫ s in (-R_big)..R_big, radialMarginal1D η0 (s - z 0)) = 1
      rw [hsub_tr, intervalIntegral.integral_of_le (by linarith)]
      have hlo : -R_big - z 0 ≤ -(L + δ0) := by
        have := (abs_le.mp hz0).1; dsimp only [R_big]; linarith [Real.sqrt_nonneg U]
      have hhi : L + δ0 ≤ R_big - z 0 := by
        have := (abs_le.mp hz0).2; dsimp only [R_big]; linarith [Real.sqrt_nonneg U]
      have hfull : (∫ u in Set.Ioc (-R_big - z 0) (R_big - z 0), radialMarginal1D η0 u) =
          ∫ u : ℝ, radialMarginal1D η0 u := by
        rw [← integral_indicator measurableSet_Ioc]
        congr 1; funext u
        by_cases hu : u ∈ Set.Ioc (-R_big - z 0) (R_big - z 0)
        · rw [Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem hu]
          have hge : L + δ0 ≤ |u| := by
            simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
            rcases hu with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          exact (hp_supp u hge).symm
      rw [hfull, hp_int1]
    rw [hint_p1, mul_one]
  rw [hmom_eval, hext, hswap]
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · have hint0 : (∫ z : Vec3,
        (∫ s in (-R_big)..R_big, s ^ (2 * j) * iteratedDeriv (2 * m) (radialMarginal1D η0) (s - z 0)) ∂μR) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_z] with z hz
      exact (hibp_ae z hz).1 hlt
    rw [hint0, mul_zero, mul_zero]
  · rcases heq with rfl
    have hint_c : (∫ z : Vec3,
        (∫ s in (-R_big)..R_big, s ^ (2 * j) * iteratedDeriv (2 * j) (radialMarginal1D η0) (s - z 0)) ∂μR) =
        (Nat.factorial (2 * j) : ℝ) := by
      have hcongr : (∫ z : Vec3,
          (∫ s in (-R_big)..R_big, s ^ (2 * j) * iteratedDeriv (2 * j) (radialMarginal1D η0) (s - z 0)) ∂μR) =
          ∫ _z : Vec3, (Nat.factorial (2 * j) : ℝ) ∂μR := by
        refine integral_congr_ae ?_
        filter_upwards [hae_z] with z hz
        exact (hibp_ae z hz).2 rfl
      rw [hcongr, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hint_c, Nat.factorial_succ, Nat.cast_mul]
    have hpos1 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos2 : (Nat.factorial (2 * j) : ℝ) ≠ 0 := by positivity
    push_cast at hpos1 ⊢
    field_simp [hpos1, hpos2]

end Thm5Helpers

attribute [local instance] haarSO_isProbabilityMeasure haarSO_isMulLeftInvariant

/-! ## Public Theorem 5 (`thm5_almost_coincident_halos`) -/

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
      StrictMono X → X 0 = 0 →
      (∀ i : Fin (2 * K + 1), i ≠ 0 → X i ∈ Set.Icc lamMin lamMax) →
      let m : ℕ := 2 * K
      let A0 : ℝ := cfg.a ^ 2 + cfg.b ^ 2
      let H : ℝ := (m : ℝ) * Real.sqrt lamMax * Real.sqrt (cfg.a ^ 2 + b0 ^ 2)
      let J : ℝ := Real.sqrt lamMax * (cfg.a + b0)
      let L : ℝ := Real.sqrt T + H + J + δ0
      (L + δ0 + H + J) ^ 2 ≤ U →
      ContDiff ℝ (2 * m + 2) (fun v : Vec3 => η0 ‖v‖) →
      (∀ u, 0 ≤ η0 u) →
      (∀ u, u ≤ L ∨ L + δ0 ≤ u → η0 u = 0) →
      (∫ v : Vec3, η0 ‖v‖ = 1) →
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
          (∀ j : ℕ, j < m → recoilMoment U j D = 0) ∧
          recoilMoment U m D = h * (r ^ 2 - A0) ^ m ∧
          (0 < T →
            (∀ j : ℕ, 1 ≤ j → j < m →
              recoilMoment U j D - T * recoilMoment U (j - 1) D = 0) ∧
            recoilMoment U m D - T * recoilMoment U (m - 1) D = h * (r ^ 2 - A0) ^ m))) := by
  refine ⟨fun K X A0 r t hK hX hXnn hA0 hr =>
    confluent_alternating_identity K X A0 r t hK hX hXnn hA0 hr, ?_⟩
  intro K cfg b0 lamMin lamMax h T δ0 U X η0 hK hb0 hlamMin hlam hh hT hδ0
    hX_mono hX0 hX_Icc m A0 H J L hU hη_smooth hη_nn hη_supp hη_int
  have hlamMax : 0 < lamMax := lt_trans hlamMin hlam
  have hb0_pos : 0 < b0 := lt_of_lt_of_le cfg.hb hb0
  have hA0_pos : 0 < A0 := by dsimp only [A0]; exact add_pos (sq_pos_of_pos cfg.ha) (sq_pos_of_pos cfg.hb)
  have hA0_le : A0 ≤ cfg.a ^ 2 + b0 ^ 2 := by
    dsimp only [A0]
    nlinarith [cfg.hb, hb0]
  have hH_nn : 0 ≤ H := by dsimp only [H]; positivity
  have hJ_nn : 0 ≤ J := by dsimp only [J]; exact mul_nonneg (Real.sqrt_nonneg _) (by linarith [cfg.ha, hb0_pos])
  have hL_pos : 0 < L := by
    dsimp only [L]; linarith [Real.sqrt_nonneg T]
  have hU_pos : 0 < U := lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hU
  have hX_nn : ∀ i : Fin (2 * K + 1), 0 ≤ X i := fun i => by
    by_cases hi : i = 0
    · subst hi; rw [hX0]
    · exact le_trans hlamMin.le (hX_Icc i hi).1
  have hX_le : ∀ i : Fin (2 * K + 1), X i ≤ lamMax := fun i => by
    by_cases hi : i = 0
    · subst hi; rw [hX0]; exact hlamMax.le
    · exact (hX_Icc i hi).2
  -- Extract SO(3)-invariant compactly supported measures μZ i and μRhs r from Lemma 1
  have hlem1 := lem1_harish_chandra_quaternionic_pencil.2.2
  have hex_Z : ∀ i : Fin (2 * K + 1),
      ∃ μ : Measure Vec3,
        IsProbabilityMeasure μ ∧
        (∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          μ.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = μ) ∧
        μ (Metric.closedBall (0 : Vec3) (Real.sqrt A0 * ∑ j, Real.sqrt ((Fin.removeNth i X) j)))ᶜ = 0 ∧
        ∀ k : Vec3, ∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂μ =
          (harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) ‖k‖ : ℂ) := fun i =>
    (hlem1 K A0 0 hK hA0_pos le_rfl).1 (Fin.removeNth i X) fun j => hX_nn _
  let μZ : Fin (2 * K + 1) → Measure Vec3 := fun i => Classical.choose (hex_Z i)
  have hμZ_prob : ∀ i, IsProbabilityMeasure (μZ i) := fun i => (Classical.choose_spec (hex_Z i)).1
  have hμZ_so3 : ∀ i (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      (μZ i).map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = μZ i :=
    fun i => (Classical.choose_spec (hex_Z i)).2.1
  have hμZ_supp_raw : ∀ i,
      μZ i (Metric.closedBall (0 : Vec3) (Real.sqrt A0 * ∑ j, Real.sqrt ((Fin.removeNth i X) j)))ᶜ = 0 :=
    fun i => (Classical.choose_spec (hex_Z i)).2.2.1
  have hμZ_cf : ∀ i (k : Vec3),
      ∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂(μZ i) =
        (harishChandraH (2 * K) (Fin.removeNth i X) (fun _ => A0) ‖k‖ : ℂ) :=
    fun i => (Classical.choose_spec (hex_Z i)).2.2.2
  have hμZ_supp : ∀ i, μZ i (Metric.closedBall (0 : Vec3) H)ᶜ = 0 := by
    intro i
    have hrad_le : Real.sqrt A0 * ∑ j : Fin (2 * K), Real.sqrt ((Fin.removeNth i X) j) ≤ H := by
      have hsum : ∑ j : Fin (2 * K), Real.sqrt ((Fin.removeNth i X) j) ≤ (m : ℝ) * Real.sqrt lamMax := by
        calc ∑ j : Fin (2 * K), Real.sqrt ((Fin.removeNth i X) j)
            ≤ ∑ _j : Fin (2 * K), Real.sqrt lamMax :=
              Finset.sum_le_sum fun j _ => Real.sqrt_le_sqrt (hX_le _)
          _ = (m : ℝ) * Real.sqrt lamMax := by simp [m]
      calc Real.sqrt A0 * ∑ j : Fin (2 * K), Real.sqrt ((Fin.removeNth i X) j)
          ≤ Real.sqrt (cfg.a ^ 2 + b0 ^ 2) * ((m : ℝ) * Real.sqrt lamMax) :=
            mul_le_mul (Real.sqrt_le_sqrt hA0_le) hsum
              (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = H := by dsimp only [H]; ring
    exact measure_mono_null (Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall hrad_le))
      (hμZ_supp_raw i)
  have hex_Rhs : ∀ r : ℝ, 0 ≤ r →
      ∃ μ : Measure Vec3,
        IsProbabilityMeasure μ ∧
        (∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          μ.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = μ) ∧
        μ (Metric.closedBall (0 : Vec3) (max (Real.sqrt A0) r * ∑ i, Real.sqrt (X i)))ᶜ = 0 ∧
        ∀ k : Vec3, ∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂μ =
          (harishChandraH (2 * K + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) ‖k‖ : ℂ) := fun r hr =>
    (hlem1 K A0 r hK hA0_pos hr).2 X hX_nn
  let μRhs : ℝ → Measure Vec3 := fun r =>
    if hr : 0 ≤ r then Classical.choose (hex_Rhs r hr) else Measure.dirac 0
  have hμRhs_spec : ∀ r (hr : 0 ≤ r),
      IsProbabilityMeasure (μRhs r) ∧
      (∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (μRhs r).map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = μRhs r) ∧
      μRhs r (Metric.closedBall (0 : Vec3) (max (Real.sqrt A0) r * ∑ i, Real.sqrt (X i)))ᶜ = 0 ∧
      ∀ k : Vec3, ∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂(μRhs r) =
        (harishChandraH (m + 1) X (Fin.snoc (fun _ => A0) (r ^ 2)) ‖k‖ : ℂ) := fun r hr => by
    simp only [μRhs, dite_eq_left hr]
    exact Classical.choose_spec (hex_Rhs r hr)
  -- Radial shell density measure η_meas and smoothed measures σ i
  let η_meas : Measure Vec3 := volume.withDensity fun v : Vec3 => ENNReal.ofReal (η0 ‖v‖)
  have hη_cont3 : Continuous (fun v : Vec3 => η0 ‖v‖) := hη_smooth.continuous
  have hη_int_vol : Integrable (fun v : Vec3 => η0 ‖v‖) := by
    have hball : volume (Metric.closedBall (0 : Vec3) (L + δ0)) ≠ ⊤ :=
      (isCompact_closedBall (0 : Vec3) (L + δ0)).measure_lt_top.ne
    rcases (isCompact_closedBall (0 : Vec3) (L + δ0)).exists_bound_of_continuousOn hη_cont3.continuousOn with ⟨M, hM⟩
    refine ((integrableOn_const (C := M) (hs := hball)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet).mono' hη_cont3.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ Metric.closedBall (0 : Vec3) (L + δ0)
    · rw [Set.indicator_of_mem hv]; exact hM v hv
    · rw [Set.indicator_of_notMem hv]
      have hge : L + δ0 ≤ ‖v‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hv; exact hv.le
      rw [hη_supp _ (Or.inr hge), norm_zero]
  have hη_prob : IsProbabilityMeasure η_meas := ⟨by
    simp only [η_meas]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hη_int_vol (Filter.Eventually.of_forall fun v => hη_nn ‖v‖),
      hη_int, ENNReal.ofReal_one]⟩
  have hη_shell : ∀ᵐ s ∂η_meas, L < ‖s‖ ∧ ‖s‖ < L + δ0 := by
    rw [ae_iff]
    have hset_eq : {s : Vec3 | ¬(L < ‖s‖ ∧ ‖s‖ < L + δ0)} = {s : Vec3 | ‖s‖ ≤ L ∨ L + δ0 ≤ ‖s‖} := by
      ext s; simp only [Set.mem_ofPred_eq, not_and_or, not_lt]
    rw [hset_eq]
    have hmeas : MeasurableSet {s : Vec3 | ‖s‖ ≤ L ∨ L + δ0 ≤ ‖s‖} :=
      (measurableSet_le continuous_norm.measurable measurable_const).union
        (measurableSet_le measurable_const continuous_norm.measurable)
    simp only [η_meas, withDensity_apply _ hmeas]
    refine setLIntegral_eq_zero hmeas fun s hs => ?_
    rw [hη_supp ‖s‖ hs, ENNReal.ofReal_zero]; rfl
  let σ : Fin (2 * K + 1) → Measure Vec3 := fun i => convMeasure (μZ i) η_meas
  have hσ_prob : ∀ i, IsProbabilityMeasure (σ i) := fun i =>
    @convMeasure_isProbabilityMeasure (μZ i) η_meas (hμZ_prob i) hη_prob
  -- Define velPos, velNeg, B0
  let velPos : Fin K → Measure Vec3 := fun i =>
    ENNReal.ofReal (h * |confluentWeight X (evenPosIdx i)|) •
      (σ (evenPosIdx i)).map (fun w : Vec3 => (Real.sqrt (X (evenPosIdx i)))⁻¹ • w)
  let velNeg : Fin K → Measure Vec3 := fun i =>
    ENNReal.ofReal (h * |confluentWeight X (oddNegIdx i)|) •
      (σ (oddNegIdx i)).map (fun w : Vec3 => (Real.sqrt (X (oddNegIdx i)))⁻¹ • w)
  let B0 : ℝ → ℝ := fun E =>
    h * confluentWeight X 0 * (2 * ∫ z : Vec3, radialMarginal1D η0 (Real.sqrt E - z 0) ∂(μZ 0))
  -- Properties of radialMarginal1D η0
  have hp_props := radialMarginal1D_smooth_props m L δ0 η0 hL_pos hδ0 hη_smooth hη_nn hη_supp hη_int
  have hp_smooth : ContDiff ℝ (2 * m + 3) (radialMarginal1D η0) := hp_props.1
  have hp_nn : ∀ s, 0 ≤ radialMarginal1D η0 s := hp_props.2.1
  have hp_supp : ∀ s, L + δ0 ≤ |s| → radialMarginal1D η0 s = 0 := hp_props.2.2.1
  have hp_even : ∀ s, radialMarginal1D η0 (-s) = radialMarginal1D η0 s := hp_props.2.2.2.1
  have hp_int1 : ∫ s : ℝ, radialMarginal1D η0 s = 1 := hp_props.2.2.2.2.1
  -- Component-wise outer-shell support helper
  have hcomp_supp : ∀ (idx : Fin (2 * K + 1)), idx ≠ 0 →
      let μ_sc := (σ idx).map (fun w : Vec3 => (Real.sqrt (X idx))⁻¹ • w)
      μ_sc (Metric.closedBall (0 : Vec3) ((L + δ0 + H) / Real.sqrt lamMin))ᶜ = 0 ∧
      (∀ᵐ v ∂μ_sc, ∀ α δ : ℝ,
        Real.sqrt T + δ0 ≤ Real.sqrt (X idx * ‖v - twoCycleVel cfg α δ‖ ^ 2) ∧
        Real.sqrt (X idx * ‖v - twoCycleVel cfg α δ‖ ^ 2) ≤ L + δ0 + H + J) := by
    intro idx hidx μ_sc
    have hlam_lo : lamMin ≤ X idx := (hX_Icc idx hidx).1
    have hlam_hi : X idx ≤ lamMax := (hX_Icc idx hidx).2
    have hlam_pos : 0 < X idx := lt_of_lt_of_le hlamMin hlam_lo
    have hs_pos : 0 < Real.sqrt (X idx) := Real.sqrt_pos.mpr hlam_pos
    have hsc_meas : Measurable (fun w : Vec3 => (Real.sqrt (X idx))⁻¹ • w) :=
      (continuous_id.const_smul (Real.sqrt (X idx))⁻¹).measurable
    have hae_w : ∀ᵐ w ∂(σ idx), Real.sqrt T + J + δ0 ≤ ‖w‖ ∧ ‖w‖ ≤ L + δ0 + H := by
      have hset_meas : MeasurableSet {w : Vec3 | Real.sqrt T + J + δ0 ≤ ‖w‖ ∧ ‖w‖ ≤ L + δ0 + H} :=
        (measurableSet_le measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)
      change ∀ᵐ w ∂((μZ idx).prod η_meas).map (fun p : Vec3 × Vec3 => p.1 + p.2), _
      rw [ae_map_iff continuous_add.measurable.aemeasurable hset_meas]
      have hae_z : ∀ᵐ z ∂(μZ idx), ‖z‖ ≤ H := by
        rw [ae_iff]; convert hμZ_supp idx using 2; ext z; simp [Metric.mem_closedBall]
      have hae_prod : ∀ᵐ p ∂((μZ idx).prod η_meas), ‖p.1‖ ≤ H ∧ (L < ‖p.2‖ ∧ ‖p.2‖ < L + δ0) := by
        have hm1 : MeasurableSet {p : Vec3 × Vec3 | ‖p.1‖ ≤ H} :=
          measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const
        have hm2 : MeasurableSet {p : Vec3 × Vec3 | L < ‖p.2‖ ∧ ‖p.2‖ < L + δ0} :=
          (measurableSet_lt measurable_const (continuous_norm.comp continuous_snd).measurable).inter
            (measurableSet_lt (continuous_norm.comp continuous_snd).measurable measurable_const)
        refine Filter.Eventually.and ?_ ?_
        · rw [Measure.ae_prod_iff_ae_ae hm1]
          filter_upwards [hae_z] with z hz
          exact Filter.Eventually.of_forall fun _ => hz
        · rw [Measure.ae_prod_iff_ae_ae hm2]
          exact Filter.Eventually.of_forall fun _ => hη_shell
      filter_upwards [hae_prod] with ⟨z, s⟩ ⟨hz, hs_lo, hs_hi⟩
      dsimp only at hz hs_lo hs_hi ⊢
      refine ⟨?_, ?_⟩
      · have htri := norm_add_le (z + s) (-z)
        rw [add_neg_cancel_comm, norm_neg] at htri
        have hLdef : L = Real.sqrt T + H + J + δ0 := rfl
        linarith
      · exact le_trans (norm_add_le z s) (by linarith)
    have hball_ae : ∀ᵐ v ∂μ_sc, ‖v‖ ≤ (L + δ0 + H) / Real.sqrt lamMin := by
      have hm : MeasurableSet {v : Vec3 | ‖v‖ ≤ (L + δ0 + H) / Real.sqrt lamMin} :=
        measurableSet_le continuous_norm.measurable measurable_const
      rw [ae_map_iff hsc_meas.aemeasurable hm]
      filter_upwards [hae_w] with w ⟨_, hw_hi⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div]
      exact div_le_div₀ (by linarith) hw_hi (Real.sqrt_pos.mpr hlamMin) (Real.sqrt_le_sqrt hlam_lo)
    have hball_null : μ_sc (Metric.closedBall (0 : Vec3) ((L + δ0 + H) / Real.sqrt lamMin))ᶜ = 0 := by
      rw [ae_iff] at hball_ae
      convert hball_ae using 2
      ext v; simp [Metric.mem_closedBall]
    have hq_ae : ∀ᵐ v ∂μ_sc, ∀ α δ : ℝ,
        Real.sqrt T + δ0 ≤ Real.sqrt (X idx * ‖v - twoCycleVel cfg α δ‖ ^ 2) ∧
        Real.sqrt (X idx * ‖v - twoCycleVel cfg α δ‖ ^ 2) ≤ L + δ0 + H + J := by
      have hball_w : ∀ᵐ v ∂μ_sc,
          Real.sqrt T + J + δ0 ≤ ‖Real.sqrt (X idx) • v‖ ∧ ‖Real.sqrt (X idx) • v‖ ≤ L + δ0 + H := by
        have hcm : Continuous (fun v : Vec3 => ‖Real.sqrt (X idx) • v‖) :=
          continuous_norm.comp (continuous_id.const_smul (Real.sqrt (X idx)))
        have hm : MeasurableSet {v : Vec3 |
            Real.sqrt T + J + δ0 ≤ ‖Real.sqrt (X idx) • v‖ ∧ ‖Real.sqrt (X idx) • v‖ ≤ L + δ0 + H} :=
          (measurableSet_le measurable_const hcm.measurable).inter
            (measurableSet_le hcm.measurable measurable_const)
        rw [ae_map_iff hsc_meas.aemeasurable hm]
        filter_upwards [hae_w] with w hw
        simpa [smul_smul, mul_inv_cancel₀ hs_pos.ne'] using hw
      filter_upwards [hball_w] with v ⟨hv_lo, hv_hi⟩ α δ
      have hc_le : ‖twoCycleVel cfg α δ‖ ≤ cfg.a + b0 :=
        le_trans (twoCycleVel_norm_props cfg α δ).1 (by linarith)
      have hsc_c : ‖Real.sqrt (X idx) • twoCycleVel cfg α δ‖ ≤ J := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        exact mul_le_mul (Real.sqrt_le_sqrt hlam_hi) hc_le (norm_nonneg _) (Real.sqrt_nonneg _)
      have hsqrt_eq : Real.sqrt (X idx * ‖v - twoCycleVel cfg α δ‖ ^ 2) =
          ‖Real.sqrt (X idx) • v - Real.sqrt (X idx) • twoCycleVel cfg α δ‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le,
          Real.sqrt_mul hlam_pos.le, Real.sqrt_sq (norm_nonneg _)]
      rw [hsqrt_eq]
      refine ⟨?_, ?_⟩
      · have := norm_sub_norm_le (Real.sqrt (X idx) • v) (Real.sqrt (X idx) • twoCycleVel cfg α δ)
        linarith
      · exact le_trans (norm_sub_le _ _) (by linarith)
    exact ⟨hball_null, hq_ae⟩
  refine ⟨velPos, velNeg, B0, μRhs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Exact masses
  · intro i
    have hsc_p : Measurable (fun w : Vec3 => (Real.sqrt (X (evenPosIdx i)))⁻¹ • w) :=
      (continuous_id.const_smul (Real.sqrt (X (evenPosIdx i)))⁻¹).measurable
    have hsc_n : Measurable (fun w : Vec3 => (Real.sqrt (X (oddNegIdx i)))⁻¹ • w) :=
      (continuous_id.const_smul (Real.sqrt (X (oddNegIdx i)))⁻¹).measurable
    refine ⟨?_, ?_⟩
    · simp only [velPos, Measure.smul_apply, smul_eq_mul, Measure.map_apply hsc_p MeasurableSet.univ,
        Set.preimage_univ, @measure_univ _ _ (σ (evenPosIdx i)) (hσ_prob _), mul_one,
        ENNReal.toReal_ofReal (mul_nonneg hh.le (abs_nonneg _))]
    · simp only [velNeg, Measure.smul_apply, smul_eq_mul, Measure.map_apply hsc_n MeasurableSet.univ,
        Set.preimage_univ, @measure_univ _ _ (σ (oddNegIdx i)) (hσ_prob _), mul_one,
        ENNReal.toReal_ofReal (mul_nonneg hh.le (abs_nonneg _))]
  -- Both halos have velocity densities: the law of the shell variable has one, sums and scalings keep it
  · have hdens : ∀ (j : Fin (2 * K + 1)) (c : ENNReal), j ≠ 0 →
        c • (σ j).map (fun w : Vec3 => (Real.sqrt (X j))⁻¹ • w) ≪ (volume : Measure Vec3) := by
      intro j c hj
      have hXj : 0 < X j := lt_of_lt_of_le hlamMin (hX_Icc j hj).1
      have hs : (Real.sqrt (X j))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hXj).ne'
      have hσ_ac : σ j ≪ (volume : Measure Vec3) :=
        Measure.conv_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
      refine Measure.smul_absolutelyContinuous.trans ?_
      refine (hσ_ac.map (measurable_const_smul _)).trans ?_
      rw [Measure.map_addHaar_smul volume hs]
      exact Measure.smul_absolutelyContinuous
    exact fun i => ⟨hdens _ _ fun heq => by simpa [evenPosIdx] using congrArg Fin.val heq,
      hdens _ _ fun heq => by simpa [oddNegIdx] using congrArg Fin.val heq⟩
  -- 2. Velocity ball support
  · intro i
    have hne_p : evenPosIdx i ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [evenPosIdx] at this
    have hne_n : oddNegIdx i ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [oddNegIdx] at this
    refine ⟨?_, ?_⟩
    · simp only [velPos, Measure.smul_apply, smul_eq_mul, (hcomp_supp (evenPosIdx i) hne_p).1, mul_zero]
    · simp only [velNeg, Measure.smul_apply, smul_eq_mul, (hcomp_supp (oddNegIdx i) hne_n).1, mul_zero]
  -- 3. Outer-shell support for finiteMixture lamPos velPos
  · unfold finiteMixture
    rw [ae_iff, Measure.finsetSum_apply, Finset.sum_eq_zero_iff]
    intro i _
    have hne_p : evenPosIdx i ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [evenPosIdx] at this
    have _ : IsFiniteMeasure (velPos i) := by
      have _ := hσ_prob (evenPosIdx i)
      refine ⟨?_⟩
      have hsc_p : Measurable (fun w : Vec3 => (Real.sqrt (X (evenPosIdx i)))⁻¹ • w) :=
        (continuous_id.const_smul (Real.sqrt (X (evenPosIdx i)))⁻¹).measurable
      simp only [velPos, Measure.smul_apply, smul_eq_mul, Measure.map_apply hsc_p MeasurableSet.univ,
        Set.preimage_univ, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    have hae_v : velPos i {v : Vec3 | ¬∀ α δ : ℝ,
        Real.sqrt T + δ0 ≤ Real.sqrt (X (evenPosIdx i) * ‖v - twoCycleVel cfg α δ‖ ^ 2) ∧
        Real.sqrt (X (evenPosIdx i) * ‖v - twoCycleVel cfg α δ‖ ^ 2) ≤ L + δ0 + H + J} = 0 := by
      have h0 := (hcomp_supp (evenPosIdx i) hne_p).2
      rw [ae_iff] at h0
      simp only [velPos, Measure.smul_apply, smul_eq_mul, h0, mul_zero]
    have hsub : {p : ℝ × Vec3 | ¬∀ α δ : ℝ,
          Real.sqrt T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ∧
          Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ≤ L + δ0 + H + J} ⊆
        ({X (evenPosIdx i)}ᶜ ×ˢ Set.univ) ∪
        (Set.univ ×ˢ {v : Vec3 | ¬∀ α δ : ℝ,
          Real.sqrt T + δ0 ≤ Real.sqrt (X (evenPosIdx i) * ‖v - twoCycleVel cfg α δ‖ ^ 2) ∧
          Real.sqrt (X (evenPosIdx i) * ‖v - twoCycleVel cfg α δ‖ ^ 2) ≤ L + δ0 + H + J}) := by
      rintro ⟨lam, v⟩ hlv
      by_cases hlam_eq : lam = X (evenPosIdx i)
      · subst hlam_eq; exact Or.inr ⟨trivial, hlv⟩
      · exact Or.inl ⟨hlam_eq, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    · rw [Measure.prod_prod, hae_v, mul_zero]
  -- 4. Outer-shell support for finiteMixture lamNeg velNeg
  · unfold finiteMixture
    rw [ae_iff, Measure.finsetSum_apply, Finset.sum_eq_zero_iff]
    intro i _
    have hne_n : oddNegIdx i ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [oddNegIdx] at this
    have _ : IsFiniteMeasure (velNeg i) := by
      have _ := hσ_prob (oddNegIdx i)
      refine ⟨?_⟩
      have hsc_n : Measurable (fun w : Vec3 => (Real.sqrt (X (oddNegIdx i)))⁻¹ • w) :=
        (continuous_id.const_smul (Real.sqrt (X (oddNegIdx i)))⁻¹).measurable
      simp only [velNeg, Measure.smul_apply, smul_eq_mul, Measure.map_apply hsc_n MeasurableSet.univ,
        Set.preimage_univ, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    have hae_v : velNeg i {v : Vec3 | ¬∀ α δ : ℝ,
        Real.sqrt T + δ0 ≤ Real.sqrt (X (oddNegIdx i) * ‖v - twoCycleVel cfg α δ‖ ^ 2) ∧
        Real.sqrt (X (oddNegIdx i) * ‖v - twoCycleVel cfg α δ‖ ^ 2) ≤ L + δ0 + H + J} = 0 := by
      have h0 := (hcomp_supp (oddNegIdx i) hne_n).2
      rw [ae_iff] at h0
      simp only [velNeg, Measure.smul_apply, smul_eq_mul, h0, mul_zero]
    have hsub : {p : ℝ × Vec3 | ¬∀ α δ : ℝ,
          Real.sqrt T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ∧
          Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α δ‖ ^ 2) ≤ L + δ0 + H + J} ⊆
        ({X (oddNegIdx i)}ᶜ ×ˢ Set.univ) ∪
        (Set.univ ×ˢ {v : Vec3 | ¬∀ α δ : ℝ,
          Real.sqrt T + δ0 ≤ Real.sqrt (X (oddNegIdx i) * ‖v - twoCycleVel cfg α δ‖ ^ 2) ∧
          Real.sqrt (X (oddNegIdx i) * ‖v - twoCycleVel cfg α δ‖ ^ 2) ≤ L + δ0 + H + J}) := by
      rintro ⟨lam, v⟩ hlv
      by_cases hlam_eq : lam = X (oddNegIdx i)
      · subst hlam_eq; exact Or.inr ⟨trivial, hlv⟩
      · exact Or.inl ⟨hlam_eq, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    · rw [Measure.prod_prod, hae_v, mul_zero]
  -- 5. B0 bounds
  · intro E
    have hd0_pos : 0 < confluentWeight X 0 :=
      confluentWeight_pos_of_even hX_mono 0 (by simp)
    have hd0_le : confluentWeight X 0 ≤ lamMin⁻¹ ^ m := by
      unfold confluentWeight
      have hprod_eq : ∏ j ∈ Finset.univ.erase (0 : Fin (2 * K + 1)), (X 0 - X j) =
          ∏ j ∈ Finset.univ.erase (0 : Fin (2 * K + 1)), X j := by
        have hneg : ∀ j ∈ Finset.univ.erase (0 : Fin (2 * K + 1)), X 0 - X j = (-1 : ℝ) * X j := by
          intro j _; rw [hX0]; ring
        rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp
      rw [hprod_eq, inv_pow]
      have hge : lamMin ^ m ≤ ∏ j ∈ Finset.univ.erase (0 : Fin (2 * K + 1)), X j := by
        have hcard : (Finset.univ.erase (0 : Fin (2 * K + 1))).card = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        rw [← hcard]
        have hind : ∀ s : Finset (Fin (2 * K + 1)), (∀ j ∈ s, lamMin ≤ X j) → lamMin ^ s.card ≤ ∏ j ∈ s, X j := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hs
            rw [Finset.card_insert_of_notMem ha, pow_succ, Finset.prod_insert ha, mul_comm (lamMin ^ s.card)]
            exact mul_le_mul (hs a (Finset.mem_insert_self a s))
              (ih fun j hj => hs j (Finset.mem_insert_of_mem hj)) (pow_nonneg hlamMin.le _)
              (le_trans hlamMin.le (hs a (Finset.mem_insert_self a s)))
        exact hind _ fun j hj => (hX_Icc j (Finset.ne_of_mem_erase hj)).1
      exact inv_anti₀ (pow_pos hlamMin m) hge
    have hp_bdd : BddAbove (Set.range (radialMarginal1D η0)) := by
      rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-(L + δ0)) (L + δ0))
        hp_smooth.continuous.continuousOn with ⟨Mp, hMp⟩
      refine ⟨max Mp 0, ?_⟩
      rintro _ ⟨s, rfl⟩
      by_cases hs : |s| ≤ L + δ0
      · exact le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMp s (abs_le.mp hs))) (le_max_left _ _)
      · rw [hp_supp s (le_of_not_ge hs)]; exact le_max_right _ _
    have hint_nn : 0 ≤ ∫ z : Vec3, radialMarginal1D η0 (Real.sqrt E - z 0) ∂(μZ 0) :=
      integral_nonneg fun _ => hp_nn _
    have _ : IsProbabilityMeasure (μZ 0) := hμZ_prob 0
    have hint_le : (∫ z : Vec3, radialMarginal1D η0 (Real.sqrt E - z 0) ∂(μZ 0)) ≤
        sSup (Set.range (radialMarginal1D η0)) := by
      have hint_p : Integrable (fun z : Vec3 => radialMarginal1D η0 (Real.sqrt E - z 0)) (μZ 0) :=
        (integrable_const (sSup (Set.range (radialMarginal1D η0)))).mono'
          (hp_smooth.continuous.comp (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hp_nn _)]
            exact le_csSup hp_bdd ⟨_, rfl⟩)
      calc ∫ z : Vec3, radialMarginal1D η0 (Real.sqrt E - z 0) ∂(μZ 0)
          ≤ ∫ _z : Vec3, sSup (Set.range (radialMarginal1D η0)) ∂(μZ 0) :=
            integral_mono hint_p (integrable_const _) fun z => le_csSup hp_bdd ⟨_, rfl⟩
        _ = sSup (Set.range (radialMarginal1D η0)) := by
            rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hsup_nn : 0 ≤ sSup (Set.range (radialMarginal1D η0)) :=
      le_trans (hp_nn 0) (le_csSup hp_bdd ⟨0, rfl⟩)
    refine ⟨?_, ?_⟩
    · dsimp only [B0]; positivity
    · dsimp only [B0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd0_le hh.le)
        (mul_le_mul_of_nonneg_left hint_le (by norm_num))
        (by positivity) (by positivity)
  -- 6. μRhs properties
  · intro r hr
    exact ⟨(hμRhs_spec r hr).1, (hμRhs_spec r hr).2.2.2⟩
  -- 7. Full-spectrum difference identity (Eq. 10), uniform bound, and exact recoil moments
  · intro α δ c r D
    have hr_nn : 0 ≤ r := norm_nonneg c
    have _ : IsProbabilityMeasure (μRhs r) := (hμRhs_spec r hr_nn).1
    have hμRhs_so3 := (hμRhs_spec r hr_nn).2.1
    have hμRhs_supp := (hμRhs_spec r hr_nn).2.2.1
    have hμRhs_cf := (hμRhs_spec r hr_nn).2.2.2
    let ν : Fin (2 * K + 1) → Measure Vec3 := fun i =>
      convMeasure (μZ i) (sphereMeasure (Real.sqrt (X i) * r))
    have hν0_eq : ν 0 = μZ 0 := by
      dsimp only [ν]
      rw [hX0, Real.sqrt_zero, zero_mul]
      have hsp0 : sphereMeasure 0 = Measure.dirac 0 := by
        unfold sphereMeasure
        have hconst : (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ =>
            WithLp.toLp 2 (R.1.mulVec (WithLp.toLp 2 ![0, 0, (0 : ℝ)]).ofLp)) = fun _ => (0 : Vec3) := by
          funext R
          have h0 : (WithLp.toLp 2 ![0, 0, (0 : ℝ)] : Vec3).ofLp = 0 := by
            ext i; fin_cases i <;> rfl
          rw [h0, Matrix.mulVec_zero]; rfl
        rw [hconst, Measure.map_const, measure_univ, one_smul]
      rw [hsp0]
      unfold convMeasure
      ext s hs
      have _ := hμZ_prob 0
      rw [Measure.map_apply continuous_add.measurable hs, Measure.prod_apply (continuous_add.measurable hs)]
      have hsec : ∀ z : Vec3, Measure.dirac (0 : Vec3) (Prod.mk z ⁻¹' ((fun p : Vec3 × Vec3 => p.1 + p.2) ⁻¹' s)) =
          s.indicator 1 z := by
        intro z
        have hm_sec : MeasurableSet (Prod.mk z ⁻¹' ((fun p : Vec3 × Vec3 => p.1 + p.2) ⁻¹' s)) :=
          (continuous_const.add continuous_id).measurable hs
        rw [Measure.dirac_apply' _ hm_sec]
        by_cases hz : z ∈ s
        · simp [hz]
        · simp [hz]
      simp_rw [hsec, lintegral_indicator_one hs]
    let G_L : ℝ → ℝ := fun s =>
      ∑ i : Fin (2 * K + 1), confluentWeight X i * ∫ z : Vec3, radialMarginal1D η0 (s - z 0) ∂(ν i)
    let G_R : ℝ → ℝ := fun s =>
      ((r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
        ∫ z : Vec3, iteratedDeriv (2 * m) (radialMarginal1D η0) (s - z 0) ∂(μRhs r)
    -- Step A: For E > 0, D E = 2 * h * G_L (Real.sqrt E)
    have hD_eq_GL : ∀ E : ℝ, 0 < E → D E = 2 * h * G_L (Real.sqrt E) := by
      intro E hE
      have hterm_comp : ∀ (idx : Fin (2 * K + 1)), idx ≠ 0 →
          (∫ p : ℝ × Vec3, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2)
            ∂((Measure.dirac (X idx)).prod
              (ENNReal.ofReal (h * |confluentWeight X idx|) •
                (σ idx).map (fun w : Vec3 => (Real.sqrt (X idx))⁻¹ • w)))) =
          h * |confluentWeight X idx| * (2 * ∫ z : Vec3, radialMarginal1D η0 (Real.sqrt E - z 0) ∂(ν idx)) := by
        intro idx hidx
        have hlam_pos : 0 < X idx := lt_of_lt_of_le hlamMin (hX_Icc idx hidx).1
        have hs_pos : 0 < Real.sqrt (X idx) := Real.sqrt_pos.mpr hlam_pos
        have _ := hσ_prob idx
        have _ := hμZ_prob idx
        let μ_sc := (σ idx).map (fun w : Vec3 => (Real.sqrt (X idx))⁻¹ • w)
        have hsc_c : Continuous (fun w : Vec3 => (Real.sqrt (X idx))⁻¹ • w) :=
          continuous_id.const_smul (Real.sqrt (X idx))⁻¹
        have _ : IsProbabilityMeasure μ_sc := ⟨by
          rw [Measure.map_apply hsc_c.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
        have _ : IsFiniteMeasure (ENNReal.ofReal (h * |confluentWeight X idx|) • μ_sc) := ⟨by
          simp [Measure.smul_apply, ENNReal.ofReal_lt_top]⟩
        have hk_meas : Measurable (fun p : ℝ × Vec3 => recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2)) := by
          unfold recoilKernel
          have hq : Measurable (fun p : ℝ × Vec3 => p.1 * ‖p.2 - c‖ ^ 2) :=
            measurable_fst.mul ((continuous_norm.comp (continuous_snd.sub continuous_const)).pow 2).measurable
          have hset : MeasurableSet {p : ℝ × Vec3 | 0 < p.1 * ‖p.2 - c‖ ^ 2 ∧ 0 < E ∧ E ≤ p.1 * ‖p.2 - c‖ ^ 2} :=
            (measurableSet_lt measurable_const hq).inter
              ((MeasurableSet.const _).inter (measurableSet_le measurable_const hq))
          exact Measurable.ite hset (Real.continuous_sqrt.measurable.comp hq).inv measurable_const
        have hk_bd : ∀ p : ℝ × Vec3, ‖recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2)‖ ≤ (Real.sqrt E)⁻¹ := fun p => by
          rw [Real.norm_eq_abs]; unfold recoilKernel
          split_ifs with hcond
          · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
            exact inv_anti₀ (Real.sqrt_pos.mpr hE) (Real.sqrt_le_sqrt hcond.2.2)
          · rw [abs_zero]; positivity
        have hint : Integrable (fun p : ℝ × Vec3 => recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2))
            ((Measure.dirac (X idx)).prod (ENNReal.ofReal (h * |confluentWeight X idx|) • μ_sc)) :=
          (integrable_const (Real.sqrt E)⁻¹).mono' hk_meas.aestronglyMeasurable
            (Filter.Eventually.of_forall hk_bd)
        rw [integral_prod _ hint, integral_dirac, integral_smul_measure,
          ENNReal.toReal_ofReal (mul_nonneg hh.le (abs_nonneg _)), smul_eq_mul]
        congr 1
        dsimp only [μ_sc]
        have hk_v : Measurable (fun v : Vec3 => recoilKernel E (X idx * ‖v - c‖ ^ 2)) :=
          hk_meas.comp (measurable_const.prodMk measurable_id)
        rw [integral_map hsc_c.measurable.aemeasurable hk_v.aestronglyMeasurable]
        have hscale : ∀ w : Vec3,
            X idx * ‖(Real.sqrt (X idx))⁻¹ • w - c‖ ^ 2 = ‖w - Real.sqrt (X idx) • c‖ ^ 2 := fun w => by
          have h1 : Real.sqrt (X idx) • ((Real.sqrt (X idx))⁻¹ • w - c) = w - Real.sqrt (X idx) • c := by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
          have h2 : ‖w - Real.sqrt (X idx) • c‖ = Real.sqrt (X idx) * ‖(Real.sqrt (X idx))⁻¹ • w - c‖ := by
            rw [← h1, norm_smul, Real.norm_of_nonneg hs_pos.le]
          rw [h2, mul_pow, Real.sq_sqrt hlam_pos.le]
        simp_rw [hscale]
        have hnorm_a : ‖Real.sqrt (X idx) • c‖ = Real.sqrt (X idx) * r := by
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        have hshift := recoilSpectrum_shift_conv_eq m L δ0 H η0 hL_pos hδ0 hH_nn hη_smooth hη_nn hη_supp hη_int
          (μZ idx) (hμZ_so3 idx) (hμZ_supp idx) (Real.sqrt (X idx) • c) E hE
        simpa only [σ, ν, hnorm_a] using hshift
      have hk_meas : Measurable (fun p : ℝ × Vec3 => recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2)) := by
        unfold recoilKernel
        have hq : Measurable (fun p : ℝ × Vec3 => p.1 * ‖p.2 - c‖ ^ 2) :=
          measurable_fst.mul ((continuous_norm.comp (continuous_snd.sub continuous_const)).pow 2).measurable
        have hset : MeasurableSet {p : ℝ × Vec3 | 0 < p.1 * ‖p.2 - c‖ ^ 2 ∧ 0 < E ∧ E ≤ p.1 * ‖p.2 - c‖ ^ 2} :=
          (measurableSet_lt measurable_const hq).inter
            ((MeasurableSet.const _).inter (measurableSet_le measurable_const hq))
        exact Measurable.ite hset (Real.continuous_sqrt.measurable.comp hq).inv measurable_const
      have hk_bd : ∀ p : ℝ × Vec3, ‖recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2)‖ ≤ (Real.sqrt E)⁻¹ := fun p => by
        rw [Real.norm_eq_abs]; unfold recoilKernel
        split_ifs with hcond
        · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          exact inv_anti₀ (Real.sqrt_pos.mpr hE) (Real.sqrt_le_sqrt hcond.2.2)
        · rw [abs_zero]; positivity
      have hmix_pos : (∫ p : ℝ × Vec3, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2)
          ∂(finiteMixture (fun i : Fin K => X (evenPosIdx i)) velPos)) =
          ∑ i : Fin K, h * confluentWeight X (evenPosIdx i) *
            (2 * ∫ z : Vec3, radialMarginal1D η0 (Real.sqrt E - z 0) ∂(ν (evenPosIdx i))) := by
        unfold finiteMixture
        rw [integral_finsetSum_measure (fun i _ => by
          have _ := hσ_prob (evenPosIdx i)
          have hsc_p : Measurable (fun w : Vec3 => (Real.sqrt (X (evenPosIdx i)))⁻¹ • w) :=
            (continuous_id.const_smul (Real.sqrt (X (evenPosIdx i)))⁻¹).measurable
          have _ : IsFiniteMeasure (velPos i) := ⟨by
            simp only [velPos, Measure.smul_apply, smul_eq_mul, Measure.map_apply hsc_p MeasurableSet.univ,
              Set.preimage_univ, measure_univ, mul_one]
            exact ENNReal.ofReal_lt_top⟩
          exact (integrable_const (Real.sqrt E)⁻¹).mono' hk_meas.aestronglyMeasurable
            (Filter.Eventually.of_forall hk_bd))]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : evenPosIdx i ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [evenPosIdx] at this
        have hpos : 0 < confluentWeight X (evenPosIdx i) :=
          confluentWeight_pos_of_even hX_mono (evenPosIdx i) ⟨i.1 + 1, by simp [evenPosIdx]; omega⟩
        rw [hterm_comp (evenPosIdx i) hne, abs_of_pos hpos]
      have hmix_neg : (∫ p : ℝ × Vec3, recoilKernel E (p.1 * ‖p.2 - c‖ ^ 2)
          ∂(finiteMixture (fun i : Fin K => X (oddNegIdx i)) velNeg)) =
          ∑ i : Fin K, -(h * confluentWeight X (oddNegIdx i) *
            (2 * ∫ z : Vec3, radialMarginal1D η0 (Real.sqrt E - z 0) ∂(ν (oddNegIdx i)))) := by
        unfold finiteMixture
        rw [integral_finsetSum_measure (fun i _ => by
          have _ := hσ_prob (oddNegIdx i)
          have hsc_n : Measurable (fun w : Vec3 => (Real.sqrt (X (oddNegIdx i)))⁻¹ • w) :=
            (continuous_id.const_smul (Real.sqrt (X (oddNegIdx i)))⁻¹).measurable
          have _ : IsFiniteMeasure (velNeg i) := ⟨by
            simp only [velNeg, Measure.smul_apply, smul_eq_mul, Measure.map_apply hsc_n MeasurableSet.univ,
              Set.preimage_univ, measure_univ, mul_one]
            exact ENNReal.ofReal_lt_top⟩
          exact (integrable_const (Real.sqrt E)⁻¹).mono' hk_meas.aestronglyMeasurable
            (Filter.Eventually.of_forall hk_bd))]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : oddNegIdx i ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [oddNegIdx] at this
        have hneg : confluentWeight X (oddNegIdx i) < 0 :=
          confluentWeight_neg_of_odd hX_mono (oddNegIdx i) (by simp [oddNegIdx])
        rw [hterm_comp (oddNegIdx i) hne, abs_of_neg hneg]; ring
      have hpart_sum : ∀ g : Fin (2 * K + 1) → ℝ,
          ∑ i : Fin (2 * K + 1), g i =
            g 0 + (∑ i : Fin K, g (evenPosIdx i)) + (∑ i : Fin K, g (oddNegIdx i)) := by
        intro g
        have hev_inj : Function.Injective (evenPosIdx (K := K)) := fun a b hab => by
          ext; have := congrArg Fin.val hab; simp [evenPosIdx] at this; omega
        have hod_inj : Function.Injective (oddNegIdx (K := K)) := fun a b hab => by
          ext; have := congrArg Fin.val hab; simp [oddNegIdx] at this; omega
        have hdisj1 : Disjoint (Finset.image (evenPosIdx (K := K)) Finset.univ)
            (Finset.image (oddNegIdx (K := K)) Finset.univ) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
          have := congrArg Fin.val hab; simp [evenPosIdx, oddNegIdx] at this; omega
        have h0not : (0 : Fin (2 * K + 1)) ∉ Finset.image (evenPosIdx (K := K)) Finset.univ ∪
            Finset.image (oddNegIdx (K := K)) Finset.univ := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
          refine ⟨fun a ha => ?_, fun b hb => ?_⟩
          · have := congrArg Fin.val ha; simp [evenPosIdx] at this
          · have := congrArg Fin.val hb; simp [oddNegIdx] at this
        have huniv : (Finset.univ : Finset (Fin (2 * K + 1))) =
            insert 0 (Finset.image (evenPosIdx (K := K)) Finset.univ ∪
              Finset.image (oddNegIdx (K := K)) Finset.univ) := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image, true_and, true_iff]
          by_cases hx0 : x.1 = 0
          · exact Or.inl (Fin.ext hx0)
          · by_cases hev : x.1 % 2 = 0
            · refine Or.inr (Or.inl ⟨⟨(x.1 - 2) / 2, by omega⟩, Fin.ext ?_⟩)
              simp only [evenPosIdx]; omega
            · refine Or.inr (Or.inr ⟨⟨(x.1 - 1) / 2, by omega⟩, Fin.ext ?_⟩)
              simp only [oddNegIdx]; omega
        rw [huniv, Finset.sum_insert h0not, Finset.sum_union hdisj1,
          Finset.sum_image (fun a _ b _ hab => hev_inj hab),
          Finset.sum_image (fun a _ b _ hab => hod_inj hab)]
        ring
      dsimp only [D, recoilSpectrum]
      rw [hmix_pos, hmix_neg, zero_add, Finset.sum_neg_distrib, sub_neg_eq_add]
      dsimp only [G_L, B0]
      rw [hpart_sum, hν0_eq, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    -- Step B: G_L = G_R via thm5_fourier_eq_aux
    have hGL_eq_GR : ∀ s : ℝ, G_L s = G_R s :=
      thm5_fourier_eq_aux K hK A0 lamMax L δ0 H r hA0_pos hlamMax hL_pos hδ0 hH_nn hr_nn
        X hX_mono hX_nn hX_le η0 hp_smooth hp_supp μZ hμZ_prob hμZ_supp hμZ_cf (μRhs r)
        hμRhs_supp hμRhs_cf
    -- Step C: Eq. (14) and uniform bound
    have hEq10 : ∀ E : ℝ, 0 < E →
        D E = (2 * h * (r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
          ∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r) ∧
        |D E| ≤ 2 * h * (2 * cfg.a * cfg.b) ^ m *
          sSup (Set.range fun s => |iteratedDeriv (2 * m) (radialMarginal1D η0) s|) /
            (Nat.factorial (2 * m + 1) : ℝ) := by
      intro E hE
      have h1 : D E = (2 * h * (r ^ 2 - A0) ^ m / (Nat.factorial (2 * m + 1) : ℝ)) *
          ∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r) := by
        rw [hD_eq_GL E hE, hGL_eq_GR (Real.sqrt E)]
        dsimp only [G_R]; ring
      refine ⟨h1, ?_⟩
      have hp2m_cont : Continuous (iteratedDeriv (2 * m) (radialMarginal1D η0)) :=
        hp_smooth.continuous_iteratedDeriv (2 * m) (by norm_cast; omega)
      have hp2m_supp : ∀ s : ℝ, L + δ0 + 1 ≤ |s| → iteratedDeriv (2 * m) (radialMarginal1D η0) s = 0 := by
        intro s hs
        have hopen : IsOpen {x : ℝ | L + δ0 < |x|} := isOpen_lt continuous_const continuous_abs
        have h0 : ∀ n : ℕ, ∀ x ∈ {x : ℝ | L + δ0 < |x|}, iteratedDeriv n (radialMarginal1D η0) x = 0 := by
          intro n
          induction n with
          | zero => intro x hx; exact hp_supp x hx.le
          | succ n ih =>
            intro x hx
            rw [iteratedDeriv_succ]
            have hev : iteratedDeriv n (radialMarginal1D η0) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
              filter_upwards [hopen.mem_nhds hx] with y hy; exact ih y hy
            exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
        exact h0 (2 * m) s (by simp only [Set.mem_ofPred_eq]; linarith)
      have hbdd : BddAbove (Set.range fun s => |iteratedDeriv (2 * m) (radialMarginal1D η0) s|) := by
        rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-(L + δ0 + 1)) (L + δ0 + 1))
          hp2m_cont.continuousOn with ⟨M, hM⟩
        refine ⟨max M 0, ?_⟩
        rintro _ ⟨s, rfl⟩
        dsimp only
        by_cases hs : |s| ≤ L + δ0 + 1
        · exact le_trans (by simpa [Real.norm_eq_abs] using hM s (abs_le.mp hs)) (le_max_left _ _)
        · rw [hp2m_supp s (le_of_not_ge hs), abs_zero]; exact le_max_right _ _
      set S2m := sSup (Set.range fun s => |iteratedDeriv (2 * m) (radialMarginal1D η0) s|)
      have hS2m_nn : 0 ≤ S2m := le_trans (abs_nonneg _) (le_csSup hbdd ⟨0, rfl⟩)
      have hint_abs : |∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r)| ≤ S2m := by
        calc |∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r)|
            = ‖∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r)‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ z, ‖iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0)‖ ∂(μRhs r) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _z : Vec3, S2m ∂(μRhs r) := by
              have hint_norm : Integrable
                  (fun z : Vec3 => ‖iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0)‖) (μRhs r) :=
                (integrable_const S2m).mono'
                  (hp2m_cont.norm.comp (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun z => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
                    exact le_csSup hbdd ⟨_, rfl⟩)
              exact integral_mono hint_norm (integrable_const _) fun z => by
                rw [Real.norm_eq_abs]; exact le_csSup hbdd ⟨_, rfl⟩
          _ = S2m := by rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      have hr2_bd : |r ^ 2 - A0| ≤ 2 * cfg.a * cfg.b := (twoCycleVel_norm_props cfg α δ).2
      have hfact_pos : (0 : ℝ) < (Nat.factorial (2 * m + 1) : ℝ) := by positivity
      have h2ab_nn : 0 ≤ 2 * cfg.a * cfg.b := mul_nonneg (mul_nonneg (by norm_num) cfg.ha.le) cfg.hb.le
      rw [h1, abs_mul, abs_div, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hh, abs_of_pos hfact_pos]
      have hpow_le : |r ^ 2 - A0| ^ m ≤ (2 * cfg.a * cfg.b) ^ m :=
        pow_le_pow_left₀ (abs_nonneg _) hr2_bd m
      have hnum : 2 * h * |r ^ 2 - A0| ^ m *
            |∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r)| ≤
          2 * h * (2 * cfg.a * cfg.b) ^ m * S2m :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hint_abs (abs_nonneg _)
          (mul_nonneg (by positivity) (pow_nonneg h2ab_nn m))
      calc 2 * h * |r ^ 2 - A0| ^ m / (Nat.factorial (2 * m + 1) : ℝ) *
              |∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r)|
          = (2 * h * |r ^ 2 - A0| ^ m *
              |∫ z, iteratedDeriv (2 * m) (radialMarginal1D η0) (Real.sqrt E - z 0) ∂(μRhs r)|) /
              (Nat.factorial (2 * m + 1) : ℝ) := by ring
        _ ≤ (2 * h * (2 * cfg.a * cfg.b) ^ m * S2m) / (Nat.factorial (2 * m + 1) : ℝ) :=
            div_le_div_of_nonneg_right hnum hfact_pos.le
    -- Step D: Exact recoil moments via thm5_recoil_moments_aux
    have hD_zero_out : ∀ s : ℝ, Real.sqrt U < s → D (s ^ 2) = 0 := by
      intro s hs
      have hs_pos : 0 < s := lt_of_le_of_lt (Real.sqrt_nonneg U) hs
      have hs_gt : L + δ0 + H + J < s := by
        have hle : L + δ0 + H + J ≤ Real.sqrt U := by
          calc L + δ0 + H + J = Real.sqrt ((L + δ0 + H + J) ^ 2) :=
              (Real.sqrt_sq (by linarith)).symm
            _ ≤ Real.sqrt U := Real.sqrt_le_sqrt hU
        linarith
      have hB0_zero : B0 (s ^ 2) = 0 := by
        dsimp only [B0]
        rw [Real.sqrt_sq hs_pos.le]
        have hint0 : ∫ z : Vec3, radialMarginal1D η0 (s - z 0) ∂(μZ 0) = 0 := by
          refine integral_eq_zero_of_ae ?_
          have hae : ∀ᵐ z ∂(μZ 0), z ∈ Metric.closedBall (0 : Vec3) H := by
            rw [ae_iff]; convert hμZ_supp 0 using 1
          filter_upwards [hae] with z hz
          simp only [Metric.mem_closedBall, dist_zero_right] at hz
          have hz0 : |z 0| ≤ H := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0) hz
          have hge : L + δ0 ≤ |s - z 0| := by
            have := le_abs_self (s - z 0)
            have := (abs_le.mp hz0).2
            linarith
          exact hp_supp _ hge
        rw [hint0, mul_zero, mul_zero]
      have hmix_zero : ∀ (lam : Fin K → ℝ) (vel : Fin K → Measure Vec3),
          (∀ᵐ p ∂(finiteMixture lam vel), ∀ α' δ',
            Real.sqrt T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α' δ'‖ ^ 2) ∧
            Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α' δ'‖ ^ 2) ≤ L + δ0 + H + J) →
          (∫ p : ℝ × Vec3, recoilKernel (s ^ 2) (p.1 * ‖p.2 - c‖ ^ 2) ∂(finiteMixture lam vel)) = 0 := by
        intro lam vel hae
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with p hp
        have hlt : Real.sqrt (p.1 * ‖p.2 - c‖ ^ 2) < s := lt_of_le_of_lt (hp α δ).2 hs_gt
        unfold recoilKernel
        have hnot : ¬(0 < p.1 * ‖p.2 - c‖ ^ 2 ∧ 0 < s ^ 2 ∧ s ^ 2 ≤ p.1 * ‖p.2 - c‖ ^ 2) := by
          rintro ⟨_, _, hle⟩
          have := Real.sqrt_le_sqrt hle
          rw [Real.sqrt_sq hs_pos.le] at this
          linarith
        exact ite_eq_right hnot
      have hae_pos : ∀ᵐ p ∂(finiteMixture (fun i => X (evenPosIdx i)) velPos), ∀ α' δ',
          Real.sqrt T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α' δ'‖ ^ 2) ∧
          Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α' δ'‖ ^ 2) ≤ L + δ0 + H + J := by
        unfold finiteMixture; rw [ae_iff, Measure.finsetSum_apply, Finset.sum_eq_zero_iff]; intro i _
        have hne : evenPosIdx i ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [evenPosIdx] at this
        have h0 := (hcomp_supp (evenPosIdx i) hne).2
        rw [ae_iff] at h0
        have hae_v : velPos i {v : Vec3 | ¬∀ α' δ',
            Real.sqrt T + δ0 ≤ Real.sqrt (X (evenPosIdx i) * ‖v - twoCycleVel cfg α' δ'‖ ^ 2) ∧
            Real.sqrt (X (evenPosIdx i) * ‖v - twoCycleVel cfg α' δ'‖ ^ 2) ≤ L + δ0 + H + J} = 0 := by
          simp only [velPos, Measure.smul_apply, smul_eq_mul, h0, mul_zero]
        have hsub : {p : ℝ × Vec3 | ¬∀ α' δ',
              Real.sqrt T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α' δ'‖ ^ 2) ∧
              Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α' δ'‖ ^ 2) ≤ L + δ0 + H + J} ⊆
            ({X (evenPosIdx i)}ᶜ ×ˢ Set.univ) ∪
            (Set.univ ×ˢ {v : Vec3 | ¬∀ α' δ',
              Real.sqrt T + δ0 ≤ Real.sqrt (X (evenPosIdx i) * ‖v - twoCycleVel cfg α' δ'‖ ^ 2) ∧
              Real.sqrt (X (evenPosIdx i) * ‖v - twoCycleVel cfg α' δ'‖ ^ 2) ≤ L + δ0 + H + J}) := by
          rintro ⟨lam, v⟩ hlv
          by_cases hlam_eq : lam = X (evenPosIdx i)
          · subst hlam_eq; exact Or.inr ⟨trivial, hlv⟩
          · exact Or.inl ⟨hlam_eq, trivial⟩
        refine measure_mono_null hsub (measure_union_null ?_ ?_)
        · rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
        · rw [Measure.prod_prod, hae_v, mul_zero]
      have hae_neg : ∀ᵐ p ∂(finiteMixture (fun i => X (oddNegIdx i)) velNeg), ∀ α' δ',
          Real.sqrt T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α' δ'‖ ^ 2) ∧
          Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α' δ'‖ ^ 2) ≤ L + δ0 + H + J := by
        unfold finiteMixture; rw [ae_iff, Measure.finsetSum_apply, Finset.sum_eq_zero_iff]; intro i _
        have hne : oddNegIdx i ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [oddNegIdx] at this
        have h0 := (hcomp_supp (oddNegIdx i) hne).2
        rw [ae_iff] at h0
        have hae_v : velNeg i {v : Vec3 | ¬∀ α' δ',
            Real.sqrt T + δ0 ≤ Real.sqrt (X (oddNegIdx i) * ‖v - twoCycleVel cfg α' δ'‖ ^ 2) ∧
            Real.sqrt (X (oddNegIdx i) * ‖v - twoCycleVel cfg α' δ'‖ ^ 2) ≤ L + δ0 + H + J} = 0 := by
          simp only [velNeg, Measure.smul_apply, smul_eq_mul, h0, mul_zero]
        have hsub : {p : ℝ × Vec3 | ¬∀ α' δ',
              Real.sqrt T + δ0 ≤ Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α' δ'‖ ^ 2) ∧
              Real.sqrt (p.1 * ‖p.2 - twoCycleVel cfg α' δ'‖ ^ 2) ≤ L + δ0 + H + J} ⊆
            ({X (oddNegIdx i)}ᶜ ×ˢ Set.univ) ∪
            (Set.univ ×ˢ {v : Vec3 | ¬∀ α' δ',
              Real.sqrt T + δ0 ≤ Real.sqrt (X (oddNegIdx i) * ‖v - twoCycleVel cfg α' δ'‖ ^ 2) ∧
              Real.sqrt (X (oddNegIdx i) * ‖v - twoCycleVel cfg α' δ'‖ ^ 2) ≤ L + δ0 + H + J}) := by
          rintro ⟨lam, v⟩ hlv
          by_cases hlam_eq : lam = X (oddNegIdx i)
          · subst hlam_eq; exact Or.inr ⟨trivial, hlv⟩
          · exact Or.inl ⟨hlam_eq, trivial⟩
        refine measure_mono_null hsub (measure_union_null ?_ ?_)
        · rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
        · rw [Measure.prod_prod, hae_v, mul_zero]
      dsimp only [D, recoilSpectrum]
      rw [hB0_zero, hmix_zero _ _ hae_pos, hmix_zero _ _ hae_neg]; ring
    have hMr_nn : 0 ≤ max (Real.sqrt A0) r * ∑ i, Real.sqrt (X i) :=
      mul_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_left _ _))
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    have hmom_main := thm5_recoil_moments_aux m h U L δ0 A0 r (max (Real.sqrt A0) r * ∑ i, Real.sqrt (X i))
      hh hU_pos hL_pos hδ0 hMr_nn η0 hp_smooth hp_supp hp_even hp_int1 (μRhs r) hμRhs_so3 hμRhs_supp D
      (fun E hE => by rw [hD_eq_GL E hE, hGL_eq_GR]) hD_zero_out
    refine ⟨hEq10, fun j hlt => (hmom_main j).1 hlt, (hmom_main m).2 rfl, fun _ => ⟨?_, ?_⟩⟩
    · intro j hj1 hjm
      rw [(hmom_main j).1 hjm, (hmom_main (j - 1)).1 (by omega)]; ring
    · rw [(hmom_main m).2 rfl, (hmom_main (m - 1)).1 (by dsimp only [m]; omega)]; ring

end DarkMatterRotation
