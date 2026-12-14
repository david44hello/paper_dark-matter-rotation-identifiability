/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DarkMatterRotation.Core

/-!
# Type-`B_N` Harish-Chandra `SO(2N+1)` Orbital Integral & Quaternionic Pencil (Section 4.1, Lemma 1)

Proves `DarkMatterRotation.lem1_harish_chandra_quaternionic_pencil`:
1. Determinant identity (Eq. (6)): Jacobi--Trudi bialternant factorization and Cauchy--Binet
   expansion showing `harishChandraH N X Y 0 = 1` and matching `det[j₀(t √(X_i Y_j))]`;
2. Compact odd-orthogonal (`SO(2N+1)`) Harish-Chandra orbital integral (Eq. (7)): proved
   unconditionally in pure Mathlib via the radial Euclidean Laplacian on `𝔰𝔬(2N+1)`, heat-kernel
   harmonic-Gaussian constancy, `W(B_N)` coset concentration as `t → 0⁺`, and `t → +∞` limit;
3. Quaternionic-pencil 3D probability representation & support bound (Lemma 1, Eq. (8)).
-/

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators
open MeasureTheory Filter Topology

/-! ## Part 1: Jacobi--Trudi Bialternant Identity and Cauchy--Binet Expansion (Eq. (6)) -/

section Part1Determinant

/-- Complete homogeneous symmetric polynomial restricted to a subset `S ⊆ Fin N` of variables. -/
private def homogOn {N : ℕ} (S : Finset (Fin N)) (k : ℕ) (X : Fin N → ℝ) : ℝ :=
  ∑ α ∈ (Fintype.piFinset fun _ : Fin N => Finset.range (k + 1)).filter
    (fun α => (∀ i, i ∉ S → α i = 0) ∧ (∑ i : Fin N, α i) = k),
    ∏ i : Fin N, (X i) ^ (α i)

/-- Elementary symmetric polynomial of degree `p` on a subset `S ⊆ Fin N` of variables. -/
private def elemOn {N : ℕ} (S : Finset (Fin N)) (p : ℕ) (X : Fin N → ℝ) : ℝ :=
  ∑ s ∈ S.powersetCard p, ∏ r ∈ s, X r

private lemma homogOn_univ {N : ℕ} (k : ℕ) (X : Fin N → ℝ) :
    homogOn Finset.univ k X = completeHomogSymm N k X := by
  unfold homogOn completeHomogSymm
  congr 1
  ext α
  simp

private lemma homogOn_zero {N : ℕ} (S : Finset (Fin N)) (X : Fin N → ℝ) :
    homogOn S 0 X = 1 := by
  unfold homogOn
  have hfilt :
      ((Fintype.piFinset fun _ : Fin N => Finset.range 1).filter
        (fun α => (∀ i, i ∉ S → α i = 0) ∧ (∑ i : Fin N, α i) = 0)) = {fun _ => 0} := by
    ext α
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
    constructor
    · intro ⟨h1, _, _⟩
      funext i
      have := h1 i
      omega
    · intro h
      subst h
      refine ⟨fun _ => by simp, fun _ _ => rfl, by simp⟩
  rw [hfilt, Finset.sum_singleton]
  simp

private lemma homogOn_empty {N : ℕ} (k : ℕ) (X : Fin N → ℝ) :
    homogOn (∅ : Finset (Fin N)) k X = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; exact homogOn_zero ∅ X
  · unfold homogOn
    apply Finset.sum_eq_zero
    intro α hα
    simp only [Finset.mem_filter] at hα
    have hall0 : ∀ i : Fin N, α i = 0 := fun i => hα.2.1 i (Finset.notMem_empty i)
    have hsum : (∑ i : Fin N, α i) = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
    omega

private lemma elemOn_zero {N : ℕ} (S : Finset (Fin N)) (X : Fin N → ℝ) :
    elemOn S 0 X = 1 := by
  simp [elemOn]

private lemma elemOn_eq_zero_of_gt {N : ℕ} (S : Finset (Fin N)) (p : ℕ) (X : Fin N → ℝ)
    (hp : S.card < p) : elemOn S p X = 0 := by
  unfold elemOn
  rw [Finset.powersetCard_eq_empty.mpr hp, Finset.sum_empty]

private lemma elemOn_insert {N : ℕ} {S : Finset (Fin N)} {r : Fin N} (hr : r ∉ S)
    (p : ℕ) (X : Fin N → ℝ) :
    elemOn (insert r S) p X =
      elemOn S p X + (if p = 0 then 0 else X r * elemOn S (p - 1) X) := by
  cases p with
  | zero => simp [elemOn]
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    unfold elemOn
    rw [Finset.powersetCard_succ_insert hr, Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        have hrs : r ∉ s := fun h => hr ((Finset.mem_powersetCard.mp hs).1 h)
        rw [Finset.prod_insert hrs]
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 : r ∉ s₁ := fun h => hr ((Finset.mem_powersetCard.mp hs₁).1 h)
        have h2 : r ∉ s₂ := fun h => hr ((Finset.mem_powersetCard.mp hs₂).1 h)
        have := congrArg (fun t => Finset.erase t r) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨s, _, rfl⟩
      exact hr ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self r s))

private lemma homogOn_insert {N : ℕ} {S : Finset (Fin N)} {r : Fin N} (hr : r ∉ S)
    (k : ℕ) (X : Fin N → ℝ) :
    homogOn (insert r S) k X =
      homogOn S k X + (if k = 0 then 0 else X r * homogOn (insert r S) (k - 1) X) := by
  cases k with
  | zero => simp [homogOn_zero]
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    unfold homogOn
    set A := (Fintype.piFinset fun _ : Fin N => Finset.range (m + 2)).filter
      (fun α => (∀ i, i ∉ insert r S → α i = 0) ∧ (∑ i : Fin N, α i) = m + 1)
    rw [← Finset.sum_filter_add_sum_filter_not A (fun α => α r = 0)]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext α
      simp only [A, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      constructor
      · intro ⟨⟨h1, h2, h3⟩, hr0⟩
        refine ⟨h1, ?_, h3⟩
        intro i hi
        by_cases hir : i = r
        · subst hir; exact hr0
        · exact h2 i (by simp [Finset.mem_insert, hir, hi])
      · intro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, fun i hi => h2 i (fun h => hi (Finset.mem_insert_of_mem h)), h3⟩, h2 r hr⟩
    · rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun α _ => Function.update α r (α r - 1))
        ?hi ?inj ?surj ?hval
      · intro α hα
        simp only [A, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hα ⊢
        rcases hα with ⟨⟨_, hsupp, hsum⟩, hrne⟩
        have hrpos : 1 ≤ α r := Nat.one_le_iff_ne_zero.mpr hrne
        have hsum_upd : ∑ i : Fin N, Function.update α r (α r - 1) i = m := by
          have h1 := Finset.add_sum_erase (s := Finset.univ)
            (f := Function.update α r (α r - 1)) (Finset.mem_univ r)
          have h2 := Finset.add_sum_erase (s := Finset.univ) (f := α) (Finset.mem_univ r)
          have heq : ∑ i ∈ Finset.univ.erase r, Function.update α r (α r - 1) i =
              ∑ i ∈ Finset.univ.erase r, α i := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [Function.update_self, heq] at h1
          omega
        refine ⟨fun i => ?_, fun i hi => ?_, hsum_upd⟩
        · have hle : Function.update α r (α r - 1) i ≤ m := by
            have := Finset.single_le_sum (f := Function.update α r (α r - 1))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          omega
        · have hir : i ≠ r := fun h => hi (h ▸ Finset.mem_insert_self r S)
          rw [Function.update_of_ne hir]
          exact hsupp i hi
      · intro α₁ hα₁ α₂ hα₂ heq
        simp only [A, Finset.mem_filter] at hα₁ hα₂
        funext i
        by_cases hir : i = r
        · subst hir
          have h := congrFun heq i
          simp only [Function.update_self] at h
          omega
        · have h := congrFun heq i
          simpa [Function.update_of_ne hir] using h
      · intro β hβ
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hβ
        rcases hβ with ⟨_, hsupp, hsum⟩
        refine ⟨Function.update β r (β r + 1), ?_, ?_⟩
        · simp only [A, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          have hsum_upd : ∑ i : Fin N, Function.update β r (β r + 1) i = m + 1 := by
            have h1 := Finset.add_sum_erase (s := Finset.univ)
              (f := Function.update β r (β r + 1)) (Finset.mem_univ r)
            have h2 := Finset.add_sum_erase (s := Finset.univ) (f := β) (Finset.mem_univ r)
            have heq : ∑ i ∈ Finset.univ.erase r, Function.update β r (β r + 1) i =
                ∑ i ∈ Finset.univ.erase r, β i := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
            rw [Function.update_self, heq] at h1
            omega
          refine ⟨⟨fun i => ?_, fun i hi => ?_, hsum_upd⟩, by simp⟩
          · have hle : Function.update β r (β r + 1) i ≤ m + 1 := by
              have := Finset.single_le_sum (f := Function.update β r (β r + 1))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            omega
          · have hir : i ≠ r := fun h => hi (h ▸ Finset.mem_insert_self r S)
            rw [Function.update_of_ne hir]
            exact hsupp i hi
        · funext i
          by_cases hir : i = r
          · subst hir; simp
          · simp [Function.update_of_ne hir]
      · intro α hα
        simp only [A, Finset.mem_filter] at hα
        have hrpos : 1 ≤ α r := Nat.one_le_iff_ne_zero.mpr hα.2
        rw [← Finset.mul_prod_erase Finset.univ (fun i => (X i) ^ (α i)) (Finset.mem_univ r),
          ← Finset.mul_prod_erase Finset.univ
            (fun i => (X i) ^ (Function.update α r (α r - 1) i)) (Finset.mem_univ r)]
        have hprod : ∏ i ∈ Finset.univ.erase r, (X i) ^ (Function.update α r (α r - 1) i) =
            ∏ i ∈ Finset.univ.erase r, (X i) ^ (α i) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [Function.update_self, hprod, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hrpos]

private lemma elem_homog_ortho {N : ℕ} (S : Finset (Fin N)) (X : Fin N → ℝ) :
    ∀ m : ℕ,
      (∑ p ∈ Finset.range (m + 1), (-1 : ℝ) ^ p * elemOn S p X * homogOn S (m - p) X) =
        if m = 0 then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro m
    cases m with
    | zero => simp [elemOn_zero, homogOn_zero]
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false]
      apply Finset.sum_eq_zero
      intro p hp
      cases p with
      | zero => simp [homogOn_empty]
      | succ p' =>
        rw [elemOn_eq_zero_of_gt ∅ (p' + 1) X (by simp)]
        ring
  | insert r S hr ih =>
    intro m
    cases m with
    | zero => simp [elemOn_zero, homogOn_zero]
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false]
      have hsplit :
          (∑ p ∈ Finset.range (k + 2),
            (-1 : ℝ) ^ p * elemOn (insert r S) p X * homogOn (insert r S) (k + 1 - p) X) =
          (∑ p ∈ Finset.range (k + 2),
            (-1 : ℝ) ^ p * elemOn S p X * homogOn (insert r S) (k + 1 - p) X) +
          (∑ p ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (p + 1) * (X r * elemOn S p X) * homogOn (insert r S) (k - p) X) := by
        have h1 : ∀ p ∈ Finset.range (k + 2),
            (-1 : ℝ) ^ p * elemOn (insert r S) p X * homogOn (insert r S) (k + 1 - p) X =
            (-1 : ℝ) ^ p * elemOn S p X * homogOn (insert r S) (k + 1 - p) X +
            (if p = 0 then 0 else
              (-1 : ℝ) ^ p * (X r * elemOn S (p - 1) X) * homogOn (insert r S) (k + 1 - p) X) := by
          intro p _
          rw [elemOn_insert hr p X]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_range_succ']
        simp only [ite_true, add_zero]
        apply Finset.sum_congr rfl
        intro p _
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have hsub : k + 1 - (p + 1) = k - p := by omega
        rw [hsub]
      rw [hsplit]
      -- Combine term p = 0..k with (-1)^{p+1} X r term; last term p = k+1 has homogOn 0 = 1
      rw [Finset.sum_range_succ (f := fun p =>
        (-1 : ℝ) ^ p * elemOn S p X * homogOn (insert r S) (k + 1 - p) X) (k + 1)]
      have hcomb :
          (∑ p ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ p * elemOn S p X * homogOn (insert r S) (k + 1 - p) X) +
          (∑ p ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (p + 1) * (X r * elemOn S p X) * homogOn (insert r S) (k - p) X) =
          ∑ p ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ p * elemOn S p X * homogOn S (k + 1 - p) X := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        have hp_le : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hne : k + 1 - p ≠ 0 := by omega
        have hsub : k + 1 - p - 1 = k - p := by omega
        have hhi := homogOn_insert hr (k + 1 - p) X
        rw [ite_eq_right_iff.mpr (fun hc => (hne hc).elim), hsub] at hhi
        rw [hhi, pow_succ]
        ring
      have hlast :
          (-1 : ℝ) ^ (k + 1) * elemOn S (k + 1) X * homogOn (insert r S) (k + 1 - (k + 1)) X =
          (-1 : ℝ) ^ (k + 1) * elemOn S (k + 1) X * homogOn S (k + 1 - (k + 1)) X := by
        simp [homogOn_zero]
      have htot := ih (k + 1)
      simp only [Nat.succ_ne_zero, ite_false] at htot
      rw [Finset.sum_range_succ] at htot
      linarith

private lemma homogOn_insert_geom {N : ℕ} {S : Finset (Fin N)} {r : Fin N} (hr : r ∉ S)
    (k : ℕ) (X : Fin N → ℝ) :
    homogOn (insert r S) k X =
      ∑ b ∈ Finset.range (k + 1), (X r) ^ b * homogOn S (k - b) X := by
  induction k with
  | zero => simp [homogOn_zero]
  | succ m ih =>
    rw [homogOn_insert hr (m + 1) X]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero]
    rw [Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    have hsub : m + 1 - (b + 1) = m - b := by omega
    rw [hsub, pow_succ', mul_assoc]

private lemma completeHomog_elem_excl_eq_pow {N : ℕ} (X : Fin N → ℝ) (i : Fin N) (a : ℕ) :
    (∑ p : Fin N,
      (if p.1 ≤ a then completeHomogSymm N (a - p.1) X else 0) *
        ((-1 : ℝ) ^ p.1 * elemOn (Finset.univ.erase i) p.1 X)) = (X i) ^ a := by
  set S := Finset.univ.erase i
  have hS_ins : insert i S = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
  have hiS : i ∉ S := Finset.notMem_erase i Finset.univ
  have hS_card : S.card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hsum_range :
      (∑ p : Fin N,
        (if p.1 ≤ a then completeHomogSymm N (a - p.1) X else 0) *
          ((-1 : ℝ) ^ p.1 * elemOn S p.1 X)) =
      ∑ p ∈ Finset.range (a + 1),
        completeHomogSymm N (a - p) X * ((-1 : ℝ) ^ p * elemOn S p X) := by
    rw [Fin.sum_univ_eq_sum_range (fun p =>
      (if p ≤ a then completeHomogSymm N (a - p) X else 0) *
        ((-1 : ℝ) ^ p * elemOn S p X)) N]
    by_cases hNa : N ≤ a + 1
    · rw [← Finset.sum_subset (Finset.range_mono hNa)]
      · apply Finset.sum_congr rfl
        intro p hp
        have hpa : p ≤ a := by
          have := Finset.mem_range.mp hp
          omega
        simp [hpa]
      · intro p hp hnot
        have hgt : S.card < p := by
          have hN : 1 ≤ N := by have := i.2; omega
          have h1 : p < a + 1 := Finset.mem_range.mp hp
          have h2 : N ≤ p := not_lt.mp (by simpa [Finset.mem_range] using hnot)
          omega
        rw [elemOn_eq_zero_of_gt S p X hgt]
        ring
    · have haN : a + 1 ≤ N := by omega
      rw [← Finset.sum_subset (Finset.range_mono haN)]
      · apply Finset.sum_congr rfl
        intro p hp
        have hpa : p ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        simp [hpa]
      · intro p _ hnot
        have hgt : ¬ p ≤ a := by
          have h2 : a + 1 ≤ p := not_lt.mp (by simpa [Finset.mem_range] using hnot)
          omega
        simp [hgt]
  rw [hsum_range]
  have hexp : ∀ p ∈ Finset.range (a + 1),
      completeHomogSymm N (a - p) X =
        ∑ b ∈ Finset.range (a + 1),
          if b ≤ a - p then (X i) ^ b * homogOn S (a - p - b) X else 0 := by
    intro p hp
    rw [← homogOn_univ, ← hS_ins, homogOn_insert_geom hiS (a - p) X]
    have hsub : a - p + 1 ≤ a + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hsub)]
    · apply Finset.sum_congr rfl
      intro b hb
      have hble : b ≤ a - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      simp [hble]
    · intro b _ hnot
      have hgt : ¬ b ≤ a - p := by
        have h2 : a - p + 1 ≤ b := not_lt.mp (by simpa [Finset.mem_range] using hnot)
        omega
      simp [hgt]
  calc
    (∑ p ∈ Finset.range (a + 1),
      completeHomogSymm N (a - p) X * ((-1 : ℝ) ^ p * elemOn S p X))
        = ∑ p ∈ Finset.range (a + 1),
            (∑ b ∈ Finset.range (a + 1),
              (if b ≤ a - p then (X i) ^ b * homogOn S (a - p - b) X else 0) *
                ((-1 : ℝ) ^ p * elemOn S p X)) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [hexp p hp, Finset.sum_mul]
    _ = ∑ b ∈ Finset.range (a + 1),
          (X i) ^ b *
            (∑ p ∈ Finset.range (a - b + 1),
              (-1 : ℝ) ^ p * elemOn S p X * homogOn S (a - b - p) X) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b hb
          have hba : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [Finset.mul_sum]
          have hsub : a - b + 1 ≤ a + 1 := by omega
          rw [← Finset.sum_subset (Finset.range_mono hsub)]
          · apply Finset.sum_congr rfl
            intro p hp
            have hple : p ≤ a - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hble : b ≤ a - p := by omega
            have hsub2 : a - p - b = a - b - p := by omega
            rw [ite_eq_left_iff.mpr (fun h => (h hble).elim), hsub2]
            ring
          · intro p hp hnot
            have hgt : ¬ b ≤ a - p := by
              have h1 : p < a + 1 := Finset.mem_range.mp hp
              have h2 : a - b + 1 ≤ p := not_lt.mp (by simpa [Finset.mem_range] using hnot)
              omega
            simp [hgt]
    _ = ∑ b ∈ Finset.range (a + 1), (X i) ^ b * (if a - b = 0 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [elem_homog_ortho S X (a - b)]
    _ = (X i) ^ a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b hb hba
            have hlt : b < a := by
              have := Finset.mem_range.mp hb
              omega
            have hne : a - b ≠ 0 := by omega
            simp [hne]
          · intro ha
            exact (ha (Finset.mem_range.mpr (Nat.lt_succ_self a))).elim

private lemma schurPoly_zero (N : ℕ) (X : Fin N → ℝ) :
    schurPoly N (fun _ => 0) X = 1 := by
  unfold schurPoly
  set M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j : Fin N =>
    let idx : ℤ := ((0 : ℕ) : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
    if 0 ≤ idx then completeHomogSymm N idx.toNat X else 0
  have hUT : M.BlockTriangular id := by
    intro i j hij
    have hlt : j.1 < i.1 := hij
    simp only [M, Matrix.of_apply, Nat.cast_zero, zero_sub]
    split_ifs with h
    · omega
    · rfl
  change M.det = 1
  rw [Matrix.det_of_isUpperTriangular hUT]
  apply Finset.prod_eq_one
  intro i _
  have h0 : ((0 : ℕ) : ℤ) - (i.1 : ℤ) + (i.1 : ℤ) = 0 := by omega
  simp only [M, Matrix.of_apply, h0, le_refl, ↓reduceIte, Int.toNat_zero]
  rw [← homogOn_univ, homogOn_zero]

/-- Classical Jacobi--Trudi bialternant identity:
`det [X_i^{μ_r + N - 1 - r}] = sign(revPerm) · V(X) · s_μ(X)`. -/
private lemma jacobi_trudi_bialternant (N : ℕ) (μ : Fin N → ℕ) (X : Fin N → ℝ) :
    Matrix.det (Matrix.of fun r i : Fin N => (X i) ^ (μ r + (N - 1 - r.1))) =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ) *
        vandermondeProd N X * schurPoly N μ X := by
  let Hmat (ν : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r p : Fin N =>
    if p.1 ≤ ν r + (N - 1 - r.1) then completeHomogSymm N (ν r + (N - 1 - r.1) - p.1) X else 0
  let Emat : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun p i : Fin N =>
    (-1 : ℝ) ^ p.1 * elemOn (Finset.univ.erase i) p.1 X
  have hmul : ∀ ν : Fin N → ℕ,
      Hmat ν * Emat = Matrix.of fun r i : Fin N => (X i) ^ (ν r + (N - 1 - r.1)) := by
    intro ν
    ext r i
    rw [Matrix.mul_apply]
    simpa [Hmat, Emat] using completeHomog_elem_excl_eq_pow X i (ν r + (N - 1 - r.1))
  have hH_det : ∀ ν : Fin N → ℕ,
      (Hmat ν).det =
        ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ) * schurPoly N ν X := by
    intro ν
    unfold schurPoly
    set Smat : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j : Fin N =>
      let idx : ℤ := (ν i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
      if 0 ≤ idx then completeHomogSymm N idx.toNat X else 0
    have hsub : Hmat ν = Smat.submatrix id Fin.revPerm := by
      ext r p
      simp only [Hmat, Smat, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply,
        Fin.val_rev]
      have hidx : ((ν r : ℤ) - (r.1 : ℤ) + ((N - (p.1 + 1) : ℕ) : ℤ)) =
          ((ν r + (N - 1 - r.1) : ℕ) : ℤ) - (p.1 : ℤ) := by
        have hr : r.1 < N := r.2
        have hp : p.1 < N := p.2
        omega
      rw [hidx]
      by_cases hle : p.1 ≤ ν r + (N - 1 - r.1)
      · have h0 : 0 ≤ ((ν r + (N - 1 - r.1) : ℕ) : ℤ) - (p.1 : ℤ) := by omega
        have htoNat : (((ν r + (N - 1 - r.1) : ℕ) : ℤ) - (p.1 : ℤ)).toNat =
            ν r + (N - 1 - r.1) - p.1 := by omega
        rw [ite_eq_left_iff.mpr (fun h => (h hle).elim),
          ite_eq_left_iff.mpr (fun h => (h h0).elim), htoNat]
      · have h0 : ¬ (0 : ℤ) ≤ ((ν r + (N - 1 - r.1) : ℕ) : ℤ) - (p.1 : ℤ) := by omega
        rw [ite_eq_right_iff.mpr (fun h => (hle h).elim),
          ite_eq_right_iff.mpr (fun h => (h0 h).elim)]
    rw [hsub, Matrix.det_permute' Fin.revPerm Smat]
  have hE_det : Emat.det = vandermondeProd N X := by
    have h0 := congrArg Matrix.det (hmul (fun _ => 0))
    rw [Matrix.det_mul, hH_det, schurPoly_zero, mul_one] at h0
    have hV : Matrix.det (Matrix.of fun r i : Fin N => (X i) ^ (0 + (N - 1 - r.1))) =
        ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ) * vandermondeProd N X := by
      have hsub : (Matrix.of fun r i : Fin N => (X i) ^ (0 + (N - 1 - r.1))) =
          ((Matrix.vandermonde X).transpose).submatrix Fin.revPerm id := by
        ext r i
        simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
          Matrix.vandermonde_apply, id_eq, Fin.revPerm_apply, Fin.val_rev, zero_add]
        congr 1
        omega
      rw [hsub, Matrix.det_permute Fin.revPerm (Matrix.vandermonde X).transpose,
        Matrix.det_transpose, Matrix.det_vandermonde]
      simp only [vandermondeProd]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr _ (fun _ _ => rfl)
      ext j
      simp [Finset.mem_Ioi]
    rw [hV] at h0
    have hsign_sq : (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ)) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N))) with h | h <;>
        simp [h]
    have hsign_ne : (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ)) ≠ 0 := by
      intro hz; rw [hz] at hsign_sq; norm_num at hsign_sq
    exact mul_left_cancel₀ hsign_ne h0
  have hfinal := congrArg Matrix.det (hmul μ)
  rw [Matrix.det_mul, hH_det, hE_det] at hfinal
  linarith

private lemma sincJ0_hasSum (t x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasSum (fun a : ℕ => ((-t ^ 2) ^ a / (Nat.factorial (2 * a + 1) : ℝ)) * x ^ a * y ^ a)
      (sincJ0 (t * Real.sqrt (x * y))) := by
  set u : ℝ := t * Real.sqrt (x * y)
  have hu_sq : u ^ 2 = t ^ 2 * x * y := by
    simp only [u, mul_pow, Real.sq_sqrt (mul_nonneg hx hy)]
    ring
  have hterm : ∀ a : ℕ,
      ((-t ^ 2) ^ a / (Nat.factorial (2 * a + 1) : ℝ)) * x ^ a * y ^ a =
      ((-1 : ℝ) ^ a * u ^ (2 * a)) / (Nat.factorial (2 * a + 1) : ℝ) := by
    intro a
    rw [pow_mul, hu_sq]
    have : (-t ^ 2) ^ a * x ^ a * y ^ a = (-1 : ℝ) ^ a * (t ^ 2 * x * y) ^ a := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow, mul_pow]
      ring
    ring_nf at this ⊢
  simp_rw [hterm]
  by_cases hu0 : u = 0
  · simp only [sincJ0, hu0, ↓reduceIte]
    have h0 : ∀ a : ℕ, ((-1 : ℝ) ^ a * (0 : ℝ) ^ (2 * a)) / (Nat.factorial (2 * a + 1) : ℝ) =
        if a = 0 then 1 else 0 := by
      intro a
      cases a with
      | zero => simp
      | succ k => simp
    simp_rw [h0]
    exact hasSum_ite_eq 0 1
  · simp only [sincJ0, hu0, ↓reduceIte]
    have hsin : HasSum (fun a : ℕ =>
        (-1 : ℝ) ^ a * u ^ (2 * a + 1) / (Nat.factorial (2 * a + 1) : ℝ)) (Real.sin u) := by
      simpa [Real.sin_eq_tsum] using Real.hasSum_sin u
    have hdiv := hsin.div_const u
    refine hdiv.congr_fun (fun a => ?_)
    rw [pow_succ]
    field_simp [hu0]

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hps (le_trans hfa hfga)

/-- Upper bound `|schurPoly N μ X| ≤ C_N · (M + 1)^{|μ|}` via the Jacobi--Trudi determinant. -/
private lemma completeHomogSymm_abs_le {N : ℕ} (k : ℕ) (X : Fin N → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hX : ∀ i, |X i| ≤ M) :
    |completeHomogSymm N k X| ≤ ((k + 1 : ℝ) ^ N) * M ^ k := by
  unfold completeHomogSymm
  calc
    |∑ α ∈ (Fintype.piFinset fun _ : Fin N => Finset.range (k + 1)).filter
        (fun α => (∑ i : Fin N, α i) = k), ∏ i : Fin N, (X i) ^ (α i)|
        ≤ ∑ α ∈ (Fintype.piFinset fun _ : Fin N => Finset.range (k + 1)).filter
            (fun α => (∑ i : Fin N, α i) = k), |∏ i : Fin N, (X i) ^ (α i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α ∈ (Fintype.piFinset fun _ : Fin N => Finset.range (k + 1)).filter
            (fun α => (∑ i : Fin N, α i) = k), M ^ k := by
          apply Finset.sum_le_sum
          intro α hα
          have hsum : ∑ i : Fin N, α i = k := (Finset.mem_filter.mp hα).2
          rw [Finset.abs_prod]
          calc
            ∏ i : Fin N, |(X i) ^ (α i)| = ∏ i : Fin N, |X i| ^ (α i) := by
              apply Finset.prod_congr rfl; intro i _; exact abs_pow (X i) (α i)
            _ ≤ ∏ i : Fin N, M ^ (α i) :=
              finset_prod_le_prod_real Finset.univ (fun i => |X i| ^ (α i)) (fun i => M ^ (α i))
                (fun i _ => pow_nonneg (abs_nonneg _) _)
                (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hX i) _)
            _ = M ^ (∑ i : Fin N, α i) := by rw [Finset.prod_pow_eq_pow_sum]
            _ = M ^ k := by rw [hsum]
    _ ≤ ((Fintype.piFinset fun _ : Fin N => Finset.range (k + 1)).card : ℝ) * M ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hM k)
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = ((k + 1 : ℝ) ^ N) * M ^ k := by
          simp [Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]

private lemma harishChandraH_zero (N : ℕ) (X Y : Fin N → ℝ) :
    harishChandraH N X Y 0 = 1 := by
  unfold harishChandraH
  let μ0 : Partition N := ⟨fun _ => 0, fun _ _ _ => le_refl 0⟩
  have hterm : ∀ μ : Partition N,
      (∏ r : Fin N,
        ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
          (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ))) *
      ((-(0 : ℝ) ^ 2) ^ (∑ r : Fin N, μ.1 r)) *
      schurPoly N μ.1 X * schurPoly N μ.1 Y =
      if μ = μ0 then 1 else 0 := by
    intro μ
    by_cases hμ : μ = μ0
    · subst hμ
      simp only [μ0, ↓reduceIte, zero_add, Finset.sum_const_zero, pow_zero, mul_one,
        schurPoly_zero]
      have hprod : (∏ r : Fin N,
          ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
            (Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ))) = 1 := by
        apply Finset.prod_eq_one
        intro r _
        have hne : (Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        exact div_self hne
      rw [hprod]
    · have hsum_ne : ∑ r : Fin N, μ.1 r ≠ 0 := by
        intro hz
        apply hμ
        apply Subtype.ext
        funext r
        have := Finset.sum_eq_zero_iff.mp hz r (Finset.mem_univ r)
        exact this
      simp only [hμ, ↓reduceIte, sq, mul_zero, neg_zero, zero_pow hsum_ne, mul_zero, zero_mul]
  simp_rw [hterm]
  exact tsum_ite_eq μ0 1

private lemma summable_fin_prod_nonneg :
    ∀ (N : ℕ) (f : Fin N → ℕ → ℝ),
      (∀ i a, 0 ≤ f i a) → (∀ i, Summable (f i)) →
      Summable (fun a : Fin N → ℕ => ∏ i : Fin N, f i (a i)) := by
  intro N
  induction N with
  | zero =>
    intro f _ _
    exact (hasSum_fintype _).summable
  | succ N ih =>
    intro f hnn hsumm
    let e : (ℕ × (Fin N → ℕ)) ≃ (Fin (N + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (N + 1) => ℕ)
    rw [← e.summable_iff]
    have hEq : ((fun a : Fin (N + 1) → ℕ => ∏ i : Fin (N + 1), f i (a i)) ∘ e) =
        fun p : ℕ × (Fin N → ℕ) => f 0 p.1 * ∏ i : Fin N, f i.succ (p.2 i) := by
      funext ⟨a0, a'⟩
      simp only [Function.comp_apply, e, Fin.consEquiv_apply]
      rw [Fin.prod_univ_succ]
      simp [Fin.cons_zero, Fin.cons_succ]
    rw [hEq]
    let g0 : ℕ → ℝ := f 0
    let g1 : (Fin N → ℕ) → ℝ := fun a' => ∏ i : Fin N, f i.succ (a' i)
    have htail : Summable g1 :=
      ih (fun i => f i.succ) (fun i => hnn i.succ) (fun i => hsumm i.succ)
    exact Summable.mul_of_nonneg (f := g0) (g := g1) (hsumm 0) htail (hnn 0)
      (fun a' => Finset.prod_nonneg (fun i _ => hnn i.succ (a' i)))

private lemma tsum_fin_prod :
    ∀ (N : ℕ) (f : Fin N → ℕ → ℝ),
      (∀ i, Summable (fun a => ‖f i a‖)) →
      (∑' a : Fin N → ℕ, ∏ i : Fin N, f i (a i)) = ∏ i : Fin N, ∑' a : ℕ, f i a := by
  intro N
  induction N with
  | zero =>
    intro f _
    simp
  | succ N ih =>
    intro f hnorm
    let e : (ℕ × (Fin N → ℕ)) ≃ (Fin (N + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (N + 1) => ℕ)
    rw [← e.tsum_eq]
    have hEq : (fun p : ℕ × (Fin N → ℕ) => ∏ i : Fin (N + 1), f i (e p i)) =
        fun p => f 0 p.1 * ∏ i : Fin N, f i.succ (p.2 i) := by
      funext ⟨a0, a'⟩
      simp only [e, Fin.consEquiv_apply]
      rw [Fin.prod_univ_succ]
      simp [Fin.cons_zero, Fin.cons_succ]
    rw [hEq, Fin.prod_univ_succ, ← ih (fun i => f i.succ) (fun i => hnorm i.succ)]
    let g0 : ℕ → ℝ := f 0
    let g1 : (Fin N → ℕ) → ℝ := fun a' => ∏ i : Fin N, f i.succ (a' i)
    have h0 : Summable g0 := (hnorm 0).of_norm
    have htail_norm : Summable (fun a' : Fin N → ℕ => ‖g1 a'‖) := by
      have hrew : (fun a' : Fin N → ℕ => ‖g1 a'‖) =
          fun a' => ∏ i : Fin N, ‖f i.succ (a' i)‖ := by
        funext a'; simp [g1, Real.norm_eq_abs]
      rw [hrew]
      exact summable_fin_prod_nonneg N (fun i a => ‖f i.succ a‖) (fun _ _ => norm_nonneg _)
        (fun i => hnorm i.succ)
    have hmul_norm : Summable (fun p : ℕ × (Fin N → ℕ) => ‖g0 p.1‖ * ‖g1 p.2‖) :=
      Summable.mul_of_nonneg (f := fun n => ‖g0 n‖) (g := fun a' => ‖g1 a'‖)
        (hnorm 0) htail_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hmul : Summable (fun p : ℕ × (Fin N → ℕ) => g0 p.1 * g1 p.2) :=
      Summable.of_norm_bounded hmul_norm (fun p => by rw [norm_mul])
    rw [Summable.tsum_prod hmul]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right]

private def strictDecOfPart {N : ℕ} (μ : Partition N) (r : Fin N) : ℕ :=
  μ.1 r + (N - 1 - r.1)

private lemma strictDecOfPart_strictAnti {N : ℕ} (μ : Partition N) :
    StrictAnti (strictDecOfPart μ) := by
  intro i j hij
  have hμ : μ.1 j ≤ μ.1 i := μ.2 (le_of_lt hij)
  have hi : i.1 < N := i.2
  have hj : j.1 < N := j.2
  have hij' : i.1 < j.1 := hij
  simp only [strictDecOfPart]
  omega

private def partPermMap (N : ℕ) (p : Partition N × Equiv.Perm (Fin N)) (j : Fin N) : ℕ :=
  strictDecOfPart p.1 (p.2 j)

private lemma partPermMap_injective (N : ℕ) : Function.Injective (partPermMap N) := by
  intro ⟨μ₁, τ₁⟩ ⟨μ₂, τ₂⟩ heq
  have hrange : Set.range (strictDecOfPart μ₁) = Set.range (strictDecOfPart μ₂) := by
    ext m
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨τ₂ (τ₁⁻¹ r), ?_⟩
      have h := congrFun heq (τ₁⁻¹ r)
      simpa [partPermMap] using h.symm
    · rintro ⟨r, rfl⟩
      refine ⟨τ₁ (τ₂⁻¹ r), ?_⟩
      have h := congrFun heq (τ₂⁻¹ r)
      simpa [partPermMap] using h
  have hsd_eq : strictDecOfPart μ₁ = strictDecOfPart μ₂ := by
    have hinc₁ : StrictMono (fun r : Fin N => strictDecOfPart μ₁ (Fin.rev r)) :=
      fun i j hij => strictDecOfPart_strictAnti μ₁ (Fin.rev_lt_rev.mpr hij)
    have hinc₂ : StrictMono (fun r : Fin N => strictDecOfPart μ₂ (Fin.rev r)) :=
      fun i j hij => strictDecOfPart_strictAnti μ₂ (Fin.rev_lt_rev.mpr hij)
    have himg : Finset.univ.image (fun r : Fin N => strictDecOfPart μ₁ (Fin.rev r)) =
        Finset.univ.image (fun r : Fin N => strictDecOfPart μ₂ (Fin.rev r)) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩
        have hm : strictDecOfPart μ₁ (Fin.rev r) ∈ Set.range (strictDecOfPart μ₂) := by
          rw [← hrange]; exact ⟨Fin.rev r, rfl⟩
        rcases hm with ⟨r', hr'⟩
        exact ⟨Fin.rev r', by simpa [Fin.rev_rev] using hr'⟩
      · rintro ⟨r, rfl⟩
        have hm : strictDecOfPart μ₂ (Fin.rev r) ∈ Set.range (strictDecOfPart μ₁) := by
          rw [hrange]; exact ⟨Fin.rev r, rfl⟩
        rcases hm with ⟨r', hr'⟩
        exact ⟨Fin.rev r', by simpa [Fin.rev_rev] using hr'⟩
    have hrev_eq : (fun r : Fin N => strictDecOfPart μ₁ (Fin.rev r)) =
        (fun r : Fin N => strictDecOfPart μ₂ (Fin.rev r)) := by
      have haux : ∀ k : ℕ, ∀ (hk : k < N),
          strictDecOfPart μ₁ (Fin.rev ⟨k, hk⟩) = strictDecOfPart μ₂ (Fin.rev ⟨k, hk⟩) := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          have hmem1 : strictDecOfPart μ₁ (Fin.rev ⟨k, hk⟩) ∈
              Finset.univ.image (fun r : Fin N => strictDecOfPart μ₂ (Fin.rev r)) := by
            rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rcases Finset.mem_image.mp hmem1 with ⟨r₂, _, hr₂⟩
          have hr₂_ge : k ≤ r₂.1 := by
            by_contra hlt; push Not at hlt
            have hprev := ih r₂.1 hlt r₂.2
            have heq : strictDecOfPart μ₁ (Fin.rev ⟨k, hk⟩) = strictDecOfPart μ₁ (Fin.rev r₂) := by
              rw [← hr₂, ← hprev]
            have := hinc₁.injective heq
            have : k = r₂.1 := congrArg Fin.val this
            omega
          have hle1 : strictDecOfPart μ₂ (Fin.rev ⟨k, hk⟩) ≤ strictDecOfPart μ₁ (Fin.rev ⟨k, hk⟩) := by
            rw [← hr₂]
            exact hinc₂.monotone (show (⟨k, hk⟩ : Fin N) ≤ r₂ from hr₂_ge)
          have hmem2 : strictDecOfPart μ₂ (Fin.rev ⟨k, hk⟩) ∈
              Finset.univ.image (fun r : Fin N => strictDecOfPart μ₁ (Fin.rev r)) := by
            rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rcases Finset.mem_image.mp hmem2 with ⟨r₁, _, hr₁⟩
          have hr₁_ge : k ≤ r₁.1 := by
            by_contra hlt; push Not at hlt
            have hprev := ih r₁.1 hlt r₁.2
            have heq : strictDecOfPart μ₂ (Fin.rev ⟨k, hk⟩) = strictDecOfPart μ₂ (Fin.rev r₁) := by
              rw [← hr₁, hprev]
            have := hinc₂.injective heq
            have : k = r₁.1 := congrArg Fin.val this
            omega
          have hle2 : strictDecOfPart μ₁ (Fin.rev ⟨k, hk⟩) ≤ strictDecOfPart μ₂ (Fin.rev ⟨k, hk⟩) := by
            rw [← hr₁]
            exact hinc₁.monotone (show (⟨k, hk⟩ : Fin N) ≤ r₁ from hr₁_ge)
          omega
      funext r
      exact haux r.1 r.2
    funext r
    have := congrFun hrev_eq (Fin.rev r)
    simpa [Fin.rev_rev] using this
  have hμ_eq : μ₁ = μ₂ := by
    apply Subtype.ext; funext r
    have := congrFun hsd_eq r
    simp only [strictDecOfPart] at this
    omega
  subst hμ_eq
  have hτ_eq : τ₁ = τ₂ := by
    ext j
    have := congrFun heq j
    exact congrArg Fin.val ((strictDecOfPart_strictAnti μ₁).injective this)
  subst hτ_eq
  rfl

private lemma mem_range_partPermMap_of_injective {N : ℕ} {a : Fin N → ℕ}
    (hinj : Function.Injective a) : a ∈ Set.range (partPermMap N) := by
  let s : Finset ℕ := Finset.univ.image a
  have hcard : s.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin N ↪o ℕ := s.orderEmbOfFin hcard
  let d : Fin N → ℕ := fun r => emb (Fin.rev r)
  have hinc_step : ∀ u v : Fin N, u ≤ v → emb u + (v.1 - u.1) ≤ emb v := by
    intro u v huv
    obtain ⟨k, hk⟩ : ∃ k, v.1 = u.1 + k := ⟨v.1 - u.1, by omega⟩
    induction k generalizing v with
    | zero =>
      have : u = v := Fin.ext (by omega)
      subst this; simp
    | succ k' ih =>
      have hv' : u.1 + k' < N := by omega
      let v' : Fin N := ⟨u.1 + k', hv'⟩
      have h1 := ih v' (by change u.1 ≤ u.1 + k'; omega) rfl
      have hlt : emb v' < emb v := emb.strictMono (by change u.1 + k' < v.1; omega)
      have hsub : v'.1 - u.1 = k' := by change u.1 + k' - u.1 = k'; omega
      omega
  have hd_ge : ∀ r : Fin N, N - 1 - r.1 ≤ d r := by
    intro r
    have hN : 0 < N := by have := r.2; omega
    have h0 : (⟨0, hN⟩ : Fin N) ≤ Fin.rev r := Nat.zero_le _
    have hstep := hinc_step ⟨0, hN⟩ (Fin.rev r) h0
    simp only [Fin.val_rev, Nat.sub_zero, d] at hstep ⊢
    omega
  let μ : Partition N := ⟨fun r => d r - (N - 1 - r.1), fun i j hij => by
    have hrev := hinc_step (Fin.rev j) (Fin.rev i) (Fin.rev_le_rev.mpr hij)
    have hsub : (Fin.rev i).1 - (Fin.rev j).1 = j.1 - i.1 := by
      simp only [Fin.val_rev]; omega
    have hi := hd_ge i
    have hj := hd_ge j
    change d j - (N - 1 - j.1) ≤ d i - (N - 1 - i.1)
    simp only [d, hsub] at hrev hi hj ⊢
    omega⟩
  have hsd : strictDecOfPart μ = d := by
    funext r
    simp only [strictDecOfPart, μ]
    exact Nat.sub_add_cancel (hd_ge r)
  have hsurj : ∀ j : Fin N, ∃ r : Fin N, d r = a j := by
    intro j
    have hmem : a j ∈ (s : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_univ j))
    rw [← Finset.range_orderEmbOfFin s hcard] at hmem
    rcases Set.mem_range.mp hmem with ⟨k, hk⟩
    exact ⟨Fin.rev k, by simpa [d, Fin.rev_rev] using hk⟩
  let τfun : Fin N → Fin N := fun j => Classical.choose (hsurj j)
  have hτ_spec : ∀ j : Fin N, d (τfun j) = a j := fun j => Classical.choose_spec (hsurj j)
  have hτ_inj : Function.Injective τfun := by
    intro j₁ j₂ heq
    apply hinj
    rw [← hτ_spec j₁, ← hτ_spec j₂, heq]
  let τ : Equiv.Perm (Fin N) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
  refine ⟨(μ, τ), ?_⟩
  funext j
  simp only [partPermMap, hsd, τ, Equiv.ofBijective_apply]
  exact hτ_spec j

private lemma det_sincJ0_eq_cauchy_binet (N : ℕ) (X Y : Fin N → ℝ) (t : ℝ)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ j, 0 ≤ Y j) :
    Matrix.det (Matrix.of fun i j : Fin N => sincJ0 (t * Real.sqrt (X i * Y j))) =
      vandermondeProd N X * vandermondeProd N Y *
        (∏ l : Fin N, ((-t ^ 2) ^ l.1 / (Nat.factorial (2 * l.1 + 1) : ℝ))) *
        harishChandraH N X Y t := by
  let c : ℕ → ℝ := fun a => (-t ^ 2) ^ a / (Nat.factorial (2 * a + 1) : ℝ)
  have hrow : ∀ i j : Fin N,
      sincJ0 (t * Real.sqrt (X i * Y j)) = ∑' a : ℕ, c a * (X i) ^ a * (Y j) ^ a :=
    fun i j => (sincJ0_hasSum t (X i) (Y j) (hX i) (hY j)).tsum_eq.symm
  have hsumm_c : ∀ M : ℝ, 0 ≤ M → Summable (fun a : ℕ => |c a| * M ^ a) := by
    intro M hM
    have hdom : Summable (fun a : ℕ => (t ^ 2 * M) ^ a / (Nat.factorial a : ℝ)) :=
      Real.summable_pow_div_factorial (t ^ 2 * M)
    refine Summable.of_nonneg_of_le (fun a => mul_nonneg (abs_nonneg _) (pow_nonneg hM a))
      (fun a => ?_) hdom
    simp only [c, abs_div, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg t),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial (2 * a + 1)))]
    rw [← mul_div_right_comm, ← mul_pow]
    apply div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg (sq_nonneg t) hM) a)
      (Nat.cast_pos.mpr (Nat.factorial_pos a))
    exact_mod_cast Nat.factorial_le (by omega)
  let M : ℝ := 1 + ∑ i : Fin N, (X i + Y i)
  have hM_pos : 0 ≤ M := by
    have : 0 ≤ ∑ i : Fin N, (X i + Y i) := Finset.sum_nonneg (fun i _ => add_nonneg (hX i) (hY i))
    linarith
  have hX_le : ∀ i, X i ≤ M := by
    intro i
    have h1 : X i ≤ X i + Y i := le_add_of_nonneg_right (hY i)
    have h2 : X i + Y i ≤ ∑ j : Fin N, (X j + Y j) :=
      Finset.single_le_sum (fun j _ => add_nonneg (hX j) (hY j)) (Finset.mem_univ i)
    linarith
  have hY_le : ∀ j, Y j ≤ M := by
    intro j
    have h1 : Y j ≤ X j + Y j := le_add_of_nonneg_left (hX j)
    have h2 : X j + Y j ≤ ∑ i : Fin N, (X i + Y i) :=
      Finset.single_le_sum (fun i _ => add_nonneg (hX i) (hY i)) (Finset.mem_univ j)
    linarith
  have hterm_bound : ∀ (σ : Equiv.Perm (Fin N)) (j : Fin N) (a : ℕ),
      ‖c a * (X (σ j)) ^ a * (Y j) ^ a‖ ≤ |c a| * (M * M) ^ a := by
    intro σ j a
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (hX _) _),
      abs_of_nonneg (pow_nonneg (hY _) _), mul_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (hX _) (hX_le _) _)
        (pow_le_pow_left₀ (hY _) (hY_le _) _) (pow_nonneg (hY _) _) (pow_nonneg hM_pos _))
      (abs_nonneg _)
  have hdom_a : Summable (fun a : Fin N → ℕ => ∏ j : Fin N, (|c (a j)| * (M * M) ^ (a j))) :=
    summable_fin_prod_nonneg N (fun _ a => |c a| * (M * M) ^ a)
      (fun _ a => mul_nonneg (abs_nonneg _) (pow_nonneg (mul_nonneg hM_pos hM_pos) a))
      (fun _ => hsumm_c (M * M) (mul_nonneg hM_pos hM_pos))
  have hsumm_σ : ∀ σ : Equiv.Perm (Fin N),
      Summable (fun a : Fin N → ℕ =>
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ j : Fin N, c (a j) * (X (σ j)) ^ (a j) * (Y j) ^ (a j)) := by
    intro σ
    apply Summable.of_norm_bounded hdom_a
    intro a
    rw [Real.norm_eq_abs, abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    exact finset_prod_le_prod_real Finset.univ
      (fun j => |c (a j) * (X (σ j)) ^ (a j) * (Y j) ^ (a j)|)
      (fun j => |c (a j)| * (M * M) ^ (a j))
      (fun _ _ => abs_nonneg _) (fun j _ => hterm_bound σ j (a j))
  have hdet_tsum :
      Matrix.det (Matrix.of fun i j : Fin N => sincJ0 (t * Real.sqrt (X i * Y j))) =
      ∑' a : Fin N → ℕ,
        (∏ j : Fin N, c (a j) * (Y j) ^ (a j)) *
          Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (a j)) := by
    rw [Matrix.det_apply]
    have hperm_eq : ∀ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ j : Fin N, sincJ0 (t * Real.sqrt (X (σ j) * Y j)) =
        ∑' a : Fin N → ℕ,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ j : Fin N, c (a j) * (X (σ j)) ^ (a j) * (Y j) ^ (a j) := by
      intro σ
      rw [tsum_mul_left]
      congr 1
      have hprod := (tsum_fin_prod N (fun j a => c a * (X (σ j)) ^ a * (Y j) ^ a)
        (fun j => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun a => hterm_bound σ j a) (hsumm_c (M * M) (mul_nonneg hM_pos hM_pos)))).symm
      simpa only [hrow] using hprod
    calc
      (∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ •
          ∏ j : Fin N, (Matrix.of fun i j : Fin N => sincJ0 (t * Real.sqrt (X i * Y j))) (σ j) j)
          = ∑ σ : Equiv.Perm (Fin N),
              ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                ∏ j : Fin N, sincJ0 (t * Real.sqrt (X (σ j) * Y j)) := by
            apply Finset.sum_congr rfl; intro σ _
            simp [Units.smul_def, zsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin N), ∑' a : Fin N → ℕ,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ j : Fin N, c (a j) * (X (σ j)) ^ (a j) * (Y j) ^ (a j) := by
            apply Finset.sum_congr rfl; intro σ _; exact hperm_eq σ
      _ = ∑' a : Fin N → ℕ, ∑ σ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ j : Fin N, c (a j) * (X (σ j)) ^ (a j) * (Y j) ^ (a j) :=
            (Summable.tsum_finsetSum (fun σ _ => hsumm_σ σ)).symm
      _ = ∑' a : Fin N → ℕ,
            (∏ j : Fin N, c (a j) * (Y j) ^ (a j)) *
              Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (a j)) := by
            congr 1; funext a
            rw [Matrix.det_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro σ _
            simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
            have hfac :
                (∏ j : Fin N, c (a j) * (X (σ j)) ^ (a j) * (Y j) ^ (a j)) =
                (∏ j : Fin N, c (a j) * (Y j) ^ (a j)) * (∏ j : Fin N, (X (σ j)) ^ (a j)) := by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl; intro j _; ring
            rw [hfac]; ring
  rw [hdet_tsum]
  have hsupport : ∀ a : Fin N → ℕ, a ∉ Set.range (partPermMap N) →
      (∏ j : Fin N, c (a j) * (Y j) ^ (a j)) *
        Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (a j)) = 0 := by
    intro a hnot
    by_cases hinj : Function.Injective a
    · exact (hnot (mem_range_partPermMap_of_injective hinj)).elim
    · unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨j₁, j₂, haeq, hne⟩
      have hdet0 : Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (a j)) = 0 :=
        Matrix.det_zero_of_column_eq hne (fun r => by simp [haeq])
      rw [hdet0, mul_zero]
  have hsumm_a : Summable (fun a : Fin N → ℕ =>
      (∏ j : Fin N, c (a j) * (Y j) ^ (a j)) *
        Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (a j))) := by
    have heq : (fun a : Fin N → ℕ =>
        (∏ j : Fin N, c (a j) * (Y j) ^ (a j)) *
          Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (a j))) =
        fun a => ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ j : Fin N, c (a j) * (X (σ j)) ^ (a j) * (Y j) ^ (a j) := by
      funext a
      rw [Matrix.det_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
      have hfac :
          (∏ j : Fin N, c (a j) * (X (σ j)) ^ (a j) * (Y j) ^ (a j)) =
          (∏ j : Fin N, c (a j) * (Y j) ^ (a j)) * (∏ j : Fin N, (X (σ j)) ^ (a j)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _; ring
      rw [hfac]; ring
    rw [heq]
    exact summable_sum (fun σ _ => hsumm_σ σ)
  have htsum_reidx :
      (∑' a : Fin N → ℕ,
        (∏ j : Fin N, c (a j) * (Y j) ^ (a j)) *
          Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (a j))) =
      ∑' p : Partition N × Equiv.Perm (Fin N),
        (∏ j : Fin N, c (partPermMap N p j) * (Y j) ^ (partPermMap N p j)) *
          Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (partPermMap N p j)) := by
    exact tsum_eq_tsum_of_ne_zero_bij (fun p => partPermMap N p.1)
      (fun p₁ p₂ h => Subtype.ext (partPermMap_injective N h))
      (fun a ha => by
        have hmem : a ∈ Set.range (partPermMap N) := by
          by_contra hnot
          exact ha (hsupport a hnot)
        rcases hmem with ⟨p, rfl⟩
        exact ⟨⟨p, ha⟩, rfl⟩)
      (fun _ => rfl)
  rw [htsum_reidx]
  have hsumm_φ : Summable (fun p : Partition N × Equiv.Perm (Fin N) =>
      (∏ j : Fin N, c (partPermMap N p j) * (Y j) ^ (partPermMap N p j)) *
        Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (partPermMap N p j))) :=
    hsumm_a.comp_injective (partPermMap_injective N)
  rw [Summable.tsum_prod hsumm_φ]
  have hinner : ∀ μ : Partition N,
      (∑' τ : Equiv.Perm (Fin N),
        (∏ j : Fin N, c (partPermMap N (μ, τ) j) * (Y j) ^ (partPermMap N (μ, τ) j)) *
          Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (partPermMap N (μ, τ) j))) =
      vandermondeProd N X * vandermondeProd N Y *
        (∏ l : Fin N, ((-t ^ 2) ^ l.1 / (Nat.factorial (2 * l.1 + 1) : ℝ))) *
        ((∏ r : Fin N,
          ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
            (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ))) *
          ((-t ^ 2) ^ (∑ r : Fin N, μ.1 r)) *
          schurPoly N μ.1 X * schurPoly N μ.1 Y) := by
    intro μ
    rw [tsum_fintype]
    have hterm : ∀ τ : Equiv.Perm (Fin N),
        (∏ j : Fin N, c (partPermMap N (μ, τ) j) * (Y j) ^ (partPermMap N (μ, τ) j)) *
          Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (partPermMap N (μ, τ) j)) =
        (∏ r : Fin N, c (strictDecOfPart μ r)) *
          Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (strictDecOfPart μ j)) *
          (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ j : Fin N, (Y j) ^ (strictDecOfPart μ (τ j))) := by
      intro τ
      have hprod_c : (∏ j : Fin N, c (strictDecOfPart μ (τ j))) =
          ∏ r : Fin N, c (strictDecOfPart μ r) :=
        Fintype.prod_equiv τ _ _ (fun _ => rfl)
      have hdet_τ :
          Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (strictDecOfPart μ (τ j))) =
          ((Equiv.Perm.sign τ : ℤ) : ℝ) *
            Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (strictDecOfPart μ j)) := by
        have hsub : (Matrix.of fun r j : Fin N => (X r) ^ (strictDecOfPart μ (τ j))) =
            (Matrix.of fun r j : Fin N => (X r) ^ (strictDecOfPart μ j)).submatrix id τ := rfl
        rw [hsub, Matrix.det_permute' τ]
      simp only [partPermMap]
      rw [Finset.prod_mul_distrib, hprod_c, hdet_τ]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hdetY :
        (∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ j : Fin N, (Y j) ^ (strictDecOfPart μ (τ j))) =
        Matrix.det (Matrix.of fun r j : Fin N => (Y j) ^ (strictDecOfPart μ r)) := by
      rw [Matrix.det_apply]
      apply Finset.sum_congr rfl; intro τ _
      simp [Units.smul_def, zsmul_eq_mul]
    have hdetX :
        Matrix.det (Matrix.of fun r j : Fin N => (X r) ^ (strictDecOfPart μ j)) =
        Matrix.det (Matrix.of fun r i : Fin N => (X i) ^ (strictDecOfPart μ r)) := by
      rw [← Matrix.det_transpose]; rfl
    rw [hdetY, hdetX]
    simp only [strictDecOfPart]
    rw [jacobi_trudi_bialternant N μ.1 X, jacobi_trudi_bialternant N μ.1 Y]
    have hsign_sq : (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ)) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N))) with h | h <;>
        simp [h]
    have hc_prod :
        (∏ r : Fin N, c (strictDecOfPart μ r)) =
        (∏ l : Fin N, c l.1) *
          (∏ r : Fin N,
            ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
              (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ))) *
          ((-t ^ 2) ^ (∑ r : Fin N, μ.1 r)) := by
      have hrev : (∏ l : Fin N, c l.1) = ∏ r : Fin N, c (N - 1 - r.1) := by
        symm
        refine Fintype.prod_equiv Fin.revPerm _ _ (fun r => ?_)
        simp only [Fin.revPerm_apply, Fin.val_rev]
        congr 1
        omega
      rw [hrev, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro r _
      simp only [c, strictDecOfPart]
      have hne : (Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [pow_add]
      field_simp [hne]
    simp only [strictDecOfPart] at hc_prod
    rw [hc_prod]
    have hsign_cancel : ∀ a b : ℝ,
        (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ) * a) *
        (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ) * b) = a * b := by
      intro a b
      calc
        _ = (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ)) ^ 2 * (a * b) := by ring
        _ = a * b := by rw [hsign_sq, one_mul]
    calc
      (∏ l : Fin N, c l.1) *
          (∏ r : Fin N,
            ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
              (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ))) *
          (-t ^ 2) ^ (∑ r : Fin N, μ.1 r) *
          (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ) *
            vandermondeProd N X * schurPoly N μ.1 X) *
          (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ) *
            vandermondeProd N Y * schurPoly N μ.1 Y)
          = (∏ l : Fin N, c l.1) *
              (∏ r : Fin N,
                ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
                  (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ))) *
              (-t ^ 2) ^ (∑ r : Fin N, μ.1 r) *
              ((((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ) *
                (vandermondeProd N X * schurPoly N μ.1 X)) *
               (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ) *
                (vandermondeProd N Y * schurPoly N μ.1 Y))) := by ring
      _ = vandermondeProd N X * vandermondeProd N Y * (∏ l : Fin N, c l.1) *
            ((∏ r : Fin N,
              ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
                (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ))) *
              (-t ^ 2) ^ (∑ r : Fin N, μ.1 r) * schurPoly N μ.1 X * schurPoly N μ.1 Y) := by
            rw [hsign_cancel]; ring
  simp_rw [hinner]
  rw [tsum_mul_left]
  rfl

lemma vandermondeProd_ne_zero {N : ℕ} {X : Fin N → ℝ} (hX : Function.Injective X) :
    vandermondeProd N X ≠ 0 := by
  unfold vandermondeProd
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hlt : i < j := (Finset.mem_filter.mp hj).2
  exact sub_ne_zero.mpr (fun h => ne_of_gt hlt (hX h))

lemma part1_det_identity (N : ℕ) (X Y : Fin N → ℝ) (t : ℝ)
    (_hN : 1 ≤ N) (hX : ∀ i, 0 ≤ X i) (hY : ∀ j, 0 ≤ Y j) :
    harishChandraH N X Y 0 = 1 ∧
    (Function.Injective X → Function.Injective Y → t ≠ 0 →
      harishChandraH N X Y t =
        Matrix.det (Matrix.of fun i j : Fin N => sincJ0 (t * Real.sqrt (X i * Y j))) /
          (vandermondeProd N X * vandermondeProd N Y *
            ∏ l : Fin N, ((-t ^ 2) ^ l.1 / (Nat.factorial (2 * l.1 + 1) : ℝ)))) := by
  refine ⟨harishChandraH_zero N X Y, fun hXinj hYinj ht => ?_⟩
  have hdet := det_sincJ0_eq_cauchy_binet N X Y t hX hY
  have hVX : vandermondeProd N X ≠ 0 := vandermondeProd_ne_zero hXinj
  have hVY : vandermondeProd N Y ≠ 0 := vandermondeProd_ne_zero hYinj
  have hP : (∏ l : Fin N, ((-t ^ 2) ^ l.1 / (Nat.factorial (2 * l.1 + 1) : ℝ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l _
    apply div_ne_zero
    · exact pow_ne_zero l.1 (neg_ne_zero.mpr (pow_ne_zero 2 ht))
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden : vandermondeProd N X * vandermondeProd N Y *
      (∏ l : Fin N, ((-t ^ 2) ^ l.1 / (Nat.factorial (2 * l.1 + 1) : ℝ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hVX hVY) hP
  rw [hdet, mul_div_cancel_left₀ _ hden]

end Part1Determinant

/-! ## Part 2A: Continuity and Scaling of `harishChandraH` -/

section Part2AContinuity

private lemma completeHomogSymm_scale {N : ℕ} (k : ℕ) (c : ℝ) (X : Fin N → ℝ) :
    completeHomogSymm N k (fun i => c * X i) = c ^ k * completeHomogSymm N k X := by
  unfold completeHomogSymm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  have hsum : ∑ i : Fin N, α i = k := (Finset.mem_filter.mp hα).2
  have hprod : (∏ i : Fin N, (c * X i) ^ α i) =
      (∏ i : Fin N, c ^ α i) * ∏ i : Fin N, (X i) ^ α i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _; rw [mul_pow]
  rw [hprod, Finset.prod_pow_eq_pow_sum, hsum]

private lemma schurPoly_scale {N : ℕ} (μ : Fin N → ℕ) (c : ℝ) (X : Fin N → ℝ) :
    schurPoly N μ (fun i => c * X i) = c ^ (∑ i : Fin N, μ i) * schurPoly N μ X := by
  unfold schurPoly
  rw [← Matrix.det_transpose, Matrix.det_apply', ← Matrix.det_transpose, Matrix.det_apply',
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hall : ∀ i : Fin N, 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)
  · have hprod :
        (∏ i : Fin N,
          if 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then
            completeHomogSymm N ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat (fun r => c * X r)
          else 0) =
        c ^ (∑ i : Fin N, μ i) *
          ∏ i : Fin N,
            if 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then
              completeHomogSymm N ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat X
            else 0 := by
      have h1 : ∀ i : Fin N,
          (if 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then
            completeHomogSymm N ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat (fun r => c * X r)
          else 0) =
          c ^ ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat *
            (if 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then
              completeHomogSymm N ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat X
            else 0) := by
        intro i
        simp only [hall i, ↓reduceIte, completeHomogSymm_scale]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hsum_int :
          (∑ i : Fin N, (((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat : ℤ)) =
          ∑ i : Fin N, (μ i : ℤ) := by
        have hstep : ∀ i : Fin N,
            (((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat : ℤ) =
            (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) := fun i => Int.toNat_of_nonneg (hall i)
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hperm : (∑ i : Fin N, ((σ i).1 : ℤ)) = ∑ i : Fin N, (i.1 : ℤ) :=
          Fintype.sum_equiv σ _ _ (fun _ => rfl)
        omega
      exact_mod_cast hsum_int
    rw [hprod]; ring
  · push Not at hall
    rcases hall with ⟨i0, hi0⟩
    have hzero1 :
        (∏ i : Fin N,
          if 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then
            completeHomogSymm N ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat (fun r => c * X r)
          else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [not_le.mpr hi0])
    have hzero2 :
        (∏ i : Fin N,
          if 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then
            completeHomogSymm N ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat X
          else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [not_le.mpr hi0])
    rw [hzero1, hzero2]; ring

lemma harishChandraH_scale_X (N : ℕ) (X Y : Fin N → ℝ) (t : ℝ) :
    harishChandraH N X Y t = harishChandraH N (fun i => t ^ 2 * X i) Y 1 := by
  unfold harishChandraH
  congr 1
  funext μ
  rw [schurPoly_scale]
  have hpow : (-t ^ 2) ^ (∑ r : Fin N, μ.1 r) =
      (-(1 : ℝ) ^ 2) ^ (∑ r : Fin N, μ.1 r) * (t ^ 2) ^ (∑ r : Fin N, μ.1 r) := by
    rw [← mul_pow]; ring
  rw [hpow]; ring

lemma harishChandraH_neg_t (N : ℕ) (X Y : Fin N → ℝ) (t : ℝ) :
    harishChandraH N X Y (-t) = harishChandraH N X Y t := by
  unfold harishChandraH
  congr 1; funext μ; simp

private lemma schurPoly_abs_le {N : ℕ} (μ : Fin N → ℕ) (X : Fin N → ℝ) (M : ℝ)
    (hM : 1 ≤ M) (hX : ∀ i, |X i| ≤ M) :
    |schurPoly N μ X| ≤
      (Nat.factorial N : ℝ) *
        (∏ i : Fin N, ((μ i + N + 1 : ℝ) ^ N)) * M ^ (∑ i : Fin N, μ i) := by
  unfold schurPoly
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  calc
    |∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin N,
            (if 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then
              completeHomogSymm N ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat X
            else 0)|
        ≤ ∑ σ : Equiv.Perm (Fin N),
            |((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ i : Fin N,
                (if 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then
                  completeHomogSymm N ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat X
                else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N),
          (∏ i : Fin N, ((μ i + N + 1 : ℝ) ^ N)) * M ^ (∑ i : Fin N, μ i) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        by_cases hall : ∀ i : Fin N, 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)
        · rw [Finset.abs_prod]
          have hbound : ∀ i : Fin N,
              |(if 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then
                  completeHomogSymm N ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat X
                else 0)| ≤
              ((μ i + N + 1 : ℝ) ^ N) * M ^ ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat := by
            intro i
            simp only [hall i, ↓reduceIte]
            have hle := completeHomogSymm_abs_le
              ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat X M (by linarith) hX
            refine le_trans hle ?_
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
            have hdeg : ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat ≤ μ i + N := by
              have := (σ i).2; omega
            have hbase : (((((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat : ℕ) : ℝ) + 1) ≤
                (μ i + N + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hdeg 1
            exact pow_le_pow_left₀ (by positivity) hbase N
          calc
            ∏ i : Fin N,
                |(if 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then
                    completeHomogSymm N ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat X
                  else 0)|
                ≤ ∏ i : Fin N,
                    (((μ i + N + 1 : ℝ) ^ N) *
                      M ^ ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat) :=
                  finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => abs_nonneg _)
                    (fun i _ => hbound i)
            _ = (∏ i : Fin N, ((μ i + N + 1 : ℝ) ^ N)) *
                  M ^ (∑ i : Fin N, ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            _ = (∏ i : Fin N, ((μ i + N + 1 : ℝ) ^ N)) * M ^ (∑ i : Fin N, μ i) := by
                  congr 2
                  have hsum_int :
                      (∑ i : Fin N, (((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat : ℤ)) =
                      ∑ i : Fin N, (μ i : ℤ) := by
                    have hstep : ∀ i : Fin N,
                        (((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat : ℤ) =
                        (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) :=
                      fun i => Int.toNat_of_nonneg (hall i)
                    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
                    have hperm : (∑ i : Fin N, ((σ i).1 : ℤ)) = ∑ i : Fin N, (i.1 : ℤ) :=
                      Fintype.sum_equiv σ _ _ (fun _ => rfl)
                    omega
                  exact_mod_cast hsum_int
        · push Not at hall
          rcases hall with ⟨i0, hi0⟩
          have hz :
              (∏ i : Fin N,
                if 0 ≤ (μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then
                  completeHomogSymm N ((μ i : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat X
                else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [not_le.mpr hi0])
          rw [hz, abs_zero]
          exact mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
            (pow_nonneg (by linarith) _)
    _ = (Nat.factorial N : ℝ) *
          (∏ i : Fin N, ((μ i + N + 1 : ℝ) ^ N)) * M ^ (∑ i : Fin N, μ i) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

private lemma completeHomogSymm_continuous (N k : ℕ) :
    Continuous (fun X : Fin N → ℝ => completeHomogSymm N k X) := by
  unfold completeHomogSymm
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetProd
  intro i _
  exact (continuous_apply i).pow (α i)

private lemma schurPoly_continuous (N : ℕ) (μ : Fin N → ℕ) :
    Continuous (fun X : Fin N → ℝ => schurPoly N μ X) := by
  unfold schurPoly
  apply Continuous.matrix_det
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  simp only [Matrix.of_apply]
  split_ifs
  · exact completeHomogSymm_continuous N _
  · exact continuous_const

private lemma nat_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]; omega

/-- `harishChandraH N` is globally continuous in `(X, Y, t)`. -/
lemma harishChandraH_continuous (N : ℕ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) × ℝ => harishChandraH N p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  intro p0
  set R : ℝ := max (max (‖p0.1‖) (‖p0.2.1‖)) |p0.2.2| + 2
  have hR1 : 1 ≤ R := by
    have : 0 ≤ max (max ‖p0.1‖ ‖p0.2.1‖) |p0.2.2| := le_trans (abs_nonneg _) (le_max_right _ _)
    linarith
  let U : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) :=
    { p | (∀ i, |p.1 i| < R) ∧ (∀ j, |p.2.1 j| < R) ∧ |p.2.2| < R }
  have hU_open : IsOpen U := by
    have h1 : IsOpen { p : (Fin N → ℝ) × (Fin N → ℝ) × ℝ | ∀ i, |p.1 i| < R } := by
      rw [show { p : (Fin N → ℝ) × (Fin N → ℝ) × ℝ | ∀ i, |p.1 i| < R } =
          ⋂ i : Fin N, { p | |p.1 i| < R } by ext; simp]
      exact isOpen_iInter_of_finite (fun i =>
        isOpen_lt (((continuous_apply i).comp continuous_fst).abs) continuous_const)
    have h2 : IsOpen { p : (Fin N → ℝ) × (Fin N → ℝ) × ℝ | ∀ j, |p.2.1 j| < R } := by
      rw [show { p : (Fin N → ℝ) × (Fin N → ℝ) × ℝ | ∀ j, |p.2.1 j| < R } =
          ⋂ j : Fin N, { p | |p.2.1 j| < R } by ext; simp]
      exact isOpen_iInter_of_finite (fun j =>
        isOpen_lt (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).abs) continuous_const)
    have h3 : IsOpen { p : (Fin N → ℝ) × (Fin N → ℝ) × ℝ | |p.2.2| < R } :=
      isOpen_lt ((continuous_snd.comp continuous_snd).abs) continuous_const
    exact h1.inter (h2.inter h3)
  have hp0U : p0 ∈ U := by
    refine ⟨fun i => ?_, fun j => ?_, ?_⟩
    · have hi : |p0.1 i| ≤ ‖p0.1‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm p0.1 i
      have : ‖p0.1‖ ≤ max (max ‖p0.1‖ ‖p0.2.1‖) |p0.2.2| :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    · have hj : |p0.2.1 j| ≤ ‖p0.2.1‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm p0.2.1 j
      have : ‖p0.2.1‖ ≤ max (max ‖p0.1‖ ‖p0.2.1‖) |p0.2.2| :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    · have : |p0.2.2| ≤ max (max ‖p0.1‖ ‖p0.2.1‖) |p0.2.2| := le_max_right _ _
      linarith
  let f : Partition N → U → ℝ := fun μ q =>
    (∏ r : Fin N,
      ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
        (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ))) *
    ((-q.1.2.2 ^ 2) ^ (∑ r : Fin N, μ.1 r)) *
    schurPoly N μ.1 q.1.1 * schurPoly N μ.1 q.1.2.1
  let C0 : ℝ :=
    (∏ r : Fin N, (Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ)) *
      ((Nat.factorial N : ℝ) ^ 2) * ((N + 1 : ℝ) ^ (2 * N * N))
  let B : ℝ := (2 : ℝ) ^ (2 * N) * R ^ 4
  let u : Partition N → ℝ := fun μ =>
    C0 * ∏ r : Fin N, (B ^ (μ.1 r) / (Nat.factorial (μ.1 r) : ℝ))
  have hsumm_u : Summable u := by
    have h1d : Summable (fun m : ℕ => B ^ m / (Nat.factorial m : ℝ)) :=
      Real.summable_pow_div_factorial B
    have hprod : Summable (fun a : Fin N → ℕ =>
        ∏ r : Fin N, (B ^ (a r) / (Nat.factorial (a r) : ℝ))) :=
      summable_fin_prod_nonneg N (fun _ m => B ^ m / (Nat.factorial m : ℝ))
        (fun _ m => by
          have hB0 : 0 ≤ B := by positivity
          exact div_nonneg (pow_nonneg hB0 m) (Nat.cast_nonneg _))
        (fun _ => h1d)
    exact (hprod.comp_injective Subtype.val_injective).mul_left C0
  have hcont_U : Continuous (fun q : U => ∑' μ : Partition N, f μ q) := by
    apply continuous_tsum
    · intro μ
      refine (((continuous_const.mul ?_).mul ?_).mul ?_)
      · exact (((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).pow 2).neg).pow _
      · exact (schurPoly_continuous N μ.1).comp (continuous_fst.comp continuous_subtype_val)
      · exact (schurPoly_continuous N μ.1).comp
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    · exact hsumm_u
    · intro μ q
      rw [Real.norm_eq_abs]
      have hq1 : ∀ i, |q.1.1 i| ≤ R := fun i => le_of_lt (q.2.1 i)
      have hq2 : ∀ j, |q.1.2.1 j| ≤ R := fun j => le_of_lt (q.2.2.1 j)
      have hqt : |q.1.2.2| ≤ R := le_of_lt q.2.2.2
      have hSX := schurPoly_abs_le μ.1 q.1.1 R hR1 hq1
      have hSY := schurPoly_abs_le μ.1 q.1.2.1 R hR1 hq2
      have hfac_le : ∀ r : Fin N,
          ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
            (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ)) ≤
          (Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) / (Nat.factorial (μ.1 r) : ℝ) := by
        intro r
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (Nat.cast_pos.mpr (Nat.factorial_pos _))
        exact_mod_cast Nat.factorial_le (by omega)
      have hcoeff_nn : 0 ≤ ∏ r : Fin N,
          ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
            (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ)) :=
        Finset.prod_nonneg (fun r _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hcoeff_le : (∏ r : Fin N,
          ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
            (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ))) ≤
          (∏ r : Fin N, (Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ)) *
            (∏ r : Fin N, (1 / (Nat.factorial (μ.1 r) : ℝ))) := by
        calc
          _ ≤ ∏ r : Fin N,
                ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) / (Nat.factorial (μ.1 r) : ℝ)) :=
              finset_prod_le_prod_real Finset.univ _ _
                (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (fun r _ => hfac_le r)
          _ = _ := by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl; intro r _; ring
      have ht_le : |(-q.1.2.2 ^ 2) ^ (∑ r : Fin N, μ.1 r)| ≤
          R ^ (2 * ∑ r : Fin N, μ.1 r) := by
        rw [abs_pow, abs_neg, abs_pow, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hqt 2) _
      have hpoly_le : (∏ r : Fin N, ((μ.1 r + N + 1 : ℝ) ^ N)) ^ 2 ≤
          ((N + 1 : ℝ) ^ (2 * N * N)) * (∏ r : Fin N, ((2 : ℝ) ^ (2 * N)) ^ (μ.1 r)) := by
        rw [← Finset.prod_pow]
        have hstep : ∀ r : Fin N,
            (((μ.1 r + N + 1 : ℝ) ^ N) ^ 2) ≤
            ((N + 1 : ℝ) ^ (2 * N)) * ((2 : ℝ) ^ (2 * N)) ^ (μ.1 r) := by
          intro r
          have hlin : (μ.1 r + N + 1 : ℝ) ≤ (N + 1 : ℝ) * (2 : ℝ) ^ (μ.1 r) := by
            have h1 : (μ.1 r + N + 1 : ℝ) ≤ (N + 1 : ℝ) * ((μ.1 r : ℝ) + 1) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (μ.1 r), Nat.cast_nonneg (α := ℝ) N]
            have h2 : ((μ.1 r : ℝ) + 1) ≤ (2 : ℝ) ^ (μ.1 r) := by
              exact_mod_cast nat_le_two_pow (μ.1 r)
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
          calc
            (((μ.1 r + N + 1 : ℝ) ^ N) ^ 2) = (μ.1 r + N + 1 : ℝ) ^ (2 * N) := by
              rw [← pow_mul, mul_comm]
            _ ≤ ((N + 1 : ℝ) * (2 : ℝ) ^ (μ.1 r)) ^ (2 * N) :=
              pow_le_pow_left₀ (by positivity) hlin (2 * N)
            _ = ((N + 1 : ℝ) ^ (2 * N)) * ((2 : ℝ) ^ (2 * N)) ^ (μ.1 r) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (μ.1 r) (2 * N)]
        calc
          ∏ r : Fin N, (((μ.1 r + N + 1 : ℝ) ^ N) ^ 2)
              ≤ ∏ r : Fin N, (((N + 1 : ℝ) ^ (2 * N)) * ((2 : ℝ) ^ (2 * N)) ^ (μ.1 r)) :=
            finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => by positivity) (fun r _ => hstep r)
          _ = ((N + 1 : ℝ) ^ (2 * N * N)) * (∏ r : Fin N, ((2 : ℝ) ^ (2 * N)) ^ (μ.1 r)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← pow_mul]
      simp only [f, abs_mul, abs_of_nonneg hcoeff_nn]
      have hcomb1 :
          (∏ r : Fin N,
            ((Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ) /
              (Nat.factorial (2 * (μ.1 r + (N - 1 - r.1)) + 1) : ℝ))) *
          |(-q.1.2.2 ^ 2) ^ (∑ r : Fin N, μ.1 r)| *
          |schurPoly N μ.1 q.1.1| * |schurPoly N μ.1 q.1.2.1| ≤
          ((∏ r : Fin N, (Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ)) *
            (∏ r : Fin N, (1 / (Nat.factorial (μ.1 r) : ℝ)))) *
          R ^ (2 * ∑ r : Fin N, μ.1 r) *
          ((Nat.factorial N : ℝ) * (∏ r : Fin N, ((μ.1 r + N + 1 : ℝ) ^ N)) * R ^ (∑ r : Fin N, μ.1 r)) *
          ((Nat.factorial N : ℝ) * (∏ r : Fin N, ((μ.1 r + N + 1 : ℝ) ^ N)) * R ^ (∑ r : Fin N, μ.1 r)) := by
        gcongr
      refine le_trans hcomb1 ?_
      have hR4 : R ^ (2 * ∑ r : Fin N, μ.1 r) * R ^ (∑ r : Fin N, μ.1 r) * R ^ (∑ r : Fin N, μ.1 r) =
          ∏ r : Fin N, (R ^ 4) ^ (μ.1 r) := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; ring
      have hprodB :
          (∏ r : Fin N, (1 / (Nat.factorial (μ.1 r) : ℝ))) *
          (∏ r : Fin N, ((2 : ℝ) ^ (2 * N)) ^ (μ.1 r)) *
          (∏ r : Fin N, (R ^ 4) ^ (μ.1 r)) =
          ∏ r : Fin N, (B ^ (μ.1 r) / (Nat.factorial (μ.1 r) : ℝ)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro r _
        simp only [B, mul_pow]; ring
      calc
        ((∏ r : Fin N, (Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ)) *
            (∏ r : Fin N, (1 / (Nat.factorial (μ.1 r) : ℝ)))) *
          R ^ (2 * ∑ r : Fin N, μ.1 r) *
          ((Nat.factorial N : ℝ) * (∏ r : Fin N, ((μ.1 r + N + 1 : ℝ) ^ N)) * R ^ (∑ r : Fin N, μ.1 r)) *
          ((Nat.factorial N : ℝ) * (∏ r : Fin N, ((μ.1 r + N + 1 : ℝ) ^ N)) * R ^ (∑ r : Fin N, μ.1 r))
            = (∏ r : Fin N, (Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ)) *
              ((Nat.factorial N : ℝ) ^ 2) *
              ((∏ r : Fin N, ((μ.1 r + N + 1 : ℝ) ^ N)) ^ 2) *
              ((∏ r : Fin N, (1 / (Nat.factorial (μ.1 r) : ℝ))) *
                (R ^ (2 * ∑ r : Fin N, μ.1 r) * R ^ (∑ r : Fin N, μ.1 r) * R ^ (∑ r : Fin N, μ.1 r))) := by
              ring
        _ ≤ (∏ r : Fin N, (Nat.factorial (2 * (N - 1 - r.1) + 1) : ℝ)) *
              ((Nat.factorial N : ℝ) ^ 2) *
              (((N + 1 : ℝ) ^ (2 * N * N)) * (∏ r : Fin N, ((2 : ℝ) ^ (2 * N)) ^ (μ.1 r))) *
              ((∏ r : Fin N, (1 / (Nat.factorial (μ.1 r) : ℝ))) *
                (R ^ (2 * ∑ r : Fin N, μ.1 r) * R ^ (∑ r : Fin N, μ.1 r) * R ^ (∑ r : Fin N, μ.1 r))) := by
              gcongr
        _ = C0 * ((∏ r : Fin N, (1 / (Nat.factorial (μ.1 r) : ℝ))) *
              (∏ r : Fin N, ((2 : ℝ) ^ (2 * N)) ^ (μ.1 r)) *
              (∏ r : Fin N, (R ^ 4) ^ (μ.1 r))) := by
              rw [hR4]; simp only [C0]; ring
        _ = u μ := by rw [hprodB]
  have hcontOn : ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → ℝ) × ℝ =>
      harishChandraH N p.1 p.2.1 p.2.2) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcont_U
  exact hcontOn.continuousAt (hU_open.mem_nhds hp0U)

end Part2AContinuity

/-! ## Part 2B: Weyl Denominator `Δ_W`, Harmonicity, and Complex Gaussian Integral -/

section Part2BWeylDelta

/-- Type-`B_N` Weyl denominator `Δ_W(x) = (∏_i x_i) ∏_{i < j} (x_j^2 - x_i^2)` on `ℝ^N`. -/
def weylDelta (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N, x i) * vandermondeProd N (fun i => x i ^ 2)

/-- Complex Type-`B_N` Weyl denominator `Δ_W(z) = (∏_i z_i) ∏_{i < j} (z_j^2 - z_i^2)` on `ℂ^N`. -/
def weylDeltaC (N : ℕ) (z : Fin N → ℂ) : ℂ :=
  (∏ i : Fin N, z i) *
    ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (z j ^ 2 - z i ^ 2)

private lemma weylDeltaC_ofReal (N : ℕ) (x : Fin N → ℝ) :
    weylDeltaC N (fun i => (x i : ℂ)) = (weylDelta N x : ℂ) := by
  unfold weylDeltaC weylDelta vandermondeProd
  push_cast
  rfl

private lemma weylDeltaC_eq_det (N : ℕ) (z : Fin N → ℂ) :
    weylDeltaC N z = Matrix.det (Matrix.of fun i j : Fin N => z i ^ (2 * j.1 + 1)) := by
  have hrow : (Matrix.of fun i j : Fin N => z i ^ (2 * j.1 + 1)) =
      Matrix.diagonal z * Matrix.vandermonde (fun i : Fin N => z i ^ 2) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
    rw [pow_succ, ← pow_mul, mul_comm 2 j.1, mul_comm (z i)]
  rw [hrow, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde]
  unfold weylDeltaC
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext j
  simp [Finset.mem_Ioi]

private lemma weylDelta_eq_det (N : ℕ) (x : Fin N → ℝ) :
    weylDelta N x = Matrix.det (Matrix.of fun i j : Fin N => x i ^ (2 * j.1 + 1)) := by
  have h := weylDeltaC_eq_det N (fun i => (x i : ℂ))
  rw [weylDeltaC_ofReal] at h
  have hcast : Matrix.det (Matrix.of fun i j : Fin N => (x i : ℂ) ^ (2 * j.1 + 1)) =
      ((Matrix.det (Matrix.of fun i j : Fin N => x i ^ (2 * j.1 + 1)) : ℝ) : ℂ) := by
    rw [Matrix.det_apply, Matrix.det_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro σ _
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hcast] at h
  exact Complex.ofReal_injective h

private lemma weylDeltaC_smul (N : ℕ) (c : ℂ) (z : Fin N → ℂ) :
    weylDeltaC N (fun i => c * z i) = c ^ (N * N) * weylDeltaC N z := by
  rw [weylDeltaC_eq_det, weylDeltaC_eq_det]
  have hmul : (Matrix.of fun i j : Fin N => (c * z i) ^ (2 * j.1 + 1)) =
      (Matrix.of fun i j : Fin N => z i ^ (2 * j.1 + 1)) *
        Matrix.diagonal (fun j : Fin N => c ^ (2 * j.1 + 1)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, mul_pow, mul_comm]
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, mul_comm]
  congr 2
  have hsum : ∀ n : ℕ, (∑ j : Fin n, (2 * j.1 + 1)) = n * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]; ring
  rw [hsum N]

private lemma weylDelta_smul (N : ℕ) (c : ℝ) (x : Fin N → ℝ) :
    weylDelta N (fun i => c * x i) = c ^ (N * N) * weylDelta N x := by
  have h := weylDeltaC_smul N (c : ℂ) (fun i => (x i : ℂ))
  have h1 : (fun i => (c : ℂ) * (x i : ℂ)) = fun i => ((c * x i : ℝ) : ℂ) := by
    funext i; push_cast; rfl
  rw [h1, weylDeltaC_ofReal, weylDeltaC_ofReal] at h
  exact_mod_cast h

/-- Harmonicity `Δ_{ℝ^N} (weylDelta N) = 0`, proved via `M + s M' = M (1 + s A)` with strictly
upper-triangular `A`. -/
private lemma laplacian_weylDelta_eq_zero (N : ℕ) (x : Fin N → ℝ) :
    ∑ k : Fin N,
      deriv (fun s => deriv (fun u => weylDelta N (Function.update x k u)) s) (x k) = 0 := by
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => x i ^ (2 * j.1 + 1)
  let M' : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    if j.1 = 0 then 0 else ((2 * j.1 + 1) * (2 * j.1) : ℝ) * x i ^ (2 * j.1 - 1)
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun l j =>
    if l.1 + 1 = j.1 then ((2 * j.1 + 1) * (2 * j.1) : ℝ) else 0
  have hMA : M * A = M' := by
    ext i j
    simp only [Matrix.mul_apply, M, A, M', Matrix.of_apply]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]
      apply Finset.sum_eq_zero; intro l _
      simp
    · simp only [hj, ↓reduceIte]
      let l0 : Fin N := ⟨j.1 - 1, by omega⟩
      rw [Finset.sum_eq_single l0]
      · have h1 : l0.1 + 1 = j.1 := by simp [l0]; omega
        have h2 : 2 * l0.1 + 1 = 2 * j.1 - 1 := by simp [l0]; omega
        simp only [h1, ↓reduceIte]
        rw [h2]; ring
      · intro l _ hlne
        have : l.1 + 1 ≠ j.1 := by
          intro heq; apply hlne; ext; simp [l0]; omega
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ l0) hnot
  have hdet_const : ∀ s : ℝ, Matrix.det (M + s • M') = Matrix.det M := by
    intro s
    have hfac : M + s • M' = M * (1 + s • A) := by
      rw [mul_add, mul_one, Matrix.mul_smul, hMA]
    rw [hfac, Matrix.det_mul]
    have htri : (1 + s • A).BlockTriangular id := by
      intro i j hij
      simp only [id] at hij
      have hne : i ≠ j := ne_of_gt hij
      have hne1 : i.1 + 1 ≠ j.1 := by omega
      simp [A, Matrix.one_apply_ne hne, hne1]
    have hdet1 : Matrix.det (1 + s • A) = 1 := by
      rw [Matrix.det_of_isUpperTriangular htri]
      apply Finset.prod_eq_one
      intro i _
      simp [A]
    rw [hdet1, mul_one]
  -- Each coordinate second derivative replaces row k of M with row k of M'
  have hrow_d2 : ∀ k : Fin N,
      deriv (fun s => deriv (fun u => weylDelta N (Function.update x k u)) s) (x k) =
      Matrix.det (Matrix.updateRow M k (M' k)) := by
    intro k
    have hfun : (fun u : ℝ => weylDelta N (Function.update x k u)) =
        fun u => ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (u ^ (2 * (σ k).1 + 1) *
              ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)) := by
      funext u
      rw [weylDelta_eq_det, ← Matrix.det_transpose, Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hd1 : ∀ s : ℝ,
        HasDerivAt (fun u => weylDelta N (Function.update x k u))
          (∑ σ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (((2 * (σ k).1 + 1 : ℕ) : ℝ) * s ^ (2 * (σ k).1) *
                ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1))) s := by
      intro s
      rw [hfun]
      have hsumD := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin N))))
        (A := fun σ (u : ℝ) => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (u ^ (2 * (σ k).1 + 1) * ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)))
        (A' := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (((2 * (σ k).1 + 1 : ℕ) : ℝ) * s ^ (2 * (σ k).1) *
            ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)))
        (fun σ _ => by
          have hp := (hasDerivAt_pow (2 * (σ k).1 + 1) s).mul_const
            (∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1))
          simpa using hp.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
      exact hsumD
    have hd1_eq : (fun s => deriv (fun u => weylDelta N (Function.update x k u)) s) =
        fun s => ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (((2 * (σ k).1 + 1 : ℕ) : ℝ) * s ^ (2 * (σ k).1) *
              ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)) := by
      funext s; exact (hd1 s).deriv
    have hd2 : HasDerivAt
        (fun s => ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (((2 * (σ k).1 + 1 : ℕ) : ℝ) * s ^ (2 * (σ k).1) *
              ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)))
        (∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (M' k (σ k) * ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1))) (x k) := by
      have hsumD := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin N))))
        (A := fun σ (s : ℝ) => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (((2 * (σ k).1 + 1 : ℕ) : ℝ) * s ^ (2 * (σ k).1) *
            ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)))
        (A' := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (M' k (σ k) * ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)))
        (fun σ _ => by
          have hp := ((hasDerivAt_pow (2 * (σ k).1) (x k)).const_mul
            ((2 * (σ k).1 + 1 : ℕ) : ℝ)).mul_const
              (∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1))
          refine (hp.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr_deriv ?_
          congr 1; congr 1
          simp only [M', Matrix.of_apply]
          by_cases h0 : (σ k).1 = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            push_cast; ring)
      exact hsumD
    rw [hd1_eq, hd2.deriv, ← Matrix.det_transpose, Matrix.det_apply']
    apply Finset.sum_congr rfl; intro σ _
    simp only [Matrix.transpose_apply]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    rw [Matrix.updateRow_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)]; rfl
  simp_rw [hrow_d2]
  -- Derivative at s = 0 of s ↦ det (M + s • M') equals both 0 and ∑_k det(updateRow M k (M' k))
  have hderiv0 : HasDerivAt (fun s : ℝ => Matrix.det (M + s • M')) 0 0 := by
    have hconst : (fun s : ℝ => Matrix.det (M + s • M')) = fun _ => Matrix.det M :=
      funext hdet_const
    rw [hconst]
    exact hasDerivAt_const 0 (Matrix.det M)
  have hderiv_sum : HasDerivAt (fun s : ℝ => Matrix.det (M + s • M'))
      (∑ k : Fin N, Matrix.det (Matrix.updateRow M k (M' k))) 0 := by
    have hexp : (fun s : ℝ => Matrix.det (M + s • M')) =
        fun s => ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, (M i (σ i) + s * M' i (σ i)) := by
      funext s; rw [← Matrix.det_transpose, Matrix.det_apply']
      apply Finset.sum_congr rfl; intro σ _
      simp [Matrix.transpose_apply]
    rw [hexp]
    have h1 : HasDerivAt
        (fun s : ℝ => ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, (M i (σ i) + s * M' i (σ i)))
        (∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ k : Fin N, M' k (σ k) * ∏ i ∈ Finset.univ.erase k, M i (σ i)) 0 := by
      apply HasDerivAt.fun_sum
      intro σ _
      apply HasDerivAt.const_mul
      have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
        (f := fun i (s : ℝ) => M i (σ i) + s * M' i (σ i))
        (f' := fun i => M' i (σ i)) (x := (0 : ℝ))
        (fun i _ => by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M' i (σ i))).const_add (M i (σ i)))
      refine hprod.congr_deriv ?_
      apply Finset.sum_congr rfl; intro k _
      have h0 : ∀ i ∈ Finset.univ.erase k, M i (σ i) + 0 * M' i (σ i) = M i (σ i) := by
        intro i _; ring
      rw [Finset.prod_congr rfl h0, smul_eq_mul, mul_comm]
    refine h1.congr_deriv ?_
    calc
      (∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ k : Fin N, M' k (σ k) * ∏ i ∈ Finset.univ.erase k, M i (σ i))
          = ∑ k : Fin N, ∑ σ : Equiv.Perm (Fin N),
              ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                (M' k (σ k) * ∏ i ∈ Finset.univ.erase k, M i (σ i)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ∑ k : Fin N, Matrix.det (Matrix.updateRow M k (M' k)) := by
            apply Finset.sum_congr rfl; intro k _
            rw [← Matrix.det_transpose, Matrix.det_apply']
            apply Finset.sum_congr rfl; intro σ _
            simp only [Matrix.transpose_apply]
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
            rw [Matrix.updateRow_self]
            congr 1
            apply Finset.prod_congr rfl; intro i hi
            rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)]
  exact hderiv_sum.unique hderiv0

/-- Polynomial sequence `Q_0 = 1`, `Q_{n+1} = X * Q_n + t * Q_n'` encoding 1D complex Gaussian
moments `∫ exp(-(x-a)^2/(2t) + (s - iξ)x) x^n dx`. -/
private noncomputable def gaussMomPoly (t : ℝ) : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => Polynomial.X * gaussMomPoly t n + Polynomial.C (t : ℂ) * Polynomial.derivative (gaussMomPoly t n)

private lemma gaussMomPoly_coeff_gt (t : ℝ) : ∀ n k : ℕ, n < k → (gaussMomPoly t n).coeff k = 0
  | 0, k, hk => by
    simp only [gaussMomPoly, Polynomial.coeff_one]
    exact ite_eq_right (by omega)
  | n + 1, k, hk => by
    simp only [gaussMomPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
    cases k with
    | zero => omega
    | succ k' =>
      rw [Polynomial.coeff_X_mul, gaussMomPoly_coeff_gt t n k' (by omega),
        gaussMomPoly_coeff_gt t n (k' + 2) (by omega)]
      simp

private lemma gaussMomPoly_coeff_self (t : ℝ) : ∀ n : ℕ, (gaussMomPoly t n).coeff n = 1
  | 0 => by simp [gaussMomPoly]
  | n + 1 => by
    simp only [gaussMomPoly, Polynomial.coeff_add, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
    rw [gaussMomPoly_coeff_self t n, gaussMomPoly_coeff_gt t n (n + 2) (by omega)]
    simp

private lemma gaussMomPoly_coeff_parity (t : ℝ) :
    ∀ n k : ℕ, n % 2 ≠ k % 2 → (gaussMomPoly t n).coeff k = 0
  | 0, k, hk => by
    simp only [gaussMomPoly, Polynomial.coeff_one]
    exact ite_eq_right (by omega)
  | n + 1, k, hk => by
    simp only [gaussMomPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
    cases k with
    | zero =>
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, zero_add]
      have h2 : (gaussMomPoly t n).coeff 1 = 0 := gaussMomPoly_coeff_parity t n 1 (by omega)
      simp [h2]
    | succ k' =>
      rw [Polynomial.coeff_X_mul]
      have h1 : (gaussMomPoly t n).coeff k' = 0 := gaussMomPoly_coeff_parity t n k' (by omega)
      have h2 : (gaussMomPoly t n).coeff (k' + 2) = 0 :=
        gaussMomPoly_coeff_parity t n (k' + 2) (by omega)
      simp [h1, h2]

private lemma integrable_real_pow_mul_exp_neg_quad (t a C : ℝ) (ht : 0 < t) (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-(x - a) ^ 2 / (2 * t) + C * |x|)) := by
  have hb : 0 < (1 / (4 * t) : ℝ) := by positivity
  -- Bound |x|^n * exp(-(x-a)^2/(2t) + C|x|) ≤ K * exp(-x^2 / (4t))
  -- Since (x-a)^2/(2t) = x^2/(2t) - ax/t + a^2/(2t),
  -- -(x-a)^2/(2t) + C|x| + x^2/(4t) = -x^2/(4t) + ax/t + C|x| - a^2/(2t)
  -- ≤ -x^2/(4t) + (|a|/t + |C|)|x|
  -- And |x|^n * exp(-x^2/(8t) + (|a|/t + |C|)|x|) is continuous and tends to 0 as |x| → ∞.
  let α : ℝ := 1 / (8 * t)
  have hα : 0 < α := by positivity
  let β : ℝ := |a| / t + |C|
  have hdom_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ,
      |x| ^ n * Real.exp (-(x - a) ^ 2 / (2 * t) + C * |x|) ≤ K * Real.exp (-α * x ^ 2) := by
    have hlim_pos : Tendsto (fun u : ℝ => u ^ n * Real.exp (-α * u ^ 2 + β * u)) atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => u ^ n * Real.exp (-α * u ^ 2 + β * u)) atTop (nhds 0) := by
        -- For u ≥ 2 β / α, -α u^2 + β u ≤ -(α/2) u^2 ≤ -(α/2) u (for u ≥ 1)
        have hev : ∀ᶠ u : ℝ in atTop,
            |u ^ n * Real.exp (-α * u ^ 2 + β * u)| ≤ u ^ n * Real.exp (-(α / 2) * u) := by
          filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * β / α))] with u hu
          have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
          have hu2 : 2 * β / α ≤ u := le_trans (le_max_right _ _) hu
          have hu0 : 0 ≤ u := by linarith
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg hu0 n) (Real.exp_nonneg _))]
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu0 n)
          apply Real.exp_le_exp.mpr
          have hβu : β ≤ (α / 2) * u := by
            have := (div_le_iff₀ hα).mp hu2
            linarith
          have h1' : β * u ≤ (α / 2) * u ^ 2 := by nlinarith
          have h2' : u ≤ u ^ 2 := by nlinarith
          nlinarith
        have hzero : Tendsto (fun u : ℝ => u ^ n * Real.exp (-(α / 2) * u)) atTop (nhds 0) := by
          have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
          have hcomp := hlim.comp (tendsto_id.const_mul_atTop (show 0 < α / 2 by positivity))
          have heq : (fun u : ℝ => u ^ n * Real.exp (-(α / 2) * u)) =
              fun u => ((α / 2) ^ n)⁻¹ * (((α / 2) * u) ^ n * Real.exp (-((α / 2) * u))) := by
            funext u
            rw [mul_pow]
            have hne : (α / 2) ^ n ≠ 0 := pow_ne_zero n (by positivity)
            field_simp [hne]
          rw [heq]
          simpa using hcomp.const_mul ((α / 2) ^ n)⁻¹
        exact squeeze_zero_norm' hev hzero
      exact h1
    rcases (Metric.tendsto_atTop.mp hlim_pos 1 zero_lt_one) with ⟨R0, hR0⟩
    let R : ℝ := max R0 0
    have hcont : Continuous (fun u : ℝ => u ^ n * Real.exp (-α * u ^ 2 + β * u)) := by fun_prop
    rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 R) hcont.continuousOn with ⟨M, hM⟩
    refine ⟨max M 1, le_trans zero_le_one (le_max_right _ _), fun x => ?_⟩
    have hexp_le : -(x - a) ^ 2 / (2 * t) + C * |x| ≤ (-α * |x| ^ 2 + β * |x|) - α * x ^ 2 := by
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      have hax : a * x ≤ |a| * |x| := by
        calc a * x ≤ |a * x| := le_abs_self _
          _ = |a| * |x| := abs_mul a x
      have hCx : C * |x| ≤ |C| * |x| :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg x)
      have ha2 : 0 ≤ a ^ 2 / (2 * t) := by positivity
      have hstep : -(x - a) ^ 2 / (2 * t) = -x ^ 2 / (2 * t) + (a * x) / t - a ^ 2 / (2 * t) := by
        field_simp [ht.ne']; ring
      have h2α : 2 * α = 1 / (4 * t) := by simp only [α]; field_simp [ht.ne']; ring
      rw [hsq, hstep]
      have hax_div : a * x / t ≤ |a| / t * |x| := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hax ht.le
      have hquad : -x ^ 2 / (2 * t) ≤ -α * x ^ 2 - α * x ^ 2 := by
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        have : -1 / (2 * t) ≤ -(2 * α) := by rw [h2α]; field_simp [ht.ne']; linarith
        nlinarith [show -x ^ 2 / (2 * t) = (-1 / (2 * t)) * x ^ 2 by ring]
      simp only [β]
      nlinarith
    have hsplit : |x| ^ n * Real.exp (-(x - a) ^ 2 / (2 * t) + C * |x|) ≤
        (|x| ^ n * Real.exp (-α * |x| ^ 2 + β * |x|)) * Real.exp (-α * x ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg _) n)
      apply Real.exp_le_exp.mpr
      linarith
    refine le_trans hsplit (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    by_cases hxR : |x| ≤ R
    · have hmem : |x| ∈ Set.Icc 0 R := ⟨abs_nonneg x, hxR⟩
      have hle := hM |x| hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) n) (Real.exp_nonneg _))] at hle
      exact le_trans hle (le_max_left _ _)
    · push Not at hxR
      have hR0le : R0 ≤ |x| := le_trans (le_max_left _ _) hxR.le
      have hdist := hR0 |x| hR0le
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) n) (Real.exp_nonneg _))] at hdist
      exact le_trans hdist.le (le_max_right _ _)
  rcases hdom_bd with ⟨K, _, hK⟩
  refine (integrable_exp_neg_mul_sq hα).const_mul K |>.mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) n) (Real.exp_nonneg _))]
  exact hK x

/-- Exact 1D complex Gaussian moment integral for all `n : ℕ` and real shift `s : ℝ`. -/
private lemma integral_cexp_gauss_pow (t a ξ : ℝ) (ht : 0 < t) :
    ∀ (n : ℕ) (s : ℝ),
      (∫ x : ℝ,
        Complex.exp (-((x - a) ^ 2 / (2 * t) : ℝ) + ((s : ℂ) - Complex.I * ξ) * x) *
          (x : ℂ) ^ n) =
      (Real.sqrt (2 * Real.pi * t) : ℂ) *
        Complex.exp (-(t * ξ ^ 2 / 2 : ℝ) - Complex.I * ξ * a) *
        ((gaussMomPoly t n).eval ((a : ℂ) - Complex.I * t * ξ + t * s) *
          Complex.exp (((a : ℂ) - Complex.I * t * ξ) * s + (t / 2 : ℂ) * s ^ 2)) := by
  intro n
  induction n with
  | zero =>
    intro s
    simp only [pow_zero, mul_one, gaussMomPoly, Polynomial.eval_one, one_mul]
    have hre : (-(1 / (2 * (t : ℂ)))).re < 0 := by
      rw [show (-(1 / (2 * (t : ℂ)))) = ((-(1 / (2 * t)) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
      exact neg_lt_zero.mpr (by positivity)
    have hrew : (fun x : ℝ =>
        Complex.exp (-((x - a) ^ 2 / (2 * t) : ℝ) + ((s : ℂ) - Complex.I * ξ) * x)) =
        fun x : ℝ => Complex.exp ((-(1 / (2 * t) : ℂ)) * (x : ℂ) ^ 2 +
          (((a / t : ℝ) : ℂ) + s - Complex.I * ξ) * x + (-((a ^ 2 / (2 * t) : ℝ) : ℂ))) := by
      funext x; congr 1
      have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast; field_simp [ht']; ring
    rw [hrew, integral_cexp_quadratic hre]
    have hsqrt : (↑Real.pi / - -(1 / (2 * (t : ℂ)))) ^ (1 / 2 : ℂ) =
        (Real.sqrt (2 * Real.pi * t) : ℂ) := by
      have hdiv : (Real.pi : ℂ) / - -(1 / (2 * (t : ℂ))) = ((2 * Real.pi * t : ℝ) : ℂ) := by
        have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        push_cast; field_simp [ht']
      rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi * t), Real.sqrt_eq_rpow]
    rw [hsqrt, mul_assoc (Real.sqrt (2 * Real.pi * t) : ℂ), ← Complex.exp_add]
    congr 2
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast; field_simp [ht']
    linear_combination (t : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * 4 * Complex.I_sq
  | succ n ih =>
    intro s
    -- Differentiate the `n` identity with respect to real parameter `s`
    let F : ℝ → ℝ → ℂ := fun r x =>
      Complex.exp (-((x - a) ^ 2 / (2 * t) : ℝ) + ((r : ℂ) - Complex.I * ξ) * x) * (x : ℂ) ^ n
    let F' : ℝ → ℝ → ℂ := fun r x =>
      Complex.exp (-((x - a) ^ 2 / (2 * t) : ℝ) + ((r : ℂ) - Complex.I * ξ) * x) * (x : ℂ) ^ (n + 1)
    let bound : ℝ → ℝ := fun x =>
      |x| ^ (n + 1) * Real.exp (-(x - a) ^ 2 / (2 * t) + (|s| + 1) * |x|)
    have hhas : HasDerivAt (fun r : ℝ => ∫ x : ℝ, F r x) (∫ x : ℝ, F' s x) s := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball s 1) (Metric.ball_mem_nhds s zero_lt_one)
        (F := F) (F' := F') (bound := bound) ?_ ?_ ?_ ?_ ?_ ?_).2
      · filter_upwards with r
        exact (by fun_prop : Continuous (F r)).aestronglyMeasurable
      · have hint : Integrable (fun x : ℝ =>
            |x| ^ n * Real.exp (-(x - a) ^ 2 / (2 * t) + |s| * |x|)) :=
          integrable_real_pow_mul_exp_neg_quad t a |s| ht n
        refine hint.mono' (by fun_prop : Continuous (F s)).aestronglyMeasurable ?_
        filter_upwards with x
        simp only [F, norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hre : (-(((x - a) ^ 2 / (2 * t) : ℝ) : ℂ) + ((s : ℂ) - Complex.I * ξ) * x).re =
            -(x - a) ^ 2 / (2 * t) + s * x := by
          rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
          simp [Complex.mul_re, Complex.sub_re]
          ring
        rw [hre, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg x) n)
        apply Real.exp_le_exp.mpr
        have hsx : s * x ≤ |s| * |x| := by
          calc s * x ≤ |s * x| := le_abs_self _
            _ = |s| * |x| := abs_mul s x
        linarith
      · exact (by fun_prop : Continuous (F' s)).aestronglyMeasurable
      · filter_upwards with x r hr
        simp only [F', bound, norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hre : (-(((x - a) ^ 2 / (2 * t) : ℝ) : ℂ) + ((r : ℂ) - Complex.I * ξ) * x).re =
            -(x - a) ^ 2 / (2 * t) + r * x := by
          rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
          simp [Complex.mul_re, Complex.sub_re]
          ring
        rw [hre, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg x) (n + 1))
        apply Real.exp_le_exp.mpr
        have hr_abs : |r| ≤ |s| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hr
          have := abs_sub_abs_le_abs_sub r s
          linarith
        have hrx : r * x ≤ (|s| + 1) * |x| := by
          calc r * x ≤ |r * x| := le_abs_self _
            _ = |r| * |x| := abs_mul r x
            _ ≤ (|s| + 1) * |x| := mul_le_mul_of_nonneg_right hr_abs (abs_nonneg x)
        linarith
      · exact integrable_real_pow_mul_exp_neg_quad t a (|s| + 1) ht (n + 1)
      · filter_upwards with x r _
        have hlin : HasDerivAt (fun r : ℝ =>
            -(((x - a) ^ 2 / (2 * t) : ℝ) : ℂ) + ((r : ℂ) - Complex.I * ξ) * x) (x : ℂ) r := by
          have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
          have h2 := ((h1.sub_const (Complex.I * ξ)).mul_const (x : ℂ)).const_add
            (-(((x - a) ^ 2 / (2 * t) : ℝ) : ℂ))
          simpa using h2
        have hexp := hlin.cexp.mul_const ((x : ℂ) ^ n)
        refine hexp.congr_deriv ?_
        simp only [F', pow_succ]; ring
    -- Also differentiate the RHS of `ih` with respect to `s`
    set w : ℂ := (a : ℂ) - Complex.I * t * ξ
    set Cpre : ℂ := (Real.sqrt (2 * Real.pi * t) : ℂ) *
      Complex.exp (-(t * ξ ^ 2 / 2 : ℝ) - Complex.I * ξ * a)
    have hrhs_eq : (fun r : ℝ => ∫ x : ℝ, F r x) =
        fun r : ℝ => Cpre *
          ((gaussMomPoly t n).eval (w + t * r) * Complex.exp (w * r + (t / 2 : ℂ) * r ^ 2)) := by
      funext r; exact ih r
    have hrhs_deriv : HasDerivAt
        (fun r : ℝ => Cpre *
          ((gaussMomPoly t n).eval (w + t * r) * Complex.exp (w * r + (t / 2 : ℂ) * r ^ 2)))
        (Cpre *
          ((gaussMomPoly t (n + 1)).eval (w + t * s) * Complex.exp (w * s + (t / 2 : ℂ) * s ^ 2))) s := by
      apply HasDerivAt.const_mul
      have harg : HasDerivAt (fun r : ℝ => w + (t : ℂ) * (r : ℂ)) (t : ℂ) s := by
        have := (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (t : ℂ)
        simpa using this.const_add w
      have hP : HasDerivAt (fun r : ℝ => (gaussMomPoly t n).eval (w + (t : ℂ) * r))
          ((Polynomial.derivative (gaussMomPoly t n)).eval (w + t * s) * (t : ℂ)) s := by
        have hcomp := (((gaussMomPoly t n).hasDerivAt (w + t * s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s harg
        convert hcomp using 1
        · rfl
        · change _ = (t : ℂ) • (Polynomial.derivative (gaussMomPoly t n)).eval (w + t * s)
          rw [smul_eq_mul, mul_comm]
      have hexp_arg : HasDerivAt (fun r : ℝ => w * (r : ℂ) + (t / 2 : ℂ) * (r : ℂ) ^ 2)
          (w + (t : ℂ) * s) s := by
        have h1 : HasDerivAt (fun r : ℝ => w * (r : ℂ)) w s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul w
        have h2 : HasDerivAt (fun r : ℝ => (t / 2 : ℂ) * (r : ℂ) ^ 2) ((t : ℂ) * s) s := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := s)).pow 2).const_mul (t / 2 : ℂ)
          refine this.congr_deriv ?_
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
        exact h1.add h2
      have hE := hexp_arg.cexp
      have hprod := hP.mul hE
      refine hprod.congr_deriv ?_
      simp only [gaussMomPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
      ring
    rw [hrhs_eq] at hhas
    exact hhas.unique hrhs_deriv

private lemma integrable_weylDelta_gauss (N : ℕ) (t : ℝ) (ht : 0 < t) (c ξ : Fin N → ℝ) :
    Integrable (fun x : Fin N → ℝ =>
      Complex.exp (-((∑ k : Fin N, (x k - c k) ^ 2) / (2 * t) : ℝ) -
        Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) * weylDeltaC N (fun k => (x k : ℂ))) := by
  have hexp_prod : ∀ x : Fin N → ℝ,
      Complex.exp (-((∑ k : Fin N, (x k - c k) ^ 2) / (2 * t) : ℝ) -
        Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) * weylDeltaC N (fun k => (x k : ℂ)) =
      ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin N,
            (Complex.exp (-((x k - c k) ^ 2 / (2 * t) : ℝ) - Complex.I * ξ k * x k) *
              (x k : ℂ) ^ (2 * (σ k).1 + 1)) := by
    intro x
    rw [weylDeltaC_eq_det, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hexp :
        Complex.exp (-((∑ k : Fin N, (x k - c k) ^ 2) / (2 * t) : ℝ) -
          Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) =
        ∏ k : Fin N, Complex.exp (-((x k - c k) ^ 2 / (2 * t) : ℝ) - Complex.I * ξ k * x k) := by
      rw [← Complex.exp_sum]
      congr 1
      rw [Finset.sum_div, Finset.sum_sub_distrib]
      push_cast
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro k _; ring
    rw [hexp, Finset.prod_mul_distrib]; ring
  simp_rw [hexp_prod]
  apply integrable_finsetSum
  intro σ _
  apply Integrable.const_mul
  refine Integrable.fintype_prod (f := fun k (xk : ℝ) =>
    Complex.exp (-((xk - c k) ^ 2 / (2 * t) : ℝ) - Complex.I * ξ k * xk) *
      (xk : ℂ) ^ (2 * (σ k).1 + 1)) ?_
  intro k
  have hint := integrable_real_pow_mul_exp_neg_quad t (c k) 0 ht (2 * (σ k).1 + 1)
  refine hint.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards with xk
  simp only [norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs, zero_mul, add_zero]
  have hre : (-(((xk - c k) ^ 2 / (2 * t) : ℝ) : ℂ) - Complex.I * (ξ k : ℂ) * xk).re =
      -(xk - c k) ^ 2 / (2 * t) := by
    rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    simp [Complex.mul_re]; ring
  rw [hre, mul_comm]

/-- Exact `N`-dimensional complex Gaussian integral of `weylDeltaC`:
`(2π t)^{-N/2} ∫_{ℝ^N} exp(-‖x - c‖^2/(2t) - i ⟨ξ, x⟩) Δ_W(x) dx = exp(-t ‖ξ‖^2/2 - i ⟨ξ, c⟩) Δ_W(c - i t ξ)`. -/
private lemma gaussian_weylDelta_integral (N : ℕ) (t : ℝ) (ht : 0 < t) (c ξ : Fin N → ℝ) :
    ((Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ ^ N) *
      (∫ x : Fin N → ℝ,
        Complex.exp (-((∑ k : Fin N, (x k - c k) ^ 2) / (2 * t) : ℝ) -
          Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) * weylDeltaC N (fun k => (x k : ℂ))) =
    Complex.exp (-(t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ) - Complex.I * (∑ k : Fin N, ξ k * c k : ℝ)) *
      weylDeltaC N (fun k => (c k : ℂ) - Complex.I * t * ξ k) := by
  have hexp_prod : ∀ x : Fin N → ℝ,
      Complex.exp (-((∑ k : Fin N, (x k - c k) ^ 2) / (2 * t) : ℝ) -
        Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) * weylDeltaC N (fun k => (x k : ℂ)) =
      ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin N,
            (Complex.exp (-((x k - c k) ^ 2 / (2 * t) : ℝ) - Complex.I * ξ k * x k) *
              (x k : ℂ) ^ (2 * (σ k).1 + 1)) := by
    intro x
    rw [weylDeltaC_eq_det, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hexp :
        Complex.exp (-((∑ k : Fin N, (x k - c k) ^ 2) / (2 * t) : ℝ) -
          Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) =
        ∏ k : Fin N, Complex.exp (-((x k - c k) ^ 2 / (2 * t) : ℝ) - Complex.I * ξ k * x k) := by
      rw [← Complex.exp_sum]
      congr 1
      rw [Finset.sum_div, Finset.sum_sub_distrib]
      push_cast
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro k _; ring
    rw [hexp, Finset.prod_mul_distrib]; ring
  simp_rw [hexp_prod]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hfub : ∀ σ : Equiv.Perm (Fin N),
        (∫ x : Fin N → ℝ, ∏ k : Fin N,
          (Complex.exp (-((x k - c k) ^ 2 / (2 * t) : ℝ) - Complex.I * ξ k * x k) *
            (x k : ℂ) ^ (2 * (σ k).1 + 1))) =
        ∏ k : Fin N, ∫ xk : ℝ,
          (Complex.exp (-((xk - c k) ^ 2 / (2 * t) : ℝ) - Complex.I * ξ k * xk) *
            (xk : ℂ) ^ (2 * (σ k).1 + 1)) :=
      fun σ => MeasureTheory.integral_fintype_prod_eq_prod (f := fun k (xk : ℝ) =>
        Complex.exp (-((xk - c k) ^ 2 / (2 * t) : ℝ) - Complex.I * ξ k * xk) *
          (xk : ℂ) ^ (2 * (σ k).1 + 1))
    simp_rw [hfub]
    have h1d : ∀ (k j : Fin N),
        (∫ xk : ℝ,
          Complex.exp (-((xk - c k) ^ 2 / (2 * t) : ℝ) - Complex.I * ξ k * xk) *
            (xk : ℂ) ^ (2 * j.1 + 1)) =
        (Real.sqrt (2 * Real.pi * t) : ℂ) *
          Complex.exp (-(t * ξ k ^ 2 / 2 : ℝ) - Complex.I * ξ k * c k) *
          (gaussMomPoly t (2 * j.1 + 1)).eval ((c k : ℂ) - Complex.I * t * ξ k) := by
      intro k j
      have h := integral_cexp_gauss_pow t (c k) (ξ k) ht (2 * j.1 + 1) 0
      simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using h
    simp_rw [h1d]
    have hsqrt_ne : (Real.sqrt (2 * Real.pi * t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    -- Factor out common scalar across all permutations σ
    have hterm : ∀ σ : Equiv.Perm (Fin N),
        (∏ k : Fin N,
          ((Real.sqrt (2 * Real.pi * t) : ℂ) *
            Complex.exp (-(t * ξ k ^ 2 / 2 : ℝ) - Complex.I * ξ k * c k) *
            (gaussMomPoly t (2 * (σ k).1 + 1)).eval ((c k : ℂ) - Complex.I * t * ξ k))) =
        ((Real.sqrt (2 * Real.pi * t) : ℂ) ^ N) *
          Complex.exp (-(t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ) - Complex.I * (∑ k : Fin N, ξ k * c k : ℝ)) *
          ∏ k : Fin N, (gaussMomPoly t (2 * (σ k).1 + 1)).eval ((c k : ℂ) - Complex.I * t * ξ k) := by
      intro σ
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Complex.exp_sum]
      congr 2
      congr 1
      rw [Finset.sum_sub_distrib]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro k _; ring
    simp_rw [hterm]
    have hpull :
        ((Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ ^ N) *
          (∑ σ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              (((Real.sqrt (2 * Real.pi * t) : ℂ) ^ N) *
                Complex.exp (-(t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ) -
                  Complex.I * (∑ k : Fin N, ξ k * c k : ℝ)) *
                ∏ k : Fin N,
                  (gaussMomPoly t (2 * (σ k).1 + 1)).eval ((c k : ℂ) - Complex.I * t * ξ k))) =
        Complex.exp (-(t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ) -
            Complex.I * (∑ k : Fin N, ξ k * c k : ℝ)) *
          Matrix.det (Matrix.of fun k j : Fin N =>
            (gaussMomPoly t (2 * j.1 + 1)).eval ((c k : ℂ) - Complex.I * t * ξ k)) := by
      rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
      symm; rw [Finset.mul_sum]; symm
      apply Finset.sum_congr rfl; intro σ _
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      have hcan : (Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ ^ N *
          (Real.sqrt (2 * Real.pi * t) : ℂ) ^ N = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hsqrt_ne, one_pow]
      calc
        _ = ((Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ ^ N * (Real.sqrt (2 * Real.pi * t) : ℂ) ^ N) *
            (Complex.exp (-(t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ) -
              Complex.I * (∑ k : Fin N, ξ k * c k : ℝ)) *
              (((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ k : Fin N,
                  (gaussMomPoly t (2 * (σ k).1 + 1)).eval ((c k : ℂ) - Complex.I * t * ξ k))) := by
              ring
        _ = _ := by rw [hcan, one_mul]
    rw [hpull]
    congr 1
    -- Show det [Q_{2j+1}(w_k)] = det (M(w) * U) = det M(w) = weylDeltaC N w
    set w : Fin N → ℂ := fun k => (c k : ℂ) - Complex.I * t * ξ k
    let Mw : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun k l => w k ^ (2 * l.1 + 1)
    let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun l j =>
      (gaussMomPoly t (2 * j.1 + 1)).coeff (2 * l.1 + 1)
    have hMU : Mw * U = Matrix.of fun k j : Fin N => (gaussMomPoly t (2 * j.1 + 1)).eval (w k) := by
      ext k j
      simp only [Matrix.mul_apply, Mw, U, Matrix.of_apply]
      rw [Polynomial.eval_eq_sum_range' (n := 2 * j.1 + 2) (by
        have hlt : (gaussMomPoly t (2 * j.1 + 1)).natDegree ≤ 2 * j.1 + 1 := by
          apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro m hm; exact gaussMomPoly_coeff_gt t (2 * j.1 + 1) m hm
        omega)]
      -- Split range (2 * j.1 + 2) into even (coeff = 0) and odd 2*l + 1 (l ≤ j)
      have heven0 : ∀ m : ℕ, m % 2 = 0 → (gaussMomPoly t (2 * j.1 + 1)).coeff m = 0 :=
        fun m hm => gaussMomPoly_coeff_parity t (2 * j.1 + 1) m (by omega)
      have hodd_sum :
          (∑ m ∈ Finset.range (2 * j.1 + 2),
            (gaussMomPoly t (2 * j.1 + 1)).coeff m * w k ^ m) =
          ∑ l ∈ Finset.range (j.1 + 1),
            (gaussMomPoly t (2 * j.1 + 1)).coeff (2 * l + 1) * w k ^ (2 * l + 1) := by
        have hrec : ∀ q : ℕ,
            (∑ m ∈ Finset.range (2 * q),
              (gaussMomPoly t (2 * j.1 + 1)).coeff m * w k ^ m) =
            ∑ l ∈ Finset.range q,
              (gaussMomPoly t (2 * j.1 + 1)).coeff (2 * l + 1) * w k ^ (2 * l + 1) := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
            rw [heven0 (2 * q) (by omega), zero_mul, add_zero]
        simpa [show 2 * (j.1 + 1) = 2 * j.1 + 2 by omega] using hrec (j.1 + 1)
      rw [hodd_sum]
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun l : Fin N => l.1 < j.1 + 1))
        (Finset.filter_subset _ _)]
      · refine Finset.sum_bij (fun l _ => l.1) ?_ ?_ ?_ ?_
        · intro l hl; exact Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
        · intro l₁ _ l₂ _ h; exact Fin.ext h
        · intro m hm
          have hm' : m < j.1 + 1 := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        · intro l _; ring
      · intro l _ hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
        rw [gaussMomPoly_coeff_gt t (2 * j.1 + 1) (2 * l.1 + 1) (by omega), mul_zero]
    have hU_tri : U.BlockTriangular id := by
      intro l j hlj
      simp only [id] at hlj
      exact gaussMomPoly_coeff_gt t (2 * j.1 + 1) (2 * l.1 + 1) (by omega)
    have hU_det : Matrix.det U = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_tri]
      apply Finset.prod_eq_one; intro j _
      exact gaussMomPoly_coeff_self t (2 * j.1 + 1)
    rw [← hMU, Matrix.det_mul, hU_det, mul_one, weylDeltaC_eq_det]
  · intro σ _
    apply Integrable.const_mul
    refine Integrable.fintype_prod (f := fun k (xk : ℝ) =>
      Complex.exp (-((xk - c k) ^ 2 / (2 * t) : ℝ) - Complex.I * ξ k * xk) *
        (xk : ℂ) ^ (2 * (σ k).1 + 1)) ?_
    intro k
    have hint := integrable_real_pow_mul_exp_neg_quad t (c k) 0 ht (2 * (σ k).1 + 1)
    refine hint.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards with xk
    simp only [norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      zero_mul, add_zero]
    have hre : (-(((xk - c k) ^ 2 / (2 * t) : ℝ) : ℂ) - Complex.I * (ξ k : ℂ) * xk).re =
        -(xk - c k) ^ 2 / (2 * t) := by
      rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
      simp [Complex.mul_re]; ring
    rw [hre, mul_comm]

end Part2BWeylDelta

/-! ## Part 2C.1: `SO(2N+1)` Haar Measure, `𝔰𝔬(2N+1)` Geometry, `W(B_N)` Embedding, and Planar Rotations -/

section Part2C1SOAlgebra

lemma haarSO_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (haarSO d) :=
  ⟨by unfold haarSO; exact Measure.haarMeasure_self⟩

lemma haarSO_isMulLeftInvariant (d : ℕ) : (haarSO d).IsMulLeftInvariant := by
  unfold haarSO; infer_instance

attribute [local instance] haarSO_isProbabilityMeasure haarSO_isMulLeftInvariant

lemma haarSO_isFiniteMeasure (d : ℕ) : IsFiniteMeasure (haarSO d) :=
  inferInstance

/-- Standard skew-symmetric basis matrix `E_{p, q} ∈ 𝔰𝔬(d)` (`(q, p) ↦ +1`, `(p, q) ↦ -1`). -/
def skewBasis (d : ℕ) (p q : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (if i = q ∧ j = p then (1 : ℝ) else 0) - (if i = p ∧ j = q then 1 else 0)

private lemma skewBasis_transpose (d : ℕ) (p q : Fin d) :
    (skewBasis d p q).transpose = -(skewBasis d p q) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewBasis, Matrix.of_apply]
  by_cases h1 : i = q ∧ j = p <;> by_cases h2 : i = p ∧ j = q <;>
    simp [h1, h2, and_comm]

private lemma skewBasis_apply_lt {d : ℕ} {p q i j : Fin d} (hpq : p < q) :
    skewBasis d p q i j =
      if i = q ∧ j = p then 1 else if i = p ∧ j = q then -1 else 0 := by
  simp only [skewBasis, Matrix.of_apply]
  by_cases h1 : i = q ∧ j = p
  · simp [h1.1, h1.2, ne_of_gt hpq]
  · by_cases h2 : i = p ∧ j = q
    · simp [h2.1, h2.2, ne_of_lt hpq]
    · simp [h1, h2]

/-- Squared Euclidean norm `‖A‖^2 = ⟨A, A⟩ = -(1/2) tr(A^2)` on `𝔰𝔬(d)`. -/
noncomputable def skewNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  skewInner A A

lemma skewInner_symm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    skewInner A B = skewInner B A := by
  unfold skewInner
  rw [Matrix.trace_mul_comm]

lemma skewInner_add_left {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    skewInner (A + B) C = skewInner A C + skewInner B C := by
  unfold skewInner
  rw [add_mul, Matrix.trace_add, mul_add]

lemma skewInner_smul_left {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    skewInner (c • A) B = c * skewInner A B := by
  unfold skewInner
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring

private lemma skewInner_smul_right {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    skewInner A (c • B) = c * skewInner A B := by
  rw [skewInner_symm, skewInner_smul_left, skewInner_symm]

lemma skewInner_conj {d : ℕ} (Q : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    skewInner (Q.1 * A * Q.1.transpose) (Q.1 * B * Q.1.transpose) = skewInner A B := by
  unfold skewInner
  have hQtQ : Q.1.transpose * Q.1 = 1 := by
    have := Q.2.1.1
    simpa [Matrix.star_eq_conjTranspose] using this
  have hQQt : Q.1 * Q.1.transpose = 1 := by
    have := Q.2.1.2
    simpa [Matrix.star_eq_conjTranspose] using this
  congr 1
  calc
    Matrix.trace ((Q.1 * A * Q.1.transpose) * (Q.1 * B * Q.1.transpose))
        = Matrix.trace (Q.1 * (A * ((Q.1.transpose * Q.1) * (B * Q.1.transpose)))) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Q.1 * (A * (B * Q.1.transpose))) := by
          rw [hQtQ, Matrix.one_mul]
    _ = Matrix.trace (A * B * (Q.1.transpose * Q.1)) := by
          rw [Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (A * B) := by rw [hQtQ, Matrix.mul_one]

private lemma skewInner_conj_left {d : ℕ} (Q : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    skewInner (Q.1 * A * Q.1.transpose) B = skewInner A (Q.1.transpose * B * Q.1) := by
  have hQt : Q⁻¹.1 = Q.1.transpose := by rfl
  have := skewInner_conj Q⁻¹ (Q.1 * A * Q.1.transpose) B
  rw [hQt] at this
  rw [← this]
  congr 1
  have hQtQ : Q.1.transpose * Q.1 = 1 := by
    have := Q.2.1.1; simpa [Matrix.star_eq_conjTranspose] using this
  calc
    Q.1.transpose * (Q.1 * A * Q.1.transpose) * Q.1.transpose.transpose
        = (Q.1.transpose * Q.1) * A * (Q.1.transpose * Q.1) := by
          rw [Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    _ = A := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]

private lemma skewInner_eq_sum_pairs {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) (hB : B.transpose = -B) :
    skewInner A B = ∑ p : Fin d, ∑ q ∈ Finset.univ.filter (fun q : Fin d => p < q), A p q * B p q := by
  have hAij : ∀ i j, A j i = -A i j := fun i j => by
    have := congrFun (congrFun hA i) j; simpa using this
  have hBij : ∀ i j, B j i = -B i j := fun i j => by
    have := congrFun (congrFun hB i) j; simpa using this
  have hAii : ∀ i, A i i = 0 := fun i => by linarith [hAij i i]
  have htr : skewInner A B = (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := by
    unfold skewInner Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]
    have hneg : ∀ i j : Fin d, A i j * B j i = -(A i j * B i j) := fun i j => by
      rw [hBij]; ring
    simp_rw [hneg, Finset.sum_neg_distrib]
    ring
  rw [htr]
  have hsplit : (∑ i : Fin d, ∑ j : Fin d, A i j * B i j) =
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j), A i j * B i j) +
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), A i j * B i j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin d => i < j))
        (Finset.univ.filter (fun j : Fin d => j < i)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
    have hji : j = i := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hj
      exact le_antisymm hj.1 hj.2
    subst hji; rw [hAii, zero_mul]
  have hlower :
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), A i j * B i j) =
      ∑ p : Fin d, ∑ q ∈ Finset.univ.filter (fun q : Fin d => p < q), A p q * B p q := by
    trans ∑ i : Fin d, ∑ j : Fin d, (if j < i then A i j * B i j else 0)
    · apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_filter]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro q _
      split_ifs with h
      · rw [hAij p q, hBij p q]; ring
      · rfl
  rw [hsplit, hlower]; ring

private lemma skewNormSq_eq_sum_pairs {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) :
    skewNormSq A = ∑ p : Fin d, ∑ q ∈ Finset.univ.filter (fun q : Fin d => p < q), (A p q) ^ 2 := by
  unfold skewNormSq
  rw [skewInner_eq_sum_pairs hA hA]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  ring

private lemma skewNormSq_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) : 0 ≤ skewNormSq A := by
  rw [skewNormSq_eq_sum_pairs hA]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private lemma skewNormSq_eq_zero_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) : skewNormSq A = 0 ↔ A = 0 := by
  rw [skewNormSq_eq_sum_pairs hA]
  have hAij : ∀ i j, A j i = -A i j := fun i j => by
    have := congrFun (congrFun hA i) j; simpa using this
  constructor
  · intro h
    ext i j
    have hall : ∀ p q : Fin d, p < q → A p q = 0 := by
      intro p q hpq
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp h p (Finset.mem_univ p)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 q
        (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq⟩)
      exact sq_eq_zero_iff.mp h2
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hall i j hij
    · simp only [Matrix.zero_apply]; linarith [hAij i i]
    · simp only [Matrix.zero_apply]; rw [hAij j i, hall j i hji, neg_zero]
  · intro h; subst h; simp

private lemma blockSkew_transpose (N : ℕ) (x : Fin N → ℝ) :
    (blockSkew N x).transpose = -(blockSkew N x) := by
  ext i j
  have hi2 := i.2
  have hj2 := j.2
  simp only [Matrix.transpose_apply, Matrix.neg_apply, blockSkew, Matrix.of_apply]
  by_cases hj : j.1 / 2 < N
  · by_cases hi : i.1 / 2 < N
    · simp only [hj, hi, ↓reduceDIte]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · congr 2; ext; dsimp only; omega
      · omega
      · rw [neg_neg]; congr 1; ext; dsimp only; omega
      · omega
      · omega
      · omega
      · omega
      · simp
    · simp only [hj, hi, ↓reduceDIte]
      split_ifs with h1 h2
      · omega
      · omega
      · simp
  · by_cases hi : i.1 / 2 < N
    · simp only [hj, hi, ↓reduceDIte]
      split_ifs with h1 h2
      · omega
      · omega
      · simp
    · simp [hj, hi]

private lemma blockSkew_add (N : ℕ) (x y : Fin N → ℝ) :
    blockSkew N (x + y) = blockSkew N x + blockSkew N y := by
  ext i j
  simp only [blockSkew, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  by_cases hi : i.1 / 2 < N
  · simp only [hi, ↓reduceDIte]
    split_ifs <;> ring
  · simp [hi]

lemma blockSkew_smul (N : ℕ) (c : ℝ) (x : Fin N → ℝ) :
    blockSkew N (fun i => c * x i) = c • blockSkew N x := by
  ext i j
  simp only [blockSkew, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i.1 / 2 < N
  · simp only [hi, ↓reduceDIte]
    split_ifs <;> ring
  · simp [hi]

lemma blockSkew_apply_pair (N : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    blockSkew N x ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ = -x i ∧
    blockSkew N x ⟨2 * i.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩ = x i := by
  constructor
  · simp only [blockSkew, Matrix.of_apply]
    have h1 : 2 * i.1 / 2 = i.1 := by omega
    simp only [h1, i.2, ↓reduceDIte, and_self, ↓reduceIte]
  · simp only [blockSkew, Matrix.of_apply]
    have h1 : (2 * i.1 + 1) / 2 = i.1 := by omega
    have hne : ¬(2 * i.1 = 2 * i.1 + 1 ∧ 2 * i.1 + 1 = 2 * i.1) := by omega
    simp only [h1, i.2, ↓reduceDIte, hne, ↓reduceIte, and_self]

lemma blockSkew_apply_other (N : ℕ) (x : Fin N → ℝ) (p q : Fin (2 * N + 1))
    (h : ¬∃ i : Fin N, (p.1 = 2 * i.1 ∧ q.1 = 2 * i.1 + 1) ∨ (p.1 = 2 * i.1 + 1 ∧ q.1 = 2 * i.1)) :
    blockSkew N x p q = 0 := by
  simp only [blockSkew, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · exfalso; exact h ⟨⟨p.1 / 2, h1⟩, Or.inl ⟨h2.2, h2.1⟩⟩
  · exfalso; exact h ⟨⟨p.1 / 2, h1⟩, Or.inr ⟨h3.1, h3.2⟩⟩
  · rfl
  · rfl

/-- Cartan projection of `A ∈ 𝔰𝔬(2N+1)` onto `ℝ^N`: `(cartanProj N A)_i = A_{2i+1, 2i}`. -/
def cartanProj (N : ℕ) (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) (i : Fin N) : ℝ :=
  A ⟨2 * i.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩

/-- Squared norm of the off-Cartan component `A - B_{cartanProj N A}` in `𝔰𝔬(2N+1)`. -/
noncomputable def perpNormSq (N : ℕ) (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) : ℝ :=
  skewNormSq (A - blockSkew N (cartanProj N A))

private lemma cartanProj_blockSkew (N : ℕ) (x : Fin N → ℝ) :
    cartanProj N (blockSkew N x) = x := by
  funext i
  exact (blockSkew_apply_pair N x i).2

lemma skewInner_blockSkew (N : ℕ) (x : Fin N → ℝ)
    {A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ} (hA : A.transpose = -A) :
    skewInner (blockSkew N x) A = ∑ i : Fin N, x i * cartanProj N A i := by
  rw [skewInner_eq_sum_pairs (blockSkew_transpose N x) hA]
  have hAij : ∀ p q, A p q = -A q p := fun p q => by
    have := congrFun (congrFun hA q) p; simpa using this
  have hstep : ∀ p : Fin (2 * N + 1),
      (∑ q ∈ Finset.univ.filter (fun q : Fin (2 * N + 1) => p < q), blockSkew N x p q * A p q) =
      if h : p.1 / 2 < N ∧ p.1 = 2 * (p.1 / 2) then
        x ⟨p.1 / 2, h.1⟩ * cartanProj N A ⟨p.1 / 2, h.1⟩
      else 0 := by
    intro p
    by_cases hp : p.1 / 2 < N ∧ p.1 = 2 * (p.1 / 2)
    · rw [dite_eq_left_of_eq_true (eq_true hp)]
      let i : Fin N := ⟨p.1 / 2, hp.1⟩
      let q0 : Fin (2 * N + 1) := ⟨2 * i.1 + 1, by omega⟩
      have hp_eq : p = ⟨2 * i.1, by omega⟩ := by ext; exact hp.2
      rw [Finset.sum_eq_single q0]
      · have hB : blockSkew N x p q0 = -x i := by
          rw [hp_eq]; exact (blockSkew_apply_pair N x i).1
        have hApq : A p q0 = -cartanProj N A i := by
          rw [hAij p q0, hp_eq]; rfl
        rw [hB, hApq]; ring
      · intro q hq hne
        have hother : blockSkew N x p q = 0 := by
          apply blockSkew_apply_other
          rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · apply hne; ext; simp only [q0, i]; omega
          · omega
        rw [hother, zero_mul]
      · intro hnot
        exfalso; apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q0, by
          show p.1 < q0.1; simp only [q0, i]; omega⟩
    · rw [dite_eq_right_of_eq_false (eq_false hp)]
      apply Finset.sum_eq_zero
      intro q hq
      have hlt : p.1 < q.1 := (Finset.mem_filter.mp hq).2
      have hother : blockSkew N x p q = 0 := by
        apply blockSkew_apply_other
        rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact hp ⟨by omega, by omega⟩
        · omega
      rw [hother, zero_mul]
  simp_rw [hstep]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun p : Fin (2 * N + 1) =>
      p.1 / 2 < N ∧ p.1 = 2 * (p.1 / 2))) (Finset.filter_subset _ _)]
  · refine Finset.sum_bij (fun p hp => ⟨p.1 / 2, (Finset.mem_filter.mp hp).2.1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.2
      have h2 := (Finset.mem_filter.mp hp₂).2.2
      have hv : p₁.1 / 2 = p₂.1 / 2 := congrArg Fin.val heq
      ext; omega
    · intro i _
      have hi2 := i.2
      refine ⟨⟨2 * i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · ext; dsimp only; omega
    · intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
  · intro p _ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [dite_eq_right_of_eq_false (eq_false hp)]

private lemma skewNormSq_blockSkew_sub (N : ℕ) (x : Fin N → ℝ)
    {A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ} (hA : A.transpose = -A) :
    skewNormSq (blockSkew N x - A) =
      (∑ i : Fin N, (x i - cartanProj N A i) ^ 2) + perpNormSq N A := by
  let c := cartanProj N A
  let P := blockSkew N (x - c)
  let Q := A - blockSkew N c
  have hQ_skew : Q.transpose = -Q := by
    simp only [Q, Matrix.transpose_sub, hA, blockSkew_transpose]; abel
  have hdec : blockSkew N x - A = P - Q := by
    have hP : P = blockSkew N x - blockSkew N c := by
      have hadd := blockSkew_add N (x - c) c
      rw [sub_add_cancel] at hadd
      exact eq_sub_of_add_eq hadd.symm
    simp only [Q, hP]; abel
  have hortho : skewInner P Q = 0 := by
    rw [skewInner_blockSkew N (x - c) hQ_skew]
    apply Finset.sum_eq_zero; intro i _
    have hQi : cartanProj N Q i = 0 := by
      simp only [Q, cartanProj, Matrix.sub_apply, (blockSkew_apply_pair N c i).2, c, sub_self]
    rw [hQi, mul_zero]
  have hPP : skewNormSq P = ∑ i : Fin N, (x i - c i) ^ 2 := by
    unfold skewNormSq
    rw [skewInner_blockSkew N (x - c) (blockSkew_transpose N (x - c))]
    apply Finset.sum_congr rfl; intro i _
    rw [cartanProj_blockSkew]
    simp only [Pi.sub_apply, sq]
  rw [hdec]
  unfold skewNormSq perpNormSq
  have hlin : skewInner (P - Q) (P - Q) = skewInner P P - 2 * skewInner P Q + skewInner Q Q := by
    have hsub1 : ∀ U V W : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ,
        skewInner (U - V) W = skewInner U W - skewInner V W := fun U V W => by
      have := skewInner_add_left U (-V) W
      rw [← sub_eq_add_neg, show -V = (-1 : ℝ) • V by simp, skewInner_smul_left] at this
      linarith
    have h1 : skewInner (P - Q) (P - Q) = skewInner P (P - Q) - skewInner Q (P - Q) := hsub1 P Q (P - Q)
    have h2 : skewInner P (P - Q) = skewInner P P - skewInner P Q := by
      rw [skewInner_symm, hsub1, skewInner_symm Q P]
    have h3 : skewInner Q (P - Q) = skewInner P Q - skewInner Q Q := by
      rw [skewInner_symm, hsub1]
    linarith
  rw [hlin, hortho]
  change skewNormSq P - 2 * 0 + skewNormSq Q = _
  rw [hPP]; ring

/-- Type-`B_N` Weyl group element `(ε, σ) ∈ {±1}^N × S_N`. -/
abbrev WeylBN (N : ℕ) := (Fin N → Bool) × Equiv.Perm (Fin N)

/-- Sign of a Weyl group element `w = (ε, σ)`. -/
def weylSignC {N : ℕ} (w : WeylBN N) : ℂ :=
  (∏ i : Fin N, if w.1 i then (-1 : ℂ) else 1) * ((Equiv.Perm.sign w.2 : ℤ) : ℂ)

/-- Action of `w = (ε, σ) ∈ W(B_N)` on `ℝ^N` (or `ℂ^N`). -/
def weylAct {N : ℕ} (w : WeylBN N) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (if w.1 i then (-1 : ℝ) else 1) * x (w.2⁻¹ i)

def weylActC {N : ℕ} (w : WeylBN N) (z : Fin N → ℂ) (i : Fin N) : ℂ :=
  (if w.1 i then (-1 : ℂ) else 1) * z (w.2⁻¹ i)

/-- Diagonal sign-flip matrix `D_ε ∈ SO(2N+1)`. -/
private def weylSignMat (N : ℕ) (ε : Fin N → Bool) :
    Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ :=
  let d : Fin (2 * N + 1) → ℝ := fun k =>
    if h : k.1 / 2 < N then
      if k.1 = 2 * (k.1 / 2) then 1 else if ε ⟨k.1 / 2, h⟩ then -1 else 1
    else ∏ i : Fin N, if ε i then (-1 : ℝ) else 1
  ⟨Matrix.diagonal d, by
    have hd2 : ∀ k, d k * d k = 1 := fun k => by
      simp only [d]
      split_ifs with h1 h2 h3
      · norm_num
      · norm_num
      · norm_num
      · rw [← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one; intro i _
        split_ifs <;> norm_num
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.one_apply]
      split_ifs with h
      · exact hd2 i
      · rfl
    · rw [Matrix.det_diagonal]
      have hprod : (∏ k : Fin (2 * N + 1), d k) =
          (∏ i : Fin N, (if ε i then (-1 : ℝ) else 1)) *
            (∏ i : Fin N, (if ε i then (-1 : ℝ) else 1)) := by
        rw [Fin.prod_univ_castSucc]
        have hlast : d (Fin.last (2 * N)) = ∏ i : Fin N, if ε i then (-1 : ℝ) else 1 := by
          simp only [d, Fin.val_last]
          simp
        rw [hlast]
        congr 1
        let f : ℕ → ℝ := fun k => if hk : k < 2 * N + 1 then d ⟨k, hk⟩ else 1
        let g : ℕ → ℝ := fun i => if hi : i < N then (if ε ⟨i, hi⟩ then (-1 : ℝ) else 1) else 1
        have h2N : ∀ m : ℕ, m ≤ N → (∏ k ∈ Finset.range (2 * m), f k) = ∏ i ∈ Finset.range m, g i := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
              Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih (by omega)]
            have heven : f (2 * m) = 1 := by
              simp only [f, show 2 * m < 2 * N + 1 by omega, ↓reduceDIte, d]
              have h1 : 2 * m / 2 < N := by omega
              have h2 : 2 * m = 2 * (2 * m / 2) := by omega
              rw [dite_eq_left_of_eq_true (eq_true h1), ite_eq_left h2]
            have hodd : f (2 * m + 1) = g m := by
              simp only [f, g, show 2 * m + 1 < 2 * N + 1 by omega, show m < N by omega, ↓reduceDIte, d]
              have h1 : (2 * m + 1) / 2 < N := by omega
              have h2 : ¬(2 * m + 1 = 2 * ((2 * m + 1) / 2)) := by omega
              have h3 : (⟨(2 * m + 1) / 2, h1⟩ : Fin N) = ⟨m, by omega⟩ := by ext; dsimp only; omega
              rw [dite_eq_left_of_eq_true (eq_true h1), ite_eq_right h2, h3]
            rw [heven, hodd, mul_one]
        have hL : (∏ x : Fin (2 * N), d x.castSucc) = ∏ k ∈ Finset.range (2 * N), f k := by
          rw [← Fin.prod_univ_eq_prod_range (fun k => f k) (2 * N)]
          apply Finset.prod_congr rfl; intro k _
          simp only [f, show k.1 < 2 * N + 1 by omega, ↓reduceDIte]; rfl
        have hR : (∏ i : Fin N, if ε i then (-1 : ℝ) else 1) = ∏ i ∈ Finset.range N, g i := by
          rw [← Fin.prod_univ_eq_prod_range (fun i => g i) N]
          apply Finset.prod_congr rfl; intro i _
          simp only [g, i.2, ↓reduceDIte]
        rw [hL, hR, h2N N (le_refl N)]
      rw [hprod, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one; intro i _
      split_ifs <;> norm_num⟩

/-- Lift a permutation `σ ∈ S_N` to `Equiv.Perm (Fin (2N+1))` acting on pairs `(2i, 2i+1)`. -/
private def liftBlockPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (2 * N + 1)) where
  toFun k :=
    if h : k.1 / 2 < N then ⟨2 * (σ ⟨k.1 / 2, h⟩).1 + k.1 % 2, by have := (σ ⟨k.1 / 2, h⟩).2; omega⟩
    else k
  invFun k :=
    if h : k.1 / 2 < N then ⟨2 * (σ⁻¹ ⟨k.1 / 2, h⟩).1 + k.1 % 2, by have := (σ⁻¹ ⟨k.1 / 2, h⟩).2; omega⟩
    else k
  left_inv k := by
    by_cases h : k.1 / 2 < N
    · simp only [h, ↓reduceDIte]
      have h2 : (2 * (σ ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2 = (σ ⟨k.1 / 2, h⟩).1 := by omega
      have hlt : (2 * (σ ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2 < N := by
        rw [h2]; exact (σ ⟨k.1 / 2, h⟩).2
      simp only [hlt, ↓reduceDIte]
      ext
      have hsub : (⟨(2 * (σ ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2, hlt⟩ : Fin N) = σ ⟨k.1 / 2, h⟩ := by
        ext; exact h2
      dsimp only
      simp only [hsub, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      omega
    · simp [h]
  right_inv k := by
    by_cases h : k.1 / 2 < N
    · simp only [h, ↓reduceDIte]
      have h2 : (2 * (σ⁻¹ ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2 = (σ⁻¹ ⟨k.1 / 2, h⟩).1 := by omega
      have hlt : (2 * (σ⁻¹ ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2 < N := by
        rw [h2]; exact (σ⁻¹ ⟨k.1 / 2, h⟩).2
      simp only [hlt, ↓reduceDIte]
      ext
      have hsub : (⟨(2 * (σ⁻¹ ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2, hlt⟩ : Fin N) = σ⁻¹ ⟨k.1 / 2, h⟩ := by
        ext; exact h2
      dsimp only
      simp only [hsub]
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      omega
    · simp [h]

private lemma liftBlockPerm_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    liftBlockPerm (σ * τ) = liftBlockPerm σ * liftBlockPerm τ := by
  ext k
  simp only [Equiv.Perm.mul_apply, liftBlockPerm, Equiv.coe_fn_mk]
  by_cases h : k.1 / 2 < N
  · simp only [h, ↓reduceDIte]
    have h2 : (2 * (τ ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2 = (τ ⟨k.1 / 2, h⟩).1 := by omega
    have hlt : (2 * (τ ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2 < N := by rw [h2]; exact (τ ⟨k.1 / 2, h⟩).2
    simp only [hlt, ↓reduceDIte]
    have hsub : (⟨(2 * (τ ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2, hlt⟩ : Fin N) = τ ⟨k.1 / 2, h⟩ := by
      ext; exact h2
    simp only [hsub]
    have hmod : (2 * (τ ⟨k.1 / 2, h⟩).1 + k.1 % 2) % 2 = k.1 % 2 := by omega
    rw [hmod]
  · simp [h]

private lemma liftBlockPerm_swap {N : ℕ} (i j : Fin N) :
    liftBlockPerm (Equiv.swap i j) =
      Equiv.swap (⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) ⟨2 * j.1, by omega⟩ *
      Equiv.swap (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) ⟨2 * j.1 + 1, by omega⟩ := by
  have hi2 := i.2
  have hj2 := j.2
  ext k
  have hk2 := k.2
  simp only [liftBlockPerm, Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
  by_cases hij : i = j
  · subst hij; simp only [Equiv.swap_self, Equiv.refl_apply]
    split_ifs
    · dsimp only; omega
    · rfl
  · by_cases h : k.1 / 2 < N
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      by_cases hki : k.1 = 2 * i.1
      · have hsub : (⟨k.1 / 2, h⟩ : Fin N) = i := by ext; dsimp only; omega
        have hk1 : k = ⟨2 * i.1, by omega⟩ := by ext; dsimp only; omega
        have hne1 : k ≠ ⟨2 * i.1 + 1, by omega⟩ := by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have hne2 : k ≠ ⟨2 * j.1 + 1, by omega⟩ := by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        dsimp only
        rw [hsub, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hk1,
          Equiv.swap_apply_left]
        dsimp only; omega
      · by_cases hkj : k.1 = 2 * j.1
        · have hsub : (⟨k.1 / 2, h⟩ : Fin N) = j := by ext; dsimp only; omega
          have hk1 : k = ⟨2 * j.1, by omega⟩ := by ext; dsimp only; omega
          have hne1 : k ≠ ⟨2 * i.1 + 1, by omega⟩ := by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          have hne2 : k ≠ ⟨2 * j.1 + 1, by omega⟩ := by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          dsimp only
          rw [hsub, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hk1,
            Equiv.swap_apply_right]
          dsimp only; omega
        · by_cases hki1 : k.1 = 2 * i.1 + 1
          · have hsub : (⟨k.1 / 2, h⟩ : Fin N) = i := by ext; dsimp only; omega
            have hk1 : k = ⟨2 * i.1 + 1, by omega⟩ := by ext; dsimp only; omega
            have hne1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * i.1, by omega⟩ := by
              intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
            have hne2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * j.1, by omega⟩ := by
              intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
            dsimp only
            rw [hsub, Equiv.swap_apply_left, hk1, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            dsimp only; omega
          · by_cases hkj1 : k.1 = 2 * j.1 + 1
            · have hsub : (⟨k.1 / 2, h⟩ : Fin N) = j := by ext; dsimp only; omega
              have hk1 : k = ⟨2 * j.1 + 1, by omega⟩ := by ext; dsimp only; omega
              have hne1 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * i.1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
              have hne2 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * j.1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
              dsimp only
              rw [hsub, Equiv.swap_apply_right, hk1, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              dsimp only; omega
            · have hni : (⟨k.1 / 2, h⟩ : Fin N) ≠ i := by
                intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
              have hnj : (⟨k.1 / 2, h⟩ : Fin N) ≠ j := by
                intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
              have h1 : k ≠ ⟨2 * i.1, by omega⟩ := fun heq => hki (congrArg Fin.val heq)
              have h2 : k ≠ ⟨2 * j.1, by omega⟩ := fun heq => hkj (congrArg Fin.val heq)
              have h3 : k ≠ ⟨2 * i.1 + 1, by omega⟩ := fun heq => hki1 (congrArg Fin.val heq)
              have h4 : k ≠ ⟨2 * j.1 + 1, by omega⟩ := fun heq => hkj1 (congrArg Fin.val heq)
              simp only [Equiv.swap_apply_of_ne_of_ne hni hnj, Equiv.swap_apply_of_ne_of_ne h3 h4,
                Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.val_mk]
              omega
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have h1 : k ≠ ⟨2 * i.1, by omega⟩ := by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      have h2 : k ≠ ⟨2 * j.1, by omega⟩ := by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      have h3 : k ≠ ⟨2 * i.1 + 1, by omega⟩ := by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      have h4 : k ≠ ⟨2 * j.1 + 1, by omega⟩ := by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma sign_liftBlockPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm.sign (liftBlockPerm σ) = 1 := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : liftBlockPerm (1 : Equiv.Perm (Fin N)) = 1 := by
      ext k; simp only [liftBlockPerm, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
      split_ifs
      · dsimp only; omega
      · rfl
    rw [h1, map_one]
  | swap_mul f x y hxy ih =>
    rw [liftBlockPerm_mul, map_mul, ih, mul_one, liftBlockPerm_swap, map_mul]
    have hne1 : (⟨2 * x.1, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * y.1, by omega⟩ := by
      intro heq; apply hxy; ext; have := congrArg Fin.val heq; dsimp only at this; omega
    have hne2 : (⟨2 * x.1 + 1, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * y.1 + 1, by omega⟩ := by
      intro heq; apply hxy; ext; have := congrArg Fin.val heq; dsimp only at this; omega
    rw [Equiv.Perm.sign_swap hne1, Equiv.Perm.sign_swap hne2]
    norm_num

/-- Block-permutation matrix `P_σ ∈ SO(2N+1)` sending `B_x ↦ B_{x ∘ σ⁻¹}`. -/
private def weylPermMat (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ :=
  ⟨Equiv.Perm.permMatrix ℝ (liftBlockPerm σ⁻¹), by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      simp only [Matrix.transpose_permMatrix, Matrix.mul_apply, Equiv.Perm.permMatrix,
        PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
        Matrix.one_apply]
      rw [Finset.sum_eq_single (liftBlockPerm σ⁻¹ i)]
      · simp only [↓reduceIte, one_mul]
        have hinv : (liftBlockPerm σ⁻¹)⁻¹ (liftBlockPerm σ⁻¹ i) = i := Equiv.symm_apply_apply _ _
        rw [hinv]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Matrix.det_permutation, sign_liftBlockPerm]; simp⟩

/-- Explicit embedding `W(B_N) ↪ SO(2N+1)`. -/
private def weylMat (N : ℕ) (w : WeylBN N) :
    Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ :=
  weylSignMat N w.1 * weylPermMat N w.2

private lemma weylPermMat_conj_apply (N : ℕ) (σ : Equiv.Perm (Fin N))
    (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) (p q : Fin (2 * N + 1)) :
    ((weylPermMat N σ).1 * A * (weylPermMat N σ).1.transpose) p q =
      A (liftBlockPerm σ⁻¹ p) (liftBlockPerm σ⁻¹ q) := by
  simp only [weylPermMat, Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  rw [Finset.sum_eq_single (liftBlockPerm σ⁻¹ q)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (liftBlockPerm σ⁻¹ p)]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro k _ hk; simp [Ne.symm hk]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma weylSignMat_conj_apply (N : ℕ) (ε : Fin N → Bool)
    (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) (p q : Fin (2 * N + 1)) :
    ((weylSignMat N ε).1 * A * (weylSignMat N ε).1.transpose) p q =
      (weylSignMat N ε).1 p p * A p q * (weylSignMat N ε).1 q q := by
  simp only [weylSignMat, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply_eq]

private lemma weylMat_conj_blockSkew (N : ℕ) (w : WeylBN N) (x : Fin N → ℝ) :
    (weylMat N w).1 * blockSkew N x * (weylMat N w).1.transpose = blockSkew N (weylAct w x) := by
  have hperm : (weylPermMat N w.2).1 * blockSkew N x * (weylPermMat N w.2).1.transpose =
      blockSkew N (fun i => x (w.2⁻¹ i)) := by
    ext p q
    rw [weylPermMat_conj_apply]
    simp only [blockSkew, Matrix.of_apply, liftBlockPerm, Equiv.coe_fn_mk]
    by_cases hp : p.1 / 2 < N
    · have hp' : (2 * (w.2⁻¹ ⟨p.1 / 2, hp⟩).1 + p.1 % 2) / 2 < N := by
        have := (w.2⁻¹ ⟨p.1 / 2, hp⟩).2; omega
      simp only [hp, hp', ↓reduceDIte]
      by_cases hq : q.1 / 2 < N
      · simp only [hq, ↓reduceDIte]
        have hdiv : (2 * (w.2⁻¹ ⟨p.1 / 2, hp⟩).1 + p.1 % 2) / 2 = (w.2⁻¹ ⟨p.1 / 2, hp⟩).1 := by omega
        have hsub : (⟨(2 * (w.2⁻¹ ⟨p.1 / 2, hp⟩).1 + p.1 % 2) / 2, hp'⟩ : Fin N) =
            w.2⁻¹ ⟨p.1 / 2, hp⟩ := by ext; exact hdiv
        rw [hsub]
        have heq_idx : (w.2⁻¹ ⟨q.1 / 2, hq⟩).1 = (w.2⁻¹ ⟨p.1 / 2, hp⟩).1 ↔ q.1 / 2 = p.1 / 2 := by
          constructor
          · intro h
            have hfin : w.2⁻¹ ⟨q.1 / 2, hq⟩ = w.2⁻¹ ⟨p.1 / 2, hp⟩ := Fin.ext h
            exact congrArg Fin.val (w.2⁻¹.injective hfin)
          · intro h
            have hfin : (⟨q.1 / 2, hq⟩ : Fin N) = ⟨p.1 / 2, hp⟩ := Fin.ext h
            rw [hfin]
        split_ifs with h1 h2 h3 h4 h5 h6
        · rfl
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · rfl
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · rfl
      · simp only [hq, ↓reduceDIte]
        have hdiv : (2 * (w.2⁻¹ ⟨p.1 / 2, hp⟩).1 + p.1 % 2) / 2 = (w.2⁻¹ ⟨p.1 / 2, hp⟩).1 := by omega
        have hlt1 : 2 * (w.2⁻¹ ⟨p.1 / 2, hp⟩).1 + 1 < 2 * N := by
          have := (w.2⁻¹ ⟨p.1 / 2, hp⟩).2; omega
        have hqge : 2 * N ≤ q.1 := by omega
        split_ifs <;> first | rfl | omega
    · simp only [hp, ↓reduceDIte]
  have hsign : ∀ z : Fin N → ℝ,
      (weylSignMat N w.1).1 * blockSkew N z * (weylSignMat N w.1).1.transpose =
        blockSkew N (fun i => (if w.1 i then (-1 : ℝ) else 1) * z i) := by
    intro z
    ext p q
    rw [weylSignMat_conj_apply]
    by_cases hpair : ∃ i : Fin N, (p.1 = 2 * i.1 ∧ q.1 = 2 * i.1 + 1) ∨
        (p.1 = 2 * i.1 + 1 ∧ q.1 = 2 * i.1)
    · rcases hpair with ⟨i, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩
      · have hp' : p = ⟨2 * i.1, by omega⟩ := Fin.ext hp
        have hq' : q = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext hq
        rw [hp', hq', (blockSkew_apply_pair N z i).1, (blockSkew_apply_pair N _ i).1]
        have hi2 := i.2
        have h1 : (2 * i.1) / 2 < N := by omega
        have h2 : 2 * i.1 = 2 * ((2 * i.1) / 2) := by omega
        have h3 : (2 * i.1 + 1) / 2 < N := by omega
        have h4 : ¬(2 * i.1 + 1 = 2 * ((2 * i.1 + 1) / 2)) := by omega
        have hsub : (⟨(2 * i.1 + 1) / 2, h3⟩ : Fin N) = i := by ext; dsimp only; omega
        simp only [weylSignMat, Matrix.diagonal_apply_eq]
        rw [dite_eq_left_of_eq_true (eq_true h1), ite_eq_left h2,
          dite_eq_left_of_eq_true (eq_true h3), ite_eq_right h4, hsub]
        ring
      · have hp' : p = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext hp
        have hq' : q = ⟨2 * i.1, by omega⟩ := Fin.ext hq
        rw [hp', hq', (blockSkew_apply_pair N z i).2, (blockSkew_apply_pair N _ i).2]
        have hi2 := i.2
        have h1 : (2 * i.1 + 1) / 2 < N := by omega
        have h2 : ¬(2 * i.1 + 1 = 2 * ((2 * i.1 + 1) / 2)) := by omega
        have h3 : (2 * i.1) / 2 < N := by omega
        have h4 : 2 * i.1 = 2 * ((2 * i.1) / 2) := by omega
        have hsub : (⟨(2 * i.1 + 1) / 2, h1⟩ : Fin N) = i := by ext; dsimp only; omega
        simp only [weylSignMat, Matrix.diagonal_apply_eq]
        rw [dite_eq_left_of_eq_true (eq_true h1), ite_eq_right h2,
          dite_eq_left_of_eq_true (eq_true h3), ite_eq_left h4, hsub]
        ring
    · rw [blockSkew_apply_other N z p q hpair, blockSkew_apply_other N _ p q hpair]
      ring
  have hassoc : (weylMat N w).1 * blockSkew N x * (weylMat N w).1.transpose =
      (weylSignMat N w.1).1 * ((weylPermMat N w.2).1 * blockSkew N x * (weylPermMat N w.2).1.transpose) *
        (weylSignMat N w.1).1.transpose := by
    simp only [weylMat, Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hassoc, hperm, hsign]
  rfl

private lemma weylMat_cartanProj (N : ℕ) (w : WeylBN N)
    {A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ} (_hA : A.transpose = -A) :
    cartanProj N ((weylMat N w).1 * A * (weylMat N w).1.transpose) = weylAct w (cartanProj N A) := by
  funext i
  have h1 : (weylMat N w).1 * A * (weylMat N w).1.transpose =
      (weylSignMat N w.1).1 * ((weylPermMat N w.2).1 * A * (weylPermMat N w.2).1.transpose) *
        (weylSignMat N w.1).1.transpose := by
    simp only [weylMat, Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  unfold cartanProj
  rw [h1, weylSignMat_conj_apply, weylPermMat_conj_apply]
  have hi2 := i.2
  have hp1 : (2 * i.1 + 1) / 2 < N := by omega
  have hp2 : ¬(2 * i.1 + 1 = 2 * ((2 * i.1 + 1) / 2)) := by omega
  have hq1 : (2 * i.1) / 2 < N := by omega
  have hq2 : 2 * i.1 = 2 * ((2 * i.1) / 2) := by omega
  have hsub1 : (⟨(2 * i.1 + 1) / 2, hp1⟩ : Fin N) = i := by ext; dsimp only; omega
  have hsub2 : (⟨(2 * i.1) / 2, hq1⟩ : Fin N) = i := by ext; dsimp only; omega
  have hs1 : (weylSignMat N w.1).1 ⟨2 * i.1 + 1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ =
      if w.1 i then (-1 : ℝ) else 1 := by
    simp only [weylSignMat, Matrix.diagonal_apply_eq]
    rw [dite_eq_left_of_eq_true (eq_true hp1), ite_eq_right hp2, hsub1]
  have hs2 : (weylSignMat N w.1).1 ⟨2 * i.1, by omega⟩ ⟨2 * i.1, by omega⟩ = 1 := by
    simp only [weylSignMat, Matrix.diagonal_apply_eq]
    rw [dite_eq_left_of_eq_true (eq_true hq1), ite_eq_left hq2]
  have hlp1 : liftBlockPerm w.2⁻¹ ⟨2 * i.1 + 1, by omega⟩ = ⟨2 * (w.2⁻¹ i).1 + 1, by
      have := (w.2⁻¹ i).2; omega⟩ := by
    ext; simp only [liftBlockPerm, Equiv.coe_fn_mk]
    rw [dite_eq_left_of_eq_true (eq_true hp1)]; simp only [hsub1]; omega
  have hlp2 : liftBlockPerm w.2⁻¹ ⟨2 * i.1, by omega⟩ = ⟨2 * (w.2⁻¹ i).1, by
      have := (w.2⁻¹ i).2; omega⟩ := by
    ext; simp only [liftBlockPerm, Equiv.coe_fn_mk]
    rw [dite_eq_left_of_eq_true (eq_true hq1)]; simp only [hsub2]; omega
  rw [hs1, hs2, hlp1, hlp2, mul_one]
  rfl

private lemma weylMat_perpNormSq (N : ℕ) (w : WeylBN N)
    {A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ} (hA : A.transpose = -A) :
    perpNormSq N ((weylMat N w).1 * A * (weylMat N w).1.transpose) = perpNormSq N A := by
  unfold perpNormSq skewNormSq
  rw [weylMat_cartanProj N w hA, ← weylMat_conj_blockSkew N w (cartanProj N A)]
  have hsub : (weylMat N w).1 * A * (weylMat N w).1.transpose -
      (weylMat N w).1 * blockSkew N (cartanProj N A) * (weylMat N w).1.transpose =
      (weylMat N w).1 * (A - blockSkew N (cartanProj N A)) * (weylMat N w).1.transpose := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub, skewInner_conj]

private lemma weylDeltaC_weylAct (N : ℕ) (w : WeylBN N) (z : Fin N → ℂ) :
    weylDeltaC N (weylActC w z) = weylSignC w * weylDeltaC N z := by
  rw [weylDeltaC_eq_det, weylDeltaC_eq_det]
  have hmat : (Matrix.of fun i j : Fin N => (weylActC w z i) ^ (2 * j.1 + 1)) =
      Matrix.diagonal (fun i : Fin N => if w.1 i then (-1 : ℂ) else 1) *
        (Matrix.of fun i j : Fin N => z i ^ (2 * j.1 + 1)).submatrix (w.2⁻¹ : Equiv.Perm (Fin N)) id := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.submatrix_apply, id_eq, weylActC, mul_pow]
    congr 1
    by_cases h : w.1 i
    · simp [h, pow_succ]
    · simp [h]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute, Equiv.Perm.sign_inv]
  unfold weylSignC
  ring

/-- Helper: build an `SO(d)` matrix acting on 2 indices `a ≠ b` by a planar rotation `(c, s)`. -/
private def planarRotSO {d : ℕ} (a b : Fin d) (hab : a ≠ b) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Matrix.specialOrthogonalGroup (Fin d) ℝ :=
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
    if i = a ∧ j = a then c
    else if i = a ∧ j = b then s
    else if i = b ∧ j = a then -s
    else if i = b ∧ j = b then c
    else if i = j then 1
    else 0
  ⟨Q, by
    have horth : Q * Q.transpose = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      by_cases hi : i = a
      · subst i
        have hsum : ∀ k : Fin d, Q a k * Q j k =
            (if k = a then c * Q j a else if k = b then s * Q j b else 0) := by
          intro k
          by_cases hka : k = a
          · subst k; simp [Q]
          · by_cases hkb : k = b
            · subst k; simp [Q, hab.symm]
            · simp [Q, hka, hkb, Ne.symm hka]
        simp_rw [hsum]
        rw [Finset.sum_eq_add a b hab (fun k _ hk => by simp [hk.1, hk.2])
          (fun h => absurd (Finset.mem_univ a) h) (fun h => absurd (Finset.mem_univ b) h)]
        simp only [↓reduceIte, hab.symm]
        by_cases hja : j = a
        · subst j; simp [Q, hab.symm]; linarith
        · by_cases hjb : j = b
          · subst j; simp [Q, hab, hab.symm]; ring
          · simp [Q, hja, hjb, Ne.symm hja]
      · by_cases hib : i = b
        · subst i
          have hsum : ∀ k : Fin d, Q b k * Q j k =
              (if k = a then -s * Q j a else if k = b then c * Q j b else 0) := by
            intro k
            by_cases hka : k = a
            · subst k; simp [Q, hab.symm]
            · by_cases hkb : k = b
              · subst k; simp [Q, hab.symm]
              · simp [Q, hka, hkb, Ne.symm hkb]
          simp_rw [hsum]
          rw [Finset.sum_eq_add a b hab (fun k _ hk => by simp [hk.1, hk.2])
            (fun h => absurd (Finset.mem_univ a) h) (fun h => absurd (Finset.mem_univ b) h)]
          simp only [↓reduceIte, hab.symm]
          by_cases hja : j = a
          · subst j; simp [Q, hab.symm]; ring
          · by_cases hjb : j = b
            · subst j; simp [Q, hab.symm]; linarith
            · simp [Q, hja, hjb, hab.symm, Ne.symm hjb]
        · rw [Finset.sum_eq_single i]
          · have hQi : Q i i = 1 := by simp [Q, hi, hib]
            rw [hQi, one_mul]
            by_cases hij : i = j
            · subst hij; simp [hQi]
            · simp [Q, hi, hib, hij, Ne.symm hij]
          · intro k _ hki
            have hQik : Q i k = 0 := by simp [Q, hi, hib, Ne.symm hki]
            rw [hQik, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff]
      exact horth
    · -- Determinant of planar rotation Q equals c^2 + s^2 = 1
      rw [Matrix.det_apply']
      -- Only permutations fixing all k ∉ {a, b} contribute: id and swap a b!
      have hsupp : ∀ σ : Equiv.Perm (Fin d),
          σ ≠ 1 → σ ≠ Equiv.swap a b →
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin d, Q (σ k) k = 0 := by
        intro σ h1 hswap
        suffices ∃ k : Fin d, Q (σ k) k = 0 by
          rcases this with ⟨k, hk⟩
          rw [Finset.prod_eq_zero (f := fun j => Q (σ j) j) (Finset.mem_univ k) hk, mul_zero]
        by_contra hall
        push Not at hall
        have hfix : ∀ k : Fin d, k ≠ a → k ≠ b → σ k = k := by
          intro k hka hkb
          have hne := hall k
          by_contra hsk
          have h0 : Q (σ k) k = 0 := by
            simp only [Q, Matrix.of_apply, hka, hkb, and_false, ↓reduceIte, hsk]
          exact hne h0
        have hσa : σ a = a ∨ σ a = b := by
          by_contra hnot; push Not at hnot
          have h0 : Q (σ a) a = 0 := by
            simp only [Q, Matrix.of_apply, hnot.1, hnot.2, false_and, ↓reduceIte]
          exact hall a h0
        rcases hσa with haa | hab'
        · apply h1; ext k
          by_cases hka : k = a
          · subst k; exact congrArg Fin.val haa
          · by_cases hkb : k = b
            · subst k
              have hσb : σ b = a ∨ σ b = b := by
                by_contra hnot; push Not at hnot
                have h0 : Q (σ b) b = 0 := by simp [Q, hnot.1, hnot.2]
                exact hall b h0
              rcases hσb with hba | hbb
              · exact absurd (σ.injective (hba.trans haa.symm)) hab.symm
              · exact congrArg Fin.val hbb
            · exact congrArg Fin.val (hfix k hka hkb)
        · apply hswap; ext k
          by_cases hka : k = a
          · subst k; rw [Equiv.swap_apply_left]; exact congrArg Fin.val hab'
          · by_cases hkb : k = b
            · subst k; rw [Equiv.swap_apply_right]
              have hσb : σ b = a ∨ σ b = b := by
                by_contra hnot; push Not at hnot
                have h0 : Q (σ b) b = 0 := by simp [Q, hnot.1, hnot.2]
                exact hall b h0
              rcases hσb with hba | hbb
              · exact congrArg Fin.val hba
              · exact absurd (σ.injective (hbb.trans hab'.symm)) hab.symm
            · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]; exact congrArg Fin.val (hfix k hka hkb)
      have hne_swap : (1 : Equiv.Perm (Fin d)) ≠ Equiv.swap a b := by
        intro h
        have := congrArg (fun τ : Equiv.Perm (Fin d) => τ a) h
        simp [Equiv.swap_apply_left] at this
        exact hab this
      rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin d)) (Equiv.swap a b) hne_swap
        (fun σ _ h1 => hsupp σ h1.1 h1.2) (fun h => absurd (Finset.mem_univ _) h)
        (fun h => absurd (Finset.mem_univ _) h)]
      have hp1 : ∏ k : Fin d, Q k k = c * c := by
        rw [Finset.prod_eq_mul a b hab (fun k _ hk => by simp [Q, hk.1, hk.2])
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
        simp [Q, hab.symm]
      have hp2 : ∏ k : Fin d, Q (Equiv.swap a b k) k = (-s) * s := by
        rw [Finset.prod_eq_mul a b hab (fun k _ hk => by
            rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]; simp [Q, hk.1, hk.2])
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
        simp [Q, Equiv.swap_apply_left, Equiv.swap_apply_right, hab, hab.symm]
      simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
        Equiv.Perm.sign_swap hab, Units.val_neg, Int.cast_neg]
      rw [hp1, hp2]
      linarith⟩

/-- `90°` planar rotation in the `i`-th `2×2` block of `ℝ^{2N+1}`. -/
private def rot90SO (N : ℕ) (i : Fin N) : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ :=
  planarRotSO ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega) 0 (-1) (by norm_num)

private lemma planarRotSO_apply_eq {d : ℕ} (a b : Fin d) (hab : a ≠ b) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (i j : Fin d) :
    (planarRotSO a b hab c s hcs).1 i j =
      if i = a ∧ j = a then c
      else if i = a ∧ j = b then s
      else if i = b ∧ j = a then -s
      else if i = b ∧ j = b then c
      else if i = j then 1
      else 0 := by
  simp [planarRotSO]

private lemma planarRotSO_mul_apply {d : ℕ} (a b : Fin d) (hab : a ≠ b) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (A : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d) :
    ((planarRotSO a b hab c s hcs).1 * A) p q =
      if p = a then c * A a q + s * A b q
      else if p = b then -s * A a q + c * A b q
      else A p q := by
  simp only [Matrix.mul_apply, planarRotSO_apply_eq]
  by_cases hpa : p = a
  · subst p
    rw [Finset.sum_eq_add a b hab
      (fun k _ hk => by simp [hk.1, hk.2, hk.1.symm, hab])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    simp [hab.symm]
  · by_cases hpb : p = b
    · subst p
      rw [Finset.sum_eq_add a b hab
        (fun k _ hk => by simp [hk.1, hk.2, hk.2.symm, hab.symm])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      simp [hab.symm]
    · rw [Finset.sum_eq_single p]
      · simp [hpa, hpb]
      · intro k _ hkp; simp [hpa, hpb, Ne.symm hkp]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma mul_planarRotSO_transpose_apply {d : ℕ} (a b : Fin d) (hab : a ≠ b) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (A : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d) :
    (A * (planarRotSO a b hab c s hcs).1.transpose) p q =
      if q = a then A p a * c + A p b * s
      else if q = b then A p a * (-s) + A p b * c
      else A p q := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, planarRotSO_apply_eq]
  by_cases hqa : q = a
  · subst q
    rw [Finset.sum_eq_add a b hab
      (fun k _ hk => by simp [hk.1, hk.2, hk.1.symm, hab])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    simp [hab.symm]
  · by_cases hqb : q = b
    · subst q
      rw [Finset.sum_eq_add a b hab
        (fun k _ hk => by simp [hk.1, hk.2, hk.2.symm, hab.symm])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      simp [hab.symm]
    · rw [Finset.sum_eq_single q]
      · simp [hqa, hqb]
      · intro k _ hkq; simp [hqa, hqb, Ne.symm hkq]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma rot90SO_conj_blockSkew (N : ℕ) (i : Fin N) (x : Fin N → ℝ) :
    (rot90SO N i).1 * blockSkew N x * (rot90SO N i).1.transpose = blockSkew N x := by
  let a : Fin (2 * N + 1) := ⟨2 * i.1, by omega⟩
  let b : Fin (2 * N + 1) := ⟨2 * i.1 + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp only [a, b] at this; omega
  have hAA : blockSkew N x a a = 0 := blockSkew_apply_other N x a a (by
    rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [a] at h1 h2 <;> omega)
  have hBB : blockSkew N x b b = 0 := blockSkew_apply_other N x b b (by
    rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [b] at h1 h2 <;> omega)
  have hAB : blockSkew N x a b = -x i := (blockSkew_apply_pair N x i).1
  have hBA : blockSkew N x b a = x i := (blockSkew_apply_pair N x i).2
  have hAout : ∀ q, q ≠ a → q ≠ b → blockSkew N x a q = 0 := fun q _ hqb =>
    blockSkew_apply_other N x a q (by
      rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact hqb (by ext; simp only [a, b] at h1 ⊢; omega)
      · simp only [a] at h1; omega)
  have hBout : ∀ q, q ≠ a → q ≠ b → blockSkew N x b q = 0 := fun q hqa _ =>
    blockSkew_apply_other N x b q (by
      rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · simp only [b] at h1; omega
      · exact hqa (by ext; simp only [a, b] at h1 ⊢; omega))
  have houtA : ∀ p, p ≠ a → p ≠ b → blockSkew N x p a = 0 := fun p _ hpb =>
    blockSkew_apply_other N x p a (by
      rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · simp only [a] at h2; omega
      · exact hpb (by ext; simp only [a, b] at h2 ⊢; omega))
  have houtB : ∀ p, p ≠ a → p ≠ b → blockSkew N x p b = 0 := fun p hpa _ =>
    blockSkew_apply_other N x p b (by
      rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact hpa (by ext; simp only [a, b] at h2 ⊢; omega)
      · simp only [b] at h2; omega)
  ext p q
  change ((planarRotSO a b hab 0 (-1) (by norm_num)).1 * blockSkew N x *
    (planarRotSO a b hab 0 (-1) (by norm_num)).1.transpose) p q = blockSkew N x p q
  rw [mul_planarRotSO_transpose_apply, planarRotSO_mul_apply, planarRotSO_mul_apply,
    planarRotSO_mul_apply]
  by_cases hqa : q = a
  · rw [hqa]; simp only [↓reduceIte]
    by_cases hpa : p = a
    · rw [hpa]; simp only [↓reduceIte, hAA, hBB]; ring
    · by_cases hpb : p = b
      · rw [hpb]; simp only [hab.symm, ↓reduceIte, hAB, hBA]; ring
      · simp only [hpa, hpb, ↓reduceIte, houtA p hpa hpb, houtB p hpa hpb]; ring
  · by_cases hqb : q = b
    · rw [hqb]; simp only [hab.symm, ↓reduceIte]
      by_cases hpa : p = a
      · rw [hpa]; simp only [↓reduceIte, hAB, hBA]; ring
      · by_cases hpb : p = b
        · rw [hpb]; simp only [hab.symm, ↓reduceIte, hAA, hBB]; ring
        · simp only [hpa, hpb, ↓reduceIte, houtA p hpa hpb, houtB p hpa hpb]; ring
    · simp only [hqa, hqb, ↓reduceIte]
      by_cases hpa : p = a
      · rw [hpa]; simp only [↓reduceIte, hAout q hqa hqb, hBout q hqa hqb]; ring
      · by_cases hpb : p = b
        · rw [hpb]; simp only [hab.symm, ↓reduceIte, hAout q hqa hqb, hBout q hqa hqb]; ring
        · simp only [hpa, hpb, ↓reduceIte]

private lemma rot90SO_conj_skewBasis (N : ℕ) (i : Fin N) (q : Fin (2 * N + 1))
    (hq1 : q.1 ≠ 2 * i.1) (hq2 : q.1 ≠ 2 * i.1 + 1) :
    (rot90SO N i).1 * skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ q * (rot90SO N i).1.transpose =
      skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ q := by
  let a : Fin (2 * N + 1) := ⟨2 * i.1, by omega⟩
  let b : Fin (2 * N + 1) := ⟨2 * i.1 + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp only [a, b] at this; omega
  have hqa : q ≠ a := fun h => hq1 (congrArg Fin.val h)
  have hqb : q ≠ b := fun h => hq2 (congrArg Fin.val h)
  ext p r
  change ((planarRotSO a b hab 0 (-1) (by norm_num)).1 * skewBasis (2 * N + 1) a q *
    (planarRotSO a b hab 0 (-1) (by norm_num)).1.transpose) p r = skewBasis (2 * N + 1) b q p r
  rw [mul_planarRotSO_transpose_apply, planarRotSO_mul_apply, planarRotSO_mul_apply,
    planarRotSO_mul_apply]
  by_cases hra : r = a
  · rw [hra]; simp only [↓reduceIte]
    by_cases hpa : p = a
    · rw [hpa]; simp [skewBasis, hqa.symm, hqb.symm]
    · by_cases hpb : p = b
      · rw [hpb]; simp [skewBasis, hab.symm, hqa.symm, hqb.symm]
      · simp [skewBasis, hab, hab.symm, hqa.symm, hqb.symm, hpa, hpb]
  · by_cases hrb : r = b
    · rw [hrb]; simp only [hab.symm, ↓reduceIte]
      by_cases hpa : p = a
      · rw [hpa]; simp [skewBasis, hqa.symm, hqb.symm]
      · by_cases hpb : p = b
        · rw [hpb]; simp [skewBasis, hab.symm, hqa.symm, hqb.symm]
        · by_cases hpq : p = q
          · rw [hpq]; simp [skewBasis, hqa, hqb, hqa.symm]
          · simp [skewBasis, hqa.symm, hpa, hpb, hpq]
    · simp only [hra, hrb, ↓reduceIte]
      by_cases hpa : p = a
      · rw [hpa]; simp [skewBasis, hab, hab.symm, hqa.symm, hqb.symm, hra, hrb]
      · by_cases hpb : p = b
        · rw [hpb]
          by_cases hrq : r = q
          · rw [hrq]; simp [skewBasis, hab.symm, hqa, hqb]
          · simp [skewBasis, hab.symm, hqa.symm, hqb.symm, hra, hrb, hrq]
        · simp [skewBasis, hpa, hpb, hra, hrb]

/-- Explicit `SO(2N+1)` conjugation of plane-to-axis perturbation `B_x + s E_{2i, 2N}` back to
`B_{update x i r}` where `r = x_i * √(1 + s^2 / x_i^2)`. -/
private lemma so3Axis_conj (N : ℕ) (i : Fin N) (x : Fin N → ℝ) (hx : x i ≠ 0) (s : ℝ) :
    ∃ Q : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      Q.1 * (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * N, by omega⟩) *
        Q.1.transpose =
      blockSkew N (Function.update x i (x i * Real.sqrt (1 + s ^ 2 / x i ^ 2))) := by
  let r : ℝ := x i * Real.sqrt (1 + s ^ 2 / x i ^ 2)
  have hpos : 0 < 1 + s ^ 2 / x i ^ 2 := by positivity
  have hr_ne : r ≠ 0 := mul_ne_zero hx (Real.sqrt_ne_zero'.mpr hpos)
  have hr_sq : r ^ 2 = x i ^ 2 + s ^ 2 := by
    simp only [r, mul_pow, Real.sq_sqrt hpos.le]
    field_simp [hx]
  let c : ℝ := x i / r
  let σ : ℝ := s / r
  have hcs : c ^ 2 + σ ^ 2 = 1 := by
    simp only [c, σ, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_ne)]
  let b : Fin (2 * N + 1) := ⟨2 * i.1 + 1, by omega⟩
  let z : Fin (2 * N + 1) := ⟨2 * N, by omega⟩
  let a : Fin (2 * N + 1) := ⟨2 * i.1, by omega⟩
  have hbz : b ≠ z := by intro h; have := congrArg Fin.val h; simp only [b, z] at this; omega
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp only [a, b] at this; omega
  have haz : a ≠ z := by intro h; have := congrArg Fin.val h; simp only [a, z] at this; omega
  let Q := planarRotSO b z hbz c σ hcs
  refine ⟨Q, ?_⟩
  have hcx : c * x i + σ * s = r := by
    simp only [c, σ]; field_simp [hr_ne]; linarith
  have hsx : -σ * x i + c * s = 0 := by
    simp only [c, σ]; field_simp [hr_ne]; ring
  set M := blockSkew N x + s • skewBasis (2 * N + 1) a z
  have hQmul := planarRotSO_mul_apply b z hbz c σ hcs
  have hQmulR := mul_planarRotSO_transpose_apply b z hbz c σ hcs
  -- Entries of M involving b and z:
  have hM_ba : M b a = x i := by
    have h0 : blockSkew N x b a = x i := (blockSkew_apply_pair N x i).2
    simp [M, h0, skewBasis, hab.symm, hbz]
  have hM_za : M z a = s := by
    have h0 : blockSkew N x z a = 0 := blockSkew_apply_other N x z a (by
      rintro ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> simp only [z] at h1 <;> omega)
    simp [M, h0, skewBasis, haz.symm]
  have hM_ab : M a b = -x i := by
    have h0 : blockSkew N x a b = -x i := (blockSkew_apply_pair N x i).1
    simp [M, h0, skewBasis, haz, hbz]
  have hM_az : M a z = -s := by
    have h0 : blockSkew N x a z = 0 := blockSkew_apply_other N x a z (by
      rintro ⟨j, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> simp only [z] at h2 <;> omega)
    simp [M, h0, skewBasis, haz]
  have hM_bb : M b b = 0 := by
    have h0 : blockSkew N x b b = 0 := blockSkew_apply_other N x b b (by
      rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega)
    simp [M, h0, skewBasis, hab.symm, hbz]
  have hM_zz : M z z = 0 := by
    have h0 : blockSkew N x z z = 0 := blockSkew_apply_other N x z z (by
      rintro ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> simp only [z] at h1 <;> omega)
    simp [M, h0, skewBasis, haz.symm]
  have hM_bz : M b z = 0 := by
    have h0 : blockSkew N x b z = 0 := blockSkew_apply_other N x b z (by
      rintro ⟨j, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> simp only [z] at h2 <;> omega)
    simp [M, h0, skewBasis, hab.symm, hbz]
  have hM_zb : M z b = 0 := by
    have h0 : blockSkew N x z b = 0 := blockSkew_apply_other N x z b (by
      rintro ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> simp only [z] at h1 <;> omega)
    simp [M, h0, skewBasis, hab.symm, haz.symm]
  have hM_other_b : ∀ p, p ≠ a → M p b = 0 := fun p hpa => by
    have h0 : blockSkew N x p b = 0 := blockSkew_apply_other N x p b (by
      rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · apply hpa; ext; simp only [a, b] at h2 ⊢; omega
      · simp only [b] at h2; omega)
    simp [M, h0, skewBasis, hpa, hab.symm]
  have hM_other_z : ∀ p, p ≠ a → M p z = 0 := fun p hpa => by
    have h0 : blockSkew N x p z = 0 := blockSkew_apply_other N x p z (by
      rintro ⟨j, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> simp only [z] at h2 <;> omega)
    simp [M, h0, skewBasis, hpa, haz.symm]
  have hM_b_other : ∀ q, q ≠ a → M b q = 0 := fun q hqa => by
    have h0 : blockSkew N x b q = 0 := blockSkew_apply_other N x b q (by
      rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · simp only [b] at h1; omega
      · apply hqa; ext; simp only [a, b] at h1 ⊢; omega)
    simp [M, h0, skewBasis, hab.symm, hbz]
  have hM_z_other : ∀ q, q ≠ a → M z q = 0 := fun q hqa => by
    have h0 : blockSkew N x z q = 0 := blockSkew_apply_other N x z q (by
      rintro ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> simp only [z] at h1 <;> omega)
    simp [M, h0, skewBasis, hqa, haz.symm]
  ext p q
  rw [hQmulR, hQmul, hQmul, hQmul]
  by_cases hqb : q = b
  · rw [hqb]
    simp only [↓reduceIte]
    by_cases hpb : p = b
    · rw [hpb]; simp only [↓reduceIte, hM_bb, hM_zb, hM_bz, hM_zz]
      rw [blockSkew_apply_other]; · ring
      · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
    · by_cases hpz : p = z
      · rw [hpz]; simp only [hbz.symm, ↓reduceIte, hM_bb, hM_zb, hM_bz, hM_zz]
        rw [blockSkew_apply_other]; · ring
        · rintro ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> simp only [z] at h1 <;> omega
      · simp only [hpb, hpz, ↓reduceIte]
        by_cases hpa : p = a
        · rw [hpa]
          rw [hM_ab, hM_az, (blockSkew_apply_pair N _ i).1, Function.update_self]
          linarith
        · rw [hM_other_b p hpa, hM_other_z p hpa, blockSkew_apply_other]
          · ring
          · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · apply hpa; ext; simp only [a, b] at h2 ⊢; omega
            · simp only [b] at h2; omega
  · by_cases hqz : q = z
    · rw [hqz]
      simp only [hbz.symm, ↓reduceIte]
      by_cases hpb : p = b
      · rw [hpb]; simp only [↓reduceIte, hM_bb, hM_zb, hM_bz, hM_zz]
        rw [blockSkew_apply_other]; · ring
        · rintro ⟨j, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> simp only [z] at h2 <;> omega
      · by_cases hpz : p = z
        · rw [hpz]; simp only [hbz.symm, ↓reduceIte, hM_bb, hM_zb, hM_bz, hM_zz]
          rw [blockSkew_apply_other]; · ring
          · rintro ⟨j, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> simp only [z] at h2 <;> omega
        · simp only [hpb, hpz, ↓reduceIte]
          by_cases hpa : p = a
          · rw [hpa]
            rw [hM_ab, hM_az, blockSkew_apply_other]
            · linarith
            · rintro ⟨j, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> simp only [z] at h2 <;> omega
          · rw [hM_other_b p hpa, hM_other_z p hpa, blockSkew_apply_other]
            · ring
            · rintro ⟨j, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> simp only [z] at h2 <;> omega
    · simp only [hqb, hqz, ↓reduceIte]
      by_cases hpb : p = b
      · rw [hpb]; simp only [↓reduceIte]
        by_cases hqa : q = a
        · rw [hqa]
          rw [hM_ba, hM_za, (blockSkew_apply_pair N _ i).2, Function.update_self]
          exact hcx
        · rw [hM_b_other q hqa, hM_z_other q hqa, blockSkew_apply_other]
          · ring
          · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · simp only [b] at h1; omega
            · apply hqa; ext; simp only [a, b] at h1 ⊢; omega
      · by_cases hpz : p = z
        · rw [hpz]; simp only [hbz.symm, ↓reduceIte]
          by_cases hqa : q = a
          · rw [hqa]
            rw [hM_ba, hM_za, blockSkew_apply_other]
            · exact hsx
            · rintro ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> simp only [z] at h1 <;> omega
          · rw [hM_b_other q hqa, hM_z_other q hqa, blockSkew_apply_other]
            · ring
            · rintro ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> simp only [z] at h1 <;> omega
        · simp only [hpb, hpz, ↓reduceIte]
          have hMpq : M p q = blockSkew N x p q := by
            simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, skewBasis,
              Matrix.of_apply, hpz, hqz, false_and, and_false, sub_self, mul_zero, add_zero]
          rw [hMpq]
          by_cases hpi : p.1 / 2 = i.1
          · rw [blockSkew_apply_other, blockSkew_apply_other]
            · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact hqb (by ext; simp only [b]; omega)
              · exact hpb (by ext; simp only [b]; omega)
            · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact hqb (by ext; simp only [b]; omega)
              · exact hpb (by ext; simp only [b]; omega)
          · simp only [blockSkew, Matrix.of_apply]
            split_ifs with h1 h2 h3
            · have hne : (⟨p.1 / 2, h1⟩ : Fin N) ≠ i := fun h => hpi (congrArg Fin.val h)
              rw [Function.update_of_ne hne]
            · have hne : (⟨p.1 / 2, h1⟩ : Fin N) ≠ i := fun h => hpi (congrArg Fin.val h)
              rw [Function.update_of_ne hne]
            · rfl
            · rfl

/-- Explicit `SO(2N+1)` conjugation of plane-to-plane perturbation `B_x + s E_{2i, 2j}` (`i < j`,
`x_i ≠ 0`, `x_i^2 ≠ x_j^2`) back to `B_{update (update x i α) j β}` for small `|s|`. -/
private lemma so4Plane_conj (N : ℕ) (i j : Fin N) (hij : i < j) (x : Fin N → ℝ)
    (hxi : x i ≠ 0) (hxij : x i ^ 2 ≠ x j ^ 2) :
    ∀ᶠ s : ℝ in 𝓝 0,
      let a := x i
      let b := x j
      let θ := (1 / 2 : ℝ) * Real.arctan (2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2))
      let φ := Real.arctan ((s * Real.cos θ - b * Real.sin θ) / (a * Real.cos θ))
      let α := a * Real.cos θ * Real.cos φ + (s * Real.cos θ - b * Real.sin θ) * Real.sin φ
      let β := -a * Real.sin θ * Real.sin φ + (b * Real.cos θ + s * Real.sin θ) * Real.cos φ
      ∃ Q : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        Q.1 * (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩) *
          Q.1.transpose =
        blockSkew N (Function.update (Function.update x i α) j β) := by
  set a := x i
  set b := x j
  have hden0 : b ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxij)
  have hden_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), b ^ 2 - a ^ 2 - s ^ 2 ≠ 0 := by
    have hcont : Continuous (fun s : ℝ => b ^ 2 - a ^ 2 - s ^ 2) := by fun_prop
    exact hcont.continuousAt.eventually_ne (by simpa using hden0)
  filter_upwards [hden_ev] with s hden
  let θ := (1 / 2 : ℝ) * Real.arctan (2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2))
  let φ := Real.arctan ((s * Real.cos θ - b * Real.sin θ) / (a * Real.cos θ))
  let α := a * Real.cos θ * Real.cos φ + (s * Real.cos θ - b * Real.sin θ) * Real.sin φ
  let β := -a * Real.sin θ * Real.sin φ + (b * Real.cos θ + s * Real.sin θ) * Real.cos φ
  have hθ_bd : |θ| < Real.pi / 4 := by
    have hat := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2)),
      Real.arctan_lt_pi_div_two _⟩
    simp only [θ, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    linarith
  have hcθ_pos : 0 < Real.cos θ := by
    apply Real.cos_pos_of_mem_Ioo
    have h1 := (abs_lt.mp hθ_bd).1
    have h2 := (abs_lt.mp hθ_bd).2
    constructor <;> linarith [Real.pi_pos]
  have hcφ_pos : 0 < Real.cos φ := Real.cos_arctan_pos _
  have htan2θ : Real.tan (2 * θ) = 2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2) := by
    have h2θ : 2 * θ = Real.arctan (2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2)) := by simp only [θ]; ring
    rw [h2θ, Real.tan_arctan]
  have hcos2θ_ne : Real.cos (2 * θ) ≠ 0 := by
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    have h1 := (abs_lt.mp hθ_bd).1
    have h2 := (abs_lt.mp hθ_bd).2
    constructor <;> linarith [Real.pi_pos]
  have hθ_rel : (b ^ 2 - a ^ 2 - s ^ 2) * (Real.sin θ * Real.cos θ) =
      b * s * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    have h1 : Real.sin (2 * θ) / Real.cos (2 * θ) = 2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2) := by
      rw [← Real.tan_eq_sin_div_cos, htan2θ]
    have h2 : (b ^ 2 - a ^ 2 - s ^ 2) * Real.sin (2 * θ) = 2 * b * s * Real.cos (2 * θ) := by
      have := (div_eq_div_iff hcos2θ_ne hden).mp h1
      linarith
    rw [Real.sin_two_mul, Real.cos_two_mul'] at h2
    linarith [Real.sin_sq_add_cos_sq θ]
  have htanφ : Real.sin φ / Real.cos φ = (s * Real.cos θ - b * Real.sin θ) / (a * Real.cos θ) := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hN02 : a * Real.cos θ * Real.sin φ + (b * Real.sin θ - s * Real.cos θ) * Real.cos φ = 0 := by
    have h1 := (div_eq_div_iff hcφ_pos.ne' (mul_ne_zero hxi hcθ_pos.ne')).mp htanφ
    linarith
  have hN31 : a * Real.sin θ * Real.cos φ + (b * Real.cos θ + s * Real.sin θ) * Real.sin φ = 0 := by
    have hmul : (a * Real.cos θ) *
        (a * Real.sin θ * Real.cos φ + (b * Real.cos θ + s * Real.sin θ) * Real.sin φ) = 0 := by
      have hsφ : a * Real.cos θ * Real.sin φ = (s * Real.cos θ - b * Real.sin θ) * Real.cos φ := by
        linarith
      calc
        (a * Real.cos θ) * (a * Real.sin θ * Real.cos φ + (b * Real.cos θ + s * Real.sin θ) * Real.sin φ)
            = a ^ 2 * Real.sin θ * Real.cos θ * Real.cos φ +
              (b * Real.cos θ + s * Real.sin θ) * (a * Real.cos θ * Real.sin φ) := by ring
        _ = (a ^ 2 * (Real.sin θ * Real.cos θ) +
              (b * Real.cos θ + s * Real.sin θ) * (s * Real.cos θ - b * Real.sin θ)) * Real.cos φ := by
            rw [hsφ]; ring
        _ = (b * s * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
              (b ^ 2 - a ^ 2 - s ^ 2) * (Real.sin θ * Real.cos θ)) * Real.cos φ := by ring
        _ = 0 := by rw [hθ_rel, sub_self, zero_mul]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hxi hcθ_pos.ne')
  -- Build Q = planarRotSO i0 j1 (cos θ, sin θ) * planarRotSO i1 j0 (cos φ, sin φ) ∈ SO(2N+1)
  let i0 : Fin (2 * N + 1) := ⟨2 * i.1, by omega⟩
  let i1 : Fin (2 * N + 1) := ⟨2 * i.1 + 1, by omega⟩
  let j0 : Fin (2 * N + 1) := ⟨2 * j.1, by omega⟩
  let j1 : Fin (2 * N + 1) := ⟨2 * j.1 + 1, by omega⟩
  have hi0j1 : i0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp only [i0, j1] at this; omega
  have hi1j0 : i1 ≠ j0 := by intro h; have := congrArg Fin.val h; simp only [i1, j0] at this; omega
  have hi0i1 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp only [i0, i1] at this; omega
  have hi0j0 : i0 ≠ j0 := by intro h; have := congrArg Fin.val h; simp only [i0, j0] at this; omega
  have hi1j1 : i1 ≠ j1 := by intro h; have := congrArg Fin.val h; simp only [i1, j1] at this; omega
  have hj0j1 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp only [j0, j1] at this; omega
  let Q1 := planarRotSO i0 j1 hi0j1 (Real.cos θ) (Real.sin θ) (by linarith [Real.sin_sq_add_cos_sq θ])
  let Q2 := planarRotSO i1 j0 hi1j0 (Real.cos φ) (Real.sin φ) (by linarith [Real.sin_sq_add_cos_sq φ])
  let Q := Q1 * Q2
  refine ⟨Q, ?_⟩
  set M := blockSkew N x + s • skewBasis (2 * N + 1) i0 j0
  -- Left and right multiplication by Q = Q1 * Q2 (disjoint 2x2 blocks!)
  have hQL : ∀ (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) (p q : Fin (2 * N + 1)),
      (Q.1 * A) p q =
        if p = i0 then Real.cos θ * A i0 q + Real.sin θ * A j1 q
        else if p = j1 then -Real.sin θ * A i0 q + Real.cos θ * A j1 q
        else if p = i1 then Real.cos φ * A i1 q + Real.sin φ * A j0 q
        else if p = j0 then -Real.sin φ * A i1 q + Real.cos φ * A j0 q
        else A p q := by
    intro A p q
    have hmul : Q.1 * A = Q1.1 * (Q2.1 * A) := by
      simp only [Q, Submonoid.coe_mul, Matrix.mul_assoc]
    rw [hmul, planarRotSO_mul_apply, planarRotSO_mul_apply, planarRotSO_mul_apply,
      planarRotSO_mul_apply]
    simp only [hi0i1, hi0j0, hi1j1.symm, hj0j1.symm, ↓reduceIte]
  have hQR : ∀ (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) (p q : Fin (2 * N + 1)),
      (A * Q.1.transpose) p q =
        if q = i0 then A p i0 * Real.cos θ + A p j1 * Real.sin θ
        else if q = j1 then A p i0 * (-Real.sin θ) + A p j1 * Real.cos θ
        else if q = i1 then A p i1 * Real.cos φ + A p j0 * Real.sin φ
        else if q = j0 then A p i1 * (-Real.sin φ) + A p j0 * Real.cos φ
        else A p q := by
    intro A p q
    have hmul : A * Q.1.transpose = (A * Q2.1.transpose) * Q1.1.transpose := by
      simp only [Q, Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmul, mul_planarRotSO_transpose_apply, mul_planarRotSO_transpose_apply,
      mul_planarRotSO_transpose_apply, mul_planarRotSO_transpose_apply]
    simp only [hi0i1, hi0j0, hi1j1.symm, hj0j1.symm, ↓reduceIte]
  -- Compute all 4×4 entries of M and show off-4×4 entries vanish
  have hM_out : ∀ p q, (p = i0 ∨ p = i1 ∨ p = j0 ∨ p = j1) →
      q ≠ i0 → q ≠ i1 → q ≠ j0 → q ≠ j1 → M p q = 0 := by
    intro p q hp hq1 hq2 hq3 hq4
    have h0 : blockSkew N x p q = 0 := blockSkew_apply_other N x p q (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
        rcases hp with rfl | rfl | rfl | rfl
      · exact hq2 (by ext; simp only [i0, i1] at h1 ⊢; omega)
      · simp only [i1] at h1; omega
      · exact hq4 (by ext; simp only [j0, j1] at h1 ⊢; omega)
      · simp only [j1] at h1; omega
      · simp only [i0] at h1; omega
      · exact hq1 (by ext; simp only [i0, i1] at h1 ⊢; omega)
      · simp only [j0] at h1; omega
      · exact hq3 (by ext; simp only [j0, j1] at h1 ⊢; omega))
    simp [M, h0, skewBasis, hq1, hq3]
  have hM_out' : ∀ p q, p ≠ i0 → p ≠ i1 → p ≠ j0 → p ≠ j1 →
      (q = i0 ∨ q = i1 ∨ q = j0 ∨ q = j1) → M p q = 0 := by
    intro p q hp1 hp2 hp3 hp4 hq
    have hskew : M.transpose = -M := by
      simp only [M, Matrix.transpose_add, Matrix.transpose_smul, blockSkew_transpose,
        skewBasis_transpose]
      rw [smul_neg, neg_add]
    have hsym := congrFun (congrFun hskew q) p
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsym
    rw [hM_out q p hq hp1 hp2 hp3 hp4] at hsym
    linarith
  have hM00 : M i0 i0 = 0 := by
    have h0 : blockSkew N x i0 i0 = 0 := blockSkew_apply_other N x i0 i0 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega)
    simp [M, h0, skewBasis, hi0j0]
  have hM01 : M i0 i1 = -a := by
    have h0 : blockSkew N x i0 i1 = -a := (blockSkew_apply_pair N x i).1
    simp [M, h0, skewBasis, hi0j0, hi1j0]
  have hM02 : M i0 j0 = -s := by
    have h0 : blockSkew N x i0 j0 = 0 := blockSkew_apply_other N x i0 j0 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [i0, j0] at h1 h2 <;> omega)
    simp [M, h0, skewBasis, hi0j0]
  have hM03 : M i0 j1 = 0 := by
    have h0 : blockSkew N x i0 j1 = 0 := blockSkew_apply_other N x i0 j1 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [i0, j1] at h1 h2 <;> omega)
    simp [M, h0, skewBasis, hi0j0, hj0j1.symm]
  have hM10 : M i1 i0 = a := by
    have h0 : blockSkew N x i1 i0 = a := (blockSkew_apply_pair N x i).2
    simp [M, h0, skewBasis, hi0i1.symm, hi1j0]
  have hM11 : M i1 i1 = 0 := by
    have h0 : blockSkew N x i1 i1 = 0 := blockSkew_apply_other N x i1 i1 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega)
    simp [M, h0, skewBasis, hi0i1.symm, hi1j0]
  have hM12 : M i1 j0 = 0 := by
    have h0 : blockSkew N x i1 j0 = 0 := blockSkew_apply_other N x i1 j0 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [i1, j0] at h1 h2 <;> omega)
    simp [M, h0, skewBasis, hi0i1.symm, hi1j0]
  have hM13 : M i1 j1 = 0 := by
    have h0 : blockSkew N x i1 j1 = 0 := blockSkew_apply_other N x i1 j1 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [i1, j1] at h1 h2 <;> omega)
    simp [M, h0, skewBasis, hi0i1.symm, hi1j0]
  have hM20 : M j0 i0 = s := by
    have h0 : blockSkew N x j0 i0 = 0 := blockSkew_apply_other N x j0 i0 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [j0, i0] at h1 h2 <;> omega)
    simp [M, h0, skewBasis, hi0j0.symm]
  have hM21 : M j0 i1 = 0 := by
    have h0 : blockSkew N x j0 i1 = 0 := blockSkew_apply_other N x j0 i1 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [j0, i1] at h1 h2 <;> omega)
    simp [M, h0, skewBasis, hi0j0.symm, hi0i1.symm]
  have hM22 : M j0 j0 = 0 := by
    have h0 : blockSkew N x j0 j0 = 0 := blockSkew_apply_other N x j0 j0 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega)
    simp [M, h0, skewBasis, hi0j0.symm]
  have hM23 : M j0 j1 = -b := by
    have h0 : blockSkew N x j0 j1 = -b := (blockSkew_apply_pair N x j).1
    simp [M, h0, skewBasis, hi0j0.symm, hi0j1.symm]
  have hM30 : M j1 i0 = 0 := by
    have h0 : blockSkew N x j1 i0 = 0 := blockSkew_apply_other N x j1 i0 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [j1, i0] at h1 h2 <;> omega)
    simp [M, h0, skewBasis, hi0j1.symm, hj0j1.symm]
  have hM31 : M j1 i1 = 0 := by
    have h0 : blockSkew N x j1 i1 = 0 := blockSkew_apply_other N x j1 i1 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [j1, i1] at h1 h2 <;> omega)
    simp [M, h0, skewBasis, hi0j1.symm, hj0j1.symm]
  have hM32 : M j1 j0 = b := by
    have h0 : blockSkew N x j1 j0 = b := (blockSkew_apply_pair N x j).2
    simp [M, h0, skewBasis, hi0j1.symm, hj0j1.symm]
  have hM33 : M j1 j1 = 0 := by
    have h0 : blockSkew N x j1 j1 = 0 := blockSkew_apply_other N x j1 j1 (by
      rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega)
    simp [M, h0, skewBasis, hi0j1.symm, hj0j1.symm]
  set x' := Function.update (Function.update x i α) j β
  have hx'i : x' i = α := by simp [x', ne_of_lt hij]
  have hx'j : x' j = β := by simp [x']
  ext p q
  rw [hQR, hQL, hQL, hQL, hQL, hQL]
  by_cases hq1 : q = i0
  · rw [hq1]; simp only [↓reduceIte]
    by_cases hp1 : p = i0
    · rw [hp1]; simp [hM00, hM30, hM03, hM33]
      rw [blockSkew_apply_other]; · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
    · by_cases hp2 : p = j1
      · rw [hp2]; simp [hi0j1.symm, hM00, hM30, hM03, hM33]
        rw [blockSkew_apply_other]; · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [j1, i0] at h1 h2 <;> omega
      · by_cases hp3 : p = i1
        · rw [hp3]
          simp only [hi0i1.symm, hi1j1, ↓reduceIte, hM10, hM20, hM13, hM23]
          rw [(blockSkew_apply_pair N x' i).2, hx'i]; simp only [α]; ring
        · by_cases hp4 : p = j0
          · rw [hp4]
            simp only [hi0j0.symm, hj0j1, hi1j0.symm, ↓reduceIte, hM10, hM20, hM13, hM23]
            rw [blockSkew_apply_other]
            · linarith
            · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [j0, i0] at h1 h2 <;> omega
          · simp only [hp1, hp2, hp3, hp4, ↓reduceIte]
            rw [hM_out' p i0 hp1 hp3 hp4 hp2 (Or.inl rfl),
              hM_out' p j1 hp1 hp3 hp4 hp2 (Or.inr (Or.inr (Or.inr rfl))), blockSkew_apply_other]
            · ring
            · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · simp only [i0] at h2; omega
              · exact hp3 (by ext; simp only [i0, i1] at h2 ⊢; omega)
  · by_cases hq2 : q = j1
    · rw [hq2]; simp only [hi0j1.symm, ↓reduceIte]
      by_cases hp1 : p = i0
      · rw [hp1]; simp [hM00, hM30, hM03, hM33]
        rw [blockSkew_apply_other]; · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [i0, j1] at h1 h2 <;> omega
      · by_cases hp2 : p = j1
        · rw [hp2]; simp [hi0j1.symm, hM00, hM30, hM03, hM33]
          rw [blockSkew_apply_other]; · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
        · by_cases hp3 : p = i1
          · rw [hp3]
            simp only [hi0i1.symm, hi1j1, ↓reduceIte, hM10, hM20, hM13, hM23]
            rw [blockSkew_apply_other]
            · linarith
            · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [i1, j1] at h1 h2 <;> omega
          · by_cases hp4 : p = j0
            · rw [hp4]
              simp only [hi0j0.symm, hj0j1, hi1j0.symm, ↓reduceIte, hM10, hM20, hM13, hM23]
              rw [(blockSkew_apply_pair N x' j).1, hx'j]; simp only [β]; ring
            · simp only [hp1, hp2, hp3, hp4, ↓reduceIte]
              rw [hM_out' p i0 hp1 hp3 hp4 hp2 (Or.inl rfl),
                hM_out' p j1 hp1 hp3 hp4 hp2 (Or.inr (Or.inr (Or.inr rfl))), blockSkew_apply_other]
              · ring
              · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                · exact hp4 (by ext; simp only [j0, j1] at h2 ⊢; omega)
                · simp only [j1] at h2; omega
    · by_cases hq3 : q = i1
      · rw [hq3]; simp only [hi0i1.symm, hi1j1, ↓reduceIte]
        by_cases hp1 : p = i0
        · rw [hp1]
          simp only [↓reduceIte, hM01, hM31, hM02, hM32]
          rw [(blockSkew_apply_pair N x' i).1, hx'i]; simp only [α]; ring
        · by_cases hp2 : p = j1
          · rw [hp2]
            simp only [hi0j1.symm, ↓reduceIte, hM01, hM31, hM02, hM32]
            rw [blockSkew_apply_other]
            · linarith
            · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [j1, i1] at h1 h2 <;> omega
          · by_cases hp3 : p = i1
            · rw [hp3]; simp [hi0i1.symm, hi1j1, hM11, hM21, hM12, hM22]
              rw [blockSkew_apply_other]; · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
            · by_cases hp4 : p = j0
              · rw [hp4]; simp [hi0j0.symm, hj0j1, hi1j0.symm, hM11, hM21, hM12, hM22]
                rw [blockSkew_apply_other]; · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [j0, i1] at h1 h2 <;> omega
              · simp only [hp1, hp2, hp3, hp4, ↓reduceIte]
                rw [hM_out' p i1 hp1 hp3 hp4 hp2 (Or.inr (Or.inl rfl)),
                  hM_out' p j0 hp1 hp3 hp4 hp2 (Or.inr (Or.inr (Or.inl rfl))), blockSkew_apply_other]
                · ring
                · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                  · exact hp1 (by ext; simp only [i0, i1] at h2 ⊢; omega)
                  · simp only [i1] at h2; omega
      · by_cases hq4 : q = j0
        · rw [hq4]; simp only [hi0j0.symm, hj0j1, hi1j0.symm, ↓reduceIte]
          by_cases hp1 : p = i0
          · rw [hp1]
            simp only [↓reduceIte, hM01, hM31, hM02, hM32]
            rw [blockSkew_apply_other]
            · linarith
            · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [i0, j0] at h1 h2 <;> omega
          · by_cases hp2 : p = j1
            · rw [hp2]
              simp only [hi0j1.symm, ↓reduceIte, hM01, hM31, hM02, hM32]
              rw [(blockSkew_apply_pair N x' j).2, hx'j]; simp only [β]; ring
            · by_cases hp3 : p = i1
              · rw [hp3]; simp [hi0i1.symm, hi1j1, hM11, hM21, hM12, hM22]
                rw [blockSkew_apply_other]; · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only [i1, j0] at h1 h2 <;> omega
              · by_cases hp4 : p = j0
                · rw [hp4]; simp [hi0j0.symm, hj0j1, hi1j0.symm, hM11, hM21, hM12, hM22]
                  rw [blockSkew_apply_other]; · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
                · simp only [hp1, hp2, hp3, hp4, ↓reduceIte]
                  rw [hM_out' p i1 hp1 hp3 hp4 hp2 (Or.inr (Or.inl rfl)),
                    hM_out' p j0 hp1 hp3 hp4 hp2 (Or.inr (Or.inr (Or.inl rfl))), blockSkew_apply_other]
                  · ring
                  · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                    · simp only [j0] at h2; omega
                    · exact hp2 (by ext; simp only [j0, j1] at h2 ⊢; omega)
        · simp only [hq1, hq2, hq3, hq4, ↓reduceIte]
          by_cases hp1 : p = i0
          · rw [hp1]; simp only [↓reduceIte]
            rw [hM_out i0 q (Or.inl rfl) hq1 hq3 hq4 hq2,
              hM_out j1 q (Or.inr (Or.inr (Or.inr rfl))) hq1 hq3 hq4 hq2, blockSkew_apply_other]
            · ring
            · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact hq3 (by ext; simp only [i0, i1] at h1 ⊢; omega)
              · simp only [i0] at h1; omega
          · by_cases hp2 : p = j1
            · rw [hp2]; simp only [hi0j1.symm, ↓reduceIte]
              rw [hM_out i0 q (Or.inl rfl) hq1 hq3 hq4 hq2,
                hM_out j1 q (Or.inr (Or.inr (Or.inr rfl))) hq1 hq3 hq4 hq2, blockSkew_apply_other]
              · ring
              · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                · simp only [j1] at h1; omega
                · exact hq4 (by ext; simp only [j0, j1] at h1 ⊢; omega)
            · by_cases hp3 : p = i1
              · rw [hp3]; simp only [hi0i1.symm, hi1j1, ↓reduceIte]
                rw [hM_out i1 q (Or.inr (Or.inl rfl)) hq1 hq3 hq4 hq2,
                  hM_out j0 q (Or.inr (Or.inr (Or.inl rfl))) hq1 hq3 hq4 hq2, blockSkew_apply_other]
                · ring
                · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                  · simp only [i1] at h1; omega
                  · exact hq1 (by ext; simp only [i0, i1] at h1 ⊢; omega)
              · by_cases hp4 : p = j0
                · rw [hp4]; simp only [hi0j0.symm, hj0j1, hi1j0.symm, ↓reduceIte]
                  rw [hM_out i1 q (Or.inr (Or.inl rfl)) hq1 hq3 hq4 hq2,
                    hM_out j0 q (Or.inr (Or.inr (Or.inl rfl))) hq1 hq3 hq4 hq2, blockSkew_apply_other]
                  · ring
                  · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                    · exact hq2 (by ext; simp only [j0, j1] at h1 ⊢; omega)
                    · simp only [j0] at h1; omega
                · simp only [hp1, hp2, hp3, hp4, ↓reduceIte]
                  have hMpq : M p q = blockSkew N x p q := by
                    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, skewBasis,
                      Matrix.of_apply, hp1, hp4, hq1, hq4, and_false, sub_self,
                      mul_zero, add_zero]
                  rw [hMpq]
                  have hne_i : p.1 / 2 ≠ i.1 := by
                    intro h; by_cases hev : p.1 % 2 = 0
                    · exact hp1 (by ext; simp only [i0]; omega)
                    · exact hp3 (by ext; simp only [i1]; omega)
                  have hne_j : p.1 / 2 ≠ j.1 := by
                    intro h; by_cases hev : p.1 % 2 = 0
                    · exact hp4 (by ext; simp only [j0]; omega)
                    · exact hp2 (by ext; simp only [j1]; omega)
                  simp only [blockSkew, Matrix.of_apply]
                  split_ifs with h1 h2 h3
                  · have hi' : (⟨p.1 / 2, h1⟩ : Fin N) ≠ i := fun h => hne_i (congrArg Fin.val h)
                    have hj' : (⟨p.1 / 2, h1⟩ : Fin N) ≠ j := fun h => hne_j (congrArg Fin.val h)
                    simp [x', hi', hj']
                  · have hi' : (⟨p.1 / 2, h1⟩ : Fin N) ≠ i := fun h => hne_i (congrArg Fin.val h)
                    have hj' : (⟨p.1 / 2, h1⟩ : Fin N) ≠ j := fun h => hne_j (congrArg Fin.val h)
                    simp [x', hi', hj']
                  · rfl
                  · rfl

end Part2C1SOAlgebra

/-! ## Part 2C.2: Heat Kernel on `𝔰𝔬(2N+1)`, Radial Laplacian, and Euclidean Heat Equation -/

section Part2C2HeatEquation

attribute [local instance] haarSO_isProbabilityMeasure haarSO_isMulLeftInvariant

/-- Dimension of `𝔰𝔬(2N+1)`: `N (2N + 1) = 2 N^2 + N`. -/
private def dimSO (N : ℕ) : ℕ := 2 * N * N + N

/-- Partition of upper-triangular pairs `p < q` in `Fin (2N+1)` into Cartan pairs,
plane-to-axis pairs, and plane-to-plane pairs. -/
private lemma sum_pairsLT_split (N : ℕ) (F : Fin (2 * N + 1) → Fin (2 * N + 1) → ℝ) :
    (∑ p : Fin (2 * N + 1), ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * N + 1) => p < q), F p q) =
      (∑ i : Fin N, F ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩) +
      (∑ i : Fin N, (F ⟨2 * i.1, by omega⟩ ⟨2 * N, by omega⟩ +
        F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * N, by omega⟩)) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        (F ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ +
         F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ +
         F ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ +
         F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩)) := by
  -- Helper: split ∑ k : Fin (2N+1), g k into ∑ i : Fin N, (g (2i) + g (2i+1)) + g (2N)
  have hsplit1 : ∀ g : Fin (2 * N + 1) → ℝ,
      (∑ k : Fin (2 * N + 1), g k) =
        (∑ i : Fin N, (g ⟨2 * i.1, by omega⟩ + g ⟨2 * i.1 + 1, by omega⟩)) +
          g ⟨2 * N, by omega⟩ := by
    intro g
    rw [Fin.sum_univ_castSucc]
    congr 1
    let f : ℕ → ℝ := fun k => if hk : k < 2 * N + 1 then g ⟨k, hk⟩ else 0
    have hrec : ∀ m : ℕ, m ≤ N →
        (∑ k ∈ Finset.range (2 * m), f k) =
          ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
        ring
    have hL : (∑ k : Fin (2 * N), g k.castSucc) = ∑ k ∈ Finset.range (2 * N), f k := by
      rw [← Fin.sum_univ_eq_sum_range f (2 * N)]
      apply Finset.sum_congr rfl; intro k _
      simp only [f, show k.1 < 2 * N + 1 by omega, ↓reduceDIte]; rfl
    have hR : (∑ i : Fin N, (g ⟨2 * i.1, by omega⟩ + g ⟨2 * i.1 + 1, by omega⟩)) =
        ∑ i ∈ Finset.range N, (f (2 * i) + f (2 * i + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => f (2 * i) + f (2 * i + 1)) N]
      apply Finset.sum_congr rfl; intro i _
      simp only [f, show 2 * i.1 < 2 * N + 1 by omega, show 2 * i.1 + 1 < 2 * N + 1 by omega,
        ↓reduceDIte]
    rw [hL, hR, hrec N (le_refl N)]
  -- Convert inner filtered sum to indicator sum and apply hsplit1 twice
  have hfilt : ∀ p : Fin (2 * N + 1),
      (∑ q ∈ Finset.univ.filter (fun q : Fin (2 * N + 1) => p < q), F p q) =
      ∑ q : Fin (2 * N + 1), if p < q then F p q else 0 := fun p => Finset.sum_filter _ _
  simp_rw [hfilt]
  rw [hsplit1]
  have hlast0 : (∑ q : Fin (2 * N + 1), if (⟨2 * N, by omega⟩ : Fin (2 * N + 1)) < q then
      F ⟨2 * N, by omega⟩ q else 0) = 0 := by
    apply Finset.sum_eq_zero; intro q _
    have hnot : ¬((⟨2 * N, by omega⟩ : Fin (2 * N + 1)) < q) := by
      show ¬(2 * N < q.1); omega
    simp [hnot]
  rw [hlast0, add_zero]
  have hinner : ∀ i : Fin N,
      (∑ q : Fin (2 * N + 1), if (⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < q then
        F ⟨2 * i.1, by omega⟩ q else 0) +
      (∑ q : Fin (2 * N + 1), if (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < q then
        F ⟨2 * i.1 + 1, by omega⟩ q else 0) =
      F ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ +
      (F ⟨2 * i.1, by omega⟩ ⟨2 * N, by omega⟩ + F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * N, by omega⟩) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        (F ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ +
         F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ +
         F ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ +
         F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩) := by
    intro i
    rw [hsplit1, hsplit1]
    have hlt1 : (⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * N, by omega⟩ := by
      show 2 * i.1 < 2 * N; omega
    have hlt2 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * N, by omega⟩ := by
      show 2 * i.1 + 1 < 2 * N; omega
    simp only [hlt1, hlt2, ↓reduceIte]
    rw [Finset.sum_filter]
    have hcomb :
        (∑ j : Fin N,
          ((if (⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1, by omega⟩ then
              F ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ else 0) +
           (if (⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1 + 1, by omega⟩ then
              F ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ else 0))) +
        (∑ j : Fin N,
          ((if (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1, by omega⟩ then
              F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ else 0) +
           (if (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1 + 1, by omega⟩ then
              F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ else 0))) =
        F ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ +
        ∑ j : Fin N, if i < j then
          (F ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ +
           F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ +
           F ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ +
           F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩) else 0 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin N,
          ((if (⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1, by omega⟩ then
              F ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ else 0) +
           (if (⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1 + 1, by omega⟩ then
              F ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ else 0)) +
          ((if (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1, by omega⟩ then
              F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ else 0) +
           (if (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1 + 1, by omega⟩ then
              F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ else 0)) =
          (if j = i then F ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ else 0) +
          (if i < j then
            (F ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ +
             F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ +
             F ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ +
             F ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩) else 0) := by
        intro j
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hne : j ≠ i := ne_of_gt hij
          have h1 : (⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1, by omega⟩ := by
            show 2 * i.1 < 2 * j.1; have : i.1 < j.1 := hij; omega
          have h2 : (⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1 + 1, by omega⟩ := by
            show 2 * i.1 < 2 * j.1 + 1; have : i.1 < j.1 := hij; omega
          have h3 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1, by omega⟩ := by
            show 2 * i.1 + 1 < 2 * j.1; have : i.1 < j.1 := hij; omega
          have h4 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1 + 1, by omega⟩ := by
            show 2 * i.1 + 1 < 2 * j.1 + 1; have : i.1 < j.1 := hij; omega
          simp only [h1, h2, h3, h4, hne, hij, ↓reduceIte]; ring
        · have h1 : ¬((⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * i.1, by omega⟩) := lt_irrefl _
          have h2 : (⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * i.1 + 1, by omega⟩ := by
            show 2 * i.1 < 2 * i.1 + 1; omega
          have h3 : ¬((⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * i.1, by omega⟩) := by
            show ¬(2 * i.1 + 1 < 2 * i.1); omega
          have h4 : ¬((⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * i.1 + 1, by omega⟩) := lt_irrefl _
          simp only [h1, h2, h3, h4, lt_irrefl, ↓reduceIte]; ring
        · have hne : j ≠ i := ne_of_lt hji
          have hnot : ¬(i < j) := not_lt.mpr (le_of_lt hji)
          have h1 : ¬((⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1, by omega⟩) := by
            show ¬(2 * i.1 < 2 * j.1); have : j.1 < i.1 := hji; omega
          have h2 : ¬((⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1 + 1, by omega⟩) := by
            show ¬(2 * i.1 < 2 * j.1 + 1); have : j.1 < i.1 := hji; omega
          have h3 : ¬((⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1, by omega⟩) := by
            show ¬(2 * i.1 + 1 < 2 * j.1); have : j.1 < i.1 := hji; omega
          have h4 : ¬((⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) < ⟨2 * j.1 + 1, by omega⟩) := by
            show ¬(2 * i.1 + 1 < 2 * j.1 + 1); have : j.1 < i.1 := hji; omega
          simp only [h1, h2, h3, h4, hne, hnot, ↓reduceIte]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
      simp
    linarith
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

private lemma sum_pairsLT_one (N : ℕ) :
    (∑ p : Fin (2 * N + 1), ∑ _q ∈ Finset.univ.filter (fun q : Fin (2 * N + 1) => p < q), (1 : ℝ)) =
      (dimSO N : ℝ) := by
  rw [sum_pairsLT_split N (fun _ _ => (1 : ℝ))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hlt_card : (∑ i : Fin N, ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ)) =
      (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have hdouble : (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if j < i then (1 : ℝ) else 0) =
        (N : ℝ) * (N : ℝ) - (N : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin N,
          ((∑ j : Fin N, if i < j then (1 : ℝ) else 0) +
           (∑ j : Fin N, if j < i then (1 : ℝ) else 0)) = (N : ℝ) - 1 := by
        intro i
        rw [← Finset.sum_add_distrib]
        have h2 : ∀ j : Fin N,
            (if i < j then (1 : ℝ) else 0) + (if j < i then (1 : ℝ) else 0) =
              1 - (if j = i then (1 : ℝ) else 0) := by
          intro j
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h, ne_of_gt h, not_lt.mpr h.le]
          · simp
          · simp [h, ne_of_lt h, not_lt.mpr h.le]
        simp_rw [h2]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq' Finset.univ i]
        simp
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsym : (∑ i : Fin N, ∑ j : Fin N, if j < i then (1 : ℝ) else 0) =
        ∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
    have hcard : (∑ i : Fin N, ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ)) =
        ∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    linarith
  have h3 : (∑ x : Fin N, ((Finset.univ.filter (fun j : Fin N => x < j)).card : ℝ) * (1 + 1 + 1 + 1)) =
      4 * ∑ i : Fin N, ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h3, hlt_card]
  unfold dimSO; push_cast; ring

/-- Euclidean heat kernel on `𝔰𝔬(2N+1)`:
`K_t(A, B) = (2π t)^{-dimSO(N)/2} exp(-‖A - B‖^2 / (2 t))`. -/
private noncomputable def heatKernel (N : ℕ) (t : ℝ)
    (A B : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) : ℝ :=
  (2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) * Real.exp (-skewNormSq (A - B) / (2 * t))

/-- `Ad(SO(2N+1))`-invariant orbital average of the heat kernel centered at `O B_y Oᵀ`. -/
private noncomputable def heatAvg (N : ℕ) (y : Fin N → ℝ) (t : ℝ)
    (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) : ℝ :=
  ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
    heatKernel N t A (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1))

private lemma continuous_skewNormSq {d : ℕ} :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => skewNormSq A) := by
  unfold skewNormSq skewInner Matrix.trace Matrix.diag
  fun_prop

private lemma continuous_heatKernel_uncurry (N : ℕ) (t : ℝ) :
    Continuous (fun p : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ ×
        Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ =>
      heatKernel N t p.1 p.2) := by
  unfold heatKernel
  exact continuous_const.mul
    (Real.continuous_exp.comp
      (((continuous_skewNormSq.comp (continuous_fst.sub continuous_snd)).neg).div_const (2 * t)))

private lemma continuous_heatKernel_comp {α : Type*} [TopologicalSpace α] (N : ℕ) (t : ℝ)
    {f g : α → Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => heatKernel N t (f a) (g a)) := by
  unfold heatKernel
  exact continuous_const.mul
    (Real.continuous_exp.comp
      (((continuous_skewNormSq.comp (hf.sub hg)).neg).div_const (2 * t)))

lemma conj_blockSkew_transpose (N : ℕ) (y : Fin N → ℝ)
    (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) :
    (O.1 * blockSkew N y * O.1.transpose).transpose = -(O.1 * blockSkew N y * O.1.transpose) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    blockSkew_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

lemma continuous_conj_blockSkew (N : ℕ) (y : Fin N → ℝ) :
    Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      O.1 * blockSkew N y * O.1.transpose) :=
  (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
    continuous_subtype_val.matrix_transpose

lemma continuous_matrix_apply {α : Type*} [TopologicalSpace α] {d : ℕ}
    {f : α → Matrix (Fin d) (Fin d) ℝ} (hf : Continuous f) (p q : Fin d) :
    Continuous (fun a => f a p q) :=
  (continuous_apply q).comp ((continuous_apply p).comp hf)

private lemma continuous_cartanProj_conj (N : ℕ) (y : Fin N → ℝ) (k : Fin N) :
    Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) :=
  continuous_matrix_apply (continuous_conj_blockSkew N y) ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩

private lemma continuous_blockSkew (N : ℕ) :
    Continuous (fun z : Fin N → ℝ => blockSkew N z) := by
  apply continuous_pi; intro p; apply continuous_pi; intro q
  simp only [blockSkew, Matrix.of_apply]
  by_cases h1 : p.1 / 2 < N
  · simp only [h1, ↓reduceDIte]
    split_ifs
    · exact (continuous_apply (⟨p.1 / 2, h1⟩ : Fin N)).neg
    · exact continuous_apply (⟨p.1 / 2, h1⟩ : Fin N)
    · exact continuous_const
  · simp only [h1, ↓reduceDIte]; exact continuous_const

private lemma continuous_integral_haarSO {α : Type*} [MetricSpace α] [LocallyCompactSpace α]
    {d : ℕ} (G : α → Matrix.specialOrthogonalGroup (Fin d) ℝ → ℝ)
    (hG : Continuous (fun p : α × Matrix.specialOrthogonalGroup (Fin d) ℝ => G p.1 p.2)) :
    Continuous (fun z : α => ∫ O, G z O ∂(haarSO d)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rcases exists_compact_mem_nhds z₀ with ⟨K, hK_comp, hK_mem⟩
  rcases (hK_comp.prod isCompact_univ).exists_bound_of_continuousOn hG.continuousOn with ⟨C, hC⟩
  refine continuousAt_of_dominated (μ := haarSO d)
    (F := G) (x₀ := z₀) (bound := fun _ => max C 0) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun z =>
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hK_mem] with z hz
    exact Filter.Eventually.of_forall fun O =>
      le_trans (hC (z, O) ⟨hz, Set.mem_univ O⟩) (le_max_left C 0)
  · exact Filter.Eventually.of_forall fun O =>
      (hG.comp (continuous_id.prodMk continuous_const)).continuousAt

private lemma heatAvg_conj (N : ℕ) (y : Fin N → ℝ) (t : ℝ)
    (Q : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ)
    (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) :
    heatAvg N y t (Q.1 * A * Q.1.transpose) = heatAvg N y t A := by
  unfold heatAvg heatKernel
  have hQinv : ∀ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      skewNormSq (Q.1 * A * Q.1.transpose - O.1 * blockSkew N y * O.1.transpose) =
      skewNormSq (A - (Q⁻¹ * O).1 * blockSkew N y * (Q⁻¹ * O).1.transpose) := by
    intro O
    unfold skewNormSq
    rw [← skewInner_conj Q (A - (Q⁻¹ * O).1 * blockSkew N y * (Q⁻¹ * O).1.transpose)]
    have hQtQ : Q.1 * Q.1.transpose = 1 := by
      have := Q.2.1.2; simpa [Matrix.star_eq_conjTranspose] using this
    have hmul : Q.1 * (A - (Q⁻¹ * O).1 * blockSkew N y * (Q⁻¹ * O).1.transpose) * Q.1.transpose =
        Q.1 * A * Q.1.transpose - O.1 * blockSkew N y * O.1.transpose := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      have hinv1 : (Q⁻¹ * O).1 = Q.1.transpose * O.1 := rfl
      have hinv2 : (Q⁻¹ * O).1.transpose = O.1.transpose * Q.1 := by
        rw [hinv1, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [hinv2, hinv1]
      calc
        Q.1 * (Q.1.transpose * O.1 * blockSkew N y * (O.1.transpose * Q.1)) * Q.1.transpose
            = (Q.1 * Q.1.transpose) * (O.1 * blockSkew N y * O.1.transpose) *
                (Q.1 * Q.1.transpose) := by simp only [Matrix.mul_assoc]
        _ = O.1 * blockSkew N y * O.1.transpose := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
    rw [hmul]
  simp_rw [hQinv]
  exact integral_mul_left_eq_self
    (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      (2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) *
        Real.exp (-skewNormSq (A - O.1 * blockSkew N y * O.1.transpose) / (2 * t))) Q⁻¹

/-- Reusable Leibniz differentiation rule under the compact `SO(d)` Haar integral. -/
private lemma hasDerivAt_integral_haarSO {d : ℕ}
    (F F' : ℝ → Matrix.specialOrthogonalGroup (Fin d) ℝ → ℝ) (s₀ ε : ℝ) (hε : 0 < ε)
    (hF_cont : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin d) ℝ => F p.1 p.2)
      (Metric.closedBall s₀ ε ×ˢ Set.univ))
    (hF'_cont : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin d) ℝ => F' p.1 p.2)
      (Metric.closedBall s₀ ε ×ˢ Set.univ))
    (hderiv : ∀ O : Matrix.specialOrthogonalGroup (Fin d) ℝ, ∀ s ∈ Metric.ball s₀ ε,
      HasDerivAt (fun r => F r O) (F' s O) s) :
    HasDerivAt (fun r => ∫ O, F r O ∂(haarSO d)) (∫ O, F' s₀ O ∂(haarSO d)) s₀ := by
  have hcomp : IsCompact (Metric.closedBall s₀ ε ×ˢ
      (Set.univ : Set (Matrix.specialOrthogonalGroup (Fin d) ℝ))) :=
    (isCompact_closedBall s₀ ε).prod isCompact_univ
  rcases hcomp.exists_bound_of_continuousOn hF'_cont with ⟨C, hC⟩
  have hball_sub : Metric.ball s₀ ε ⊆ Metric.closedBall s₀ ε := Metric.ball_subset_closedBall
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarSO d)
    (F := F) (F' := F') (x₀ := s₀) (s := Metric.ball s₀ ε)
    (bound := fun _ => max C 0) (Metric.ball_mem_nhds s₀ hε) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    have hc : Continuous (F s) := by
      have h1 : ContinuousOn (fun O => F s O) Set.univ :=
        hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun O _ => ⟨hball_sub hs, Set.mem_univ O⟩)
      exact continuousOn_univ.mp h1
    exact hc.aestronglyMeasurable
  · have hc : Continuous (F s₀) := by
      have h1 : ContinuousOn (fun O => F s₀ O) Set.univ :=
        hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun O _ => ⟨Metric.mem_closedBall_self hε.le, Set.mem_univ O⟩)
      exact continuousOn_univ.mp h1
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have hc : Continuous (F' s₀) := by
      have h1 : ContinuousOn (fun O => F' s₀ O) Set.univ :=
        hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun O _ => ⟨Metric.mem_closedBall_self hε.le, Set.mem_univ O⟩)
      exact continuousOn_univ.mp h1
    exact hc.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun O s hs =>
      le_trans (hC (s, O) ⟨hball_sub hs, Set.mem_univ O⟩) (le_max_left C 0)
  · exact integrable_const (max C 0)
  · exact Filter.Eventually.of_forall fun O s hs => hderiv O s hs

/-- Time derivative of `heatKernel` at `t > 0`. -/
private lemma hasDerivAt_heatKernel_t (N : ℕ) (t : ℝ) (ht : 0 < t)
    (A B : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) :
    HasDerivAt (fun r => heatKernel N r A B)
      ((skewNormSq (A - B) / (2 * t ^ 2) - (dimSO N : ℝ) / (2 * t)) * heatKernel N t A B) t := by
  unfold heatKernel
  set S := skewNormSq (A - B)
  set α : ℝ := -((dimSO N : ℝ) / 2)
  have h2pit : 0 < 2 * Real.pi * t := by positivity
  have hd1 : HasDerivAt (fun r : ℝ => (2 * Real.pi * r) ^ α)
      (α * (2 * Real.pi * t) ^ (α - 1) * (2 * Real.pi)) t := by
    have hlin : HasDerivAt (fun r : ℝ => 2 * Real.pi * r) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hrp := (Real.hasDerivAt_rpow_const (p := α) (Or.inl h2pit.ne')).comp t hlin
    exact hrp
  have hd2 : HasDerivAt (fun r : ℝ => Real.exp (-S / (2 * r)))
      (Real.exp (-S / (2 * t)) * (S / (2 * t ^ 2))) t := by
    have hq : HasDerivAt (fun r : ℝ => -S / (2 * r)) (S / (2 * t ^ 2)) t := by
      have hden : HasDerivAt (fun r : ℝ => 2 * r) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hdiv := (hasDerivAt_const t (-S)).div hden (by positivity)
      refine hdiv.congr_deriv ?_
      field_simp [ht.ne']; ring
    exact hq.exp
  refine (hd1.mul hd2).congr_deriv ?_
  have hrpow : (2 * Real.pi * t) ^ (α - 1) * (2 * Real.pi) =
      (2 * Real.pi * t) ^ α / t := by
    rw [Real.rpow_sub h2pit, Real.rpow_one]
    have hne : 2 * Real.pi * t ≠ 0 := h2pit.ne'
    field_simp [hne, ht.ne']
  calc
    α * (2 * Real.pi * t) ^ (α - 1) * (2 * Real.pi) * Real.exp (-S / (2 * t)) +
        (2 * Real.pi * t) ^ α * (Real.exp (-S / (2 * t)) * (S / (2 * t ^ 2)))
        = α * ((2 * Real.pi * t) ^ (α - 1) * (2 * Real.pi)) * Real.exp (-S / (2 * t)) +
          (2 * Real.pi * t) ^ α * Real.exp (-S / (2 * t)) * (S / (2 * t ^ 2)) := by ring
    _ = α * ((2 * Real.pi * t) ^ α / t) * Real.exp (-S / (2 * t)) +
          (2 * Real.pi * t) ^ α * Real.exp (-S / (2 * t)) * (S / (2 * t ^ 2)) := by rw [hrpow]
    _ = (S / (2 * t ^ 2) - (dimSO N : ℝ) / (2 * t)) *
          ((2 * Real.pi * t) ^ α * Real.exp (-S / (2 * t))) := by
        simp only [α]; field_simp [ht.ne']; ring

/-- Time derivative of `heatAvg` at `t > 0`. -/
private lemma hasDerivAt_heatAvg_t (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t)
    (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) :
    HasDerivAt (fun r => heatAvg N y r A)
      (∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        (skewNormSq (A - O.1 * blockSkew N y * O.1.transpose) / (2 * t ^ 2) -
          (dimSO N : ℝ) / (2 * t)) *
          heatKernel N t A (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1))) t := by
  let ε : ℝ := t / 2
  have hε : 0 < ε := by positivity
  have hr_pos : ∀ r ∈ Metric.closedBall t ε, 0 < r := fun r hr => by
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    linarith [(abs_le.mp hr).1, show ε = t / 2 from rfl]
  have hconj_cont : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      O.1 * blockSkew N y * O.1.transpose) :=
    (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.matrix_transpose
  have hS_cont : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      skewNormSq (A - O.1 * blockSkew N y * O.1.transpose)) :=
    continuous_skewNormSq.comp (continuous_const.sub hconj_cont)
  have hK_cont : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      heatKernel N p.1 A (p.2.1 * blockSkew N y * p.2.1.transpose))
      (Metric.closedBall t ε ×ˢ Set.univ) := by
    unfold heatKernel
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.rpow_const ?_ (fun p hp => Or.inl (by
        have := hr_pos p.1 hp.1; positivity))
      exact (continuous_const.mul continuous_fst).continuousOn
    · refine Real.continuous_exp.comp_continuousOn ?_
      refine ContinuousOn.div ?_ (continuous_const.mul continuous_fst).continuousOn
        (fun p hp => by have := hr_pos p.1 hp.1; positivity)
      exact (hS_cont.comp continuous_snd).neg.continuousOn
  have hK'_cont : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      (skewNormSq (A - p.2.1 * blockSkew N y * p.2.1.transpose) / (2 * p.1 ^ 2) -
        (dimSO N : ℝ) / (2 * p.1)) *
        heatKernel N p.1 A (p.2.1 * blockSkew N y * p.2.1.transpose))
      (Metric.closedBall t ε ×ˢ Set.univ) := by
    refine ContinuousOn.mul ?_ hK_cont
    refine ContinuousOn.sub ?_ ?_
    · exact (hS_cont.comp continuous_snd).continuousOn.div
        (continuous_const.mul (continuous_fst.pow 2)).continuousOn
        (fun p hp => by have := hr_pos p.1 hp.1; positivity)
    · exact continuousOn_const.div (continuous_const.mul continuous_fst).continuousOn
        (fun p hp => by have := hr_pos p.1 hp.1; positivity)
  exact hasDerivAt_integral_haarSO
    (fun r O => heatKernel N r A (O.1 * blockSkew N y * O.1.transpose))
    (fun r O => (skewNormSq (A - O.1 * blockSkew N y * O.1.transpose) / (2 * r ^ 2) -
      (dimSO N : ℝ) / (2 * r)) * heatKernel N r A (O.1 * blockSkew N y * O.1.transpose))
    t ε hε hK_cont hK'_cont (fun O r hr =>
      hasDerivAt_heatKernel_t N r (hr_pos r (Metric.ball_subset_closedBall hr)) A _)

/-- Perturbation of `skewNormSq` along a basis vector `E_{p,q}` (`p < q`) for skew-symmetric `M`. -/
private lemma skewNormSq_add_smul_skewBasis {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.transpose = -M)
    {p q : Fin d} (hpq : p < q) (s : ℝ) :
    skewNormSq (M + s • skewBasis d p q) = skewNormSq M - 2 * s * M p q + s ^ 2 := by
  have hMs : (M + s • skewBasis d p q).transpose = -(M + s • skewBasis d p q) := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, hM, skewBasis_transpose, smul_neg, neg_add]
  rw [skewNormSq_eq_sum_pairs hMs, skewNormSq_eq_sum_pairs hM]
  have hterm : ∀ i : Fin d, ∀ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
      ((M + s • skewBasis d p q) i j) ^ 2 =
        (M i j) ^ 2 + if i = p ∧ j = q then (-2 * s * M p q + s ^ 2) else 0 := by
    intro i j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, skewBasis_apply_lt hpq]
    by_cases h : i = p ∧ j = q
    · rcases h with ⟨rfl, rfl⟩
      have hne : ¬(i = j ∧ j = i) := fun hc => (ne_of_lt hpq) hc.1
      simp only [hne, ↓reduceIte, and_self]; ring
    · have h1 : ¬(i = q ∧ j = p) := fun hc => by
        rcases hc with ⟨rfl, rfl⟩; exact lt_asymm hpq hij
      simp only [h1, h, ↓reduceIte]; ring
  have hsum : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
      ((M + s • skewBasis d p q) i j) ^ 2) =
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j), (M i j) ^ 2) +
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
        if i = p ∧ j = q then (-2 * s * M p q + s ^ 2) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    exact hterm i j hj
  rw [hsum]
  have hone : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
      if i = p ∧ j = q then (-2 * s * M p q + s ^ 2) else 0) = -2 * s * M p q + s ^ 2 := by
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq⟩) hnot
    · intro i _ hne
      apply Finset.sum_eq_zero; intro j _; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ p) hnot
  rw [hone]; ring

/-- Second directional derivative of `heatAvg` along `E_{p,q}` (`p < q`) at `s = 0`. -/
private lemma hasDerivAt_heatAvg_dir2 (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t)
    {A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ} (hA : A.transpose = -A)
    {p q : Fin (2 * N + 1)} (hpq : p < q) :
    let g : ℝ → ℝ := fun s => heatAvg N y t (A + s • skewBasis (2 * N + 1) p q)
    deriv (deriv g) 0 =
      ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        (((A - O.1 * blockSkew N y * O.1.transpose) p q) ^ 2 / t ^ 2 - 1 / t) *
          heatKernel N t A (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1)) := by
  intro g
  have hconj_skew : ∀ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      (A - O.1 * blockSkew N y * O.1.transpose).transpose =
        -(A - O.1 * blockSkew N y * O.1.transpose) := by
    intro O
    rw [Matrix.transpose_sub, hA, conj_blockSkew_transpose]; abel
  have hshift : ∀ (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) (s : ℝ),
      A + s • skewBasis (2 * N + 1) p q - O.1 * blockSkew N y * O.1.transpose =
        (A - O.1 * blockSkew N y * O.1.transpose) + s • skewBasis (2 * N + 1) p q := by
    intro O s; abel
  let aO : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun O => (A - O.1 * blockSkew N y * O.1.transpose) p q
  let F : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun s O => heatKernel N t (A + s • skewBasis (2 * N + 1) p q) (O.1 * blockSkew N y * O.1.transpose)
  let F1 : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun s O => ((aO O - s) / t) * F s O
  let F2 : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun s O => (((aO O - s) ^ 2 / t ^ 2 - 1 / t)) * F s O
  have hconj_cont := continuous_conj_blockSkew N y
  have haO_cont : Continuous aO :=
    continuous_matrix_apply (continuous_const.sub hconj_cont) p q
  have hF_cont : Continuous (fun p' : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F p'.1 p'.2) :=
    continuous_heatKernel_comp N t
      (continuous_const.add (continuous_fst.smul continuous_const))
      (hconj_cont.comp continuous_snd)
  have hF1_cont : Continuous (fun p' : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F1 p'.1 p'.2) :=
    (((haO_cont.comp continuous_snd).sub continuous_fst).div_const t).mul hF_cont
  have hF2_cont : Continuous (fun p' : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F2 p'.1 p'.2) :=
    (((((haO_cont.comp continuous_snd).sub continuous_fst).pow 2).div_const (t ^ 2)).sub
      continuous_const).mul hF_cont
  have hdF : ∀ O s, HasDerivAt (fun r => F r O) (F1 s O) s := by
    intro O s
    have heq : (fun r => F r O) = fun r =>
        (2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) *
          Real.exp (-(skewNormSq (A - O.1 * blockSkew N y * O.1.transpose) -
            2 * r * aO O + r ^ 2) / (2 * t)) := by
      funext r
      simp only [F, heatKernel, hshift O r, skewNormSq_add_smul_skewBasis (hconj_skew O) hpq r, aO]
    rw [heq]
    have hpoly : HasDerivAt (fun r : ℝ =>
        -(skewNormSq (A - O.1 * blockSkew N y * O.1.transpose) - 2 * r * aO O + r ^ 2) / (2 * t))
        ((aO O - s) / t) s := by
      have h1 : HasDerivAt (fun r : ℝ => 2 * r * aO O) (2 * aO O) s := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_id s).const_mul (2 : ℝ)).mul_const (aO O)
      have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have h3 := (((hasDerivAt_const s
          (skewNormSq (A - O.1 * blockSkew N y * O.1.transpose))).sub h1).add h2).neg.div_const (2 * t)
      refine h3.congr_deriv ?_; field_simp [ht.ne']; ring
    have hexp := hpoly.exp.const_mul ((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)))
    refine hexp.congr_deriv ?_
    simp only [F1, F, heatKernel, hshift O s, skewNormSq_add_smul_skewBasis (hconj_skew O) hpq s, aO]
    ring
  have hdF1 : ∀ O s, HasDerivAt (fun r => F1 r O) (F2 s O) s := by
    intro O s
    have hc : HasDerivAt (fun r : ℝ => (aO O - r) / t) (-(1 / t)) s := by
      have h1 := ((hasDerivAt_const s (aO O)).sub (hasDerivAt_id s)).div_const t
      refine h1.congr_deriv ?_; ring
    refine (hc.mul (hdF O s)).congr_deriv ?_
    simp only [F2, F1]; field_simp [ht.ne']; ring
  have hg1 : ∀ s : ℝ, HasDerivAt g (∫ O, F1 s O ∂(haarSO (2 * N + 1))) s := fun s =>
    hasDerivAt_integral_haarSO F F1 s 1 zero_lt_one hF_cont.continuousOn hF1_cont.continuousOn
      (fun O r _ => hdF O r)
  have hg1_eq : deriv g = fun s => ∫ O, F1 s O ∂(haarSO (2 * N + 1)) := by
    funext s; exact (hg1 s).deriv
  have hg2 : HasDerivAt (fun s => ∫ O, F1 s O ∂(haarSO (2 * N + 1)))
      (∫ O, F2 0 O ∂(haarSO (2 * N + 1))) 0 :=
    hasDerivAt_integral_haarSO F1 F2 0 1 zero_lt_one hF1_cont.continuousOn hF2_cont.continuousOn
      (fun O r _ => hdF1 O r)
  rw [hg1_eq, hg2.deriv]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with O
  simp only [F2, F, aO, sub_zero, zero_smul, add_zero]

/-- `heatAvg` satisfies the `𝔰𝔬(2N+1)` heat equation `∂_t heatAvg = (1/2) Δ_{𝔰𝔬(2N+1)} heatAvg`. -/
private lemma heatAvg_so_heat_eq (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t)
    {A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ} (hA : A.transpose = -A) :
    deriv (fun r => heatAvg N y r A) t =
      (1 / 2 : ℝ) * ∑ p : Fin (2 * N + 1),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * N + 1) => p < q),
          deriv (deriv (fun s : ℝ => heatAvg N y t (A + s • skewBasis (2 * N + 1) p q))) (0 : ℝ) := by
  rw [(hasDerivAt_heatAvg_t N y t ht A).deriv]
  have hconj_skew : ∀ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      (A - O.1 * blockSkew N y * O.1.transpose).transpose =
        -(A - O.1 * blockSkew N y * O.1.transpose) := by
    intro O
    rw [Matrix.transpose_sub, hA, conj_blockSkew_transpose]; abel
  have hconj_cont := continuous_conj_blockSkew N y
  have hint_pair : ∀ (p q : Fin (2 * N + 1)),
      Integrable (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
        (((A - O.1 * blockSkew N y * O.1.transpose) p q) ^ 2 / t ^ 2 - 1 / t) *
          heatKernel N t A (O.1 * blockSkew N y * O.1.transpose)) (haarSO (2 * N + 1)) := by
    intro p q
    have hc : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
        (((A - O.1 * blockSkew N y * O.1.transpose) p q) ^ 2 / t ^ 2 - 1 / t) *
          heatKernel N t A (O.1 * blockSkew N y * O.1.transpose)) := by
      refine Continuous.mul ?_ ?_
      · exact (((continuous_matrix_apply (continuous_const.sub hconj_cont) p q).pow 2).div_const
          (t ^ 2)).sub continuous_const
      · exact continuous_heatKernel_comp N t continuous_const hconj_cont
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrhs_eq :
      (∑ p : Fin (2 * N + 1),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * N + 1) => p < q),
          deriv (deriv (fun s : ℝ => heatAvg N y t (A + s • skewBasis (2 * N + 1) p q))) (0 : ℝ)) =
      ∑ p : Fin (2 * N + 1),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * N + 1) => p < q),
          ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
            (((A - O.1 * blockSkew N y * O.1.transpose) p q) ^ 2 / t ^ 2 - 1 / t) *
              heatKernel N t A (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1)) := by
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q hq
    exact hasDerivAt_heatAvg_dir2 N y t ht hA (Finset.mem_filter.mp hq).2
  rw [hrhs_eq]
  have hswap1 : ∀ p : Fin (2 * N + 1),
      (∑ q ∈ Finset.univ.filter (fun q : Fin (2 * N + 1) => p < q),
        ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
          (((A - O.1 * blockSkew N y * O.1.transpose) p q) ^ 2 / t ^ 2 - 1 / t) *
            heatKernel N t A (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1))) =
      ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * N + 1) => p < q),
          (((A - O.1 * blockSkew N y * O.1.transpose) p q) ^ 2 / t ^ 2 - 1 / t) *
            heatKernel N t A (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1)) := by
    intro p
    rw [← integral_finsetSum _ (fun q _ => hint_pair p q)]
  simp_rw [hswap1]
  rw [← integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hint_pair p q))]
  rw [← integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with O
  have hsum_O :
      (∑ p : Fin (2 * N + 1), ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * N + 1) => p < q),
        (((A - O.1 * blockSkew N y * O.1.transpose) p q) ^ 2 / t ^ 2 - 1 / t) *
          heatKernel N t A (O.1 * blockSkew N y * O.1.transpose)) =
      (skewNormSq (A - O.1 * blockSkew N y * O.1.transpose) / t ^ 2 - (dimSO N : ℝ) / t) *
        heatKernel N t A (O.1 * blockSkew N y * O.1.transpose) := by
    simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [← skewNormSq_eq_sum_pairs (hconj_skew O), sum_pairsLT_one]
  rw [hsum_O]; field_simp [ht.ne']

/-- Cartan-slice coordinates of `heatAvg`: `f_t(x) = heatAvg N y t (blockSkew N x)`. -/
private noncomputable def heatSlice (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (x : Fin N → ℝ) : ℝ :=
  heatAvg N y t (blockSkew N x)

/-- First coordinate partial derivative of `heatSlice` explicitly as an `SO(2N+1)` integral. -/
private lemma hasDerivAt_heatSlice_coord (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t)
    (x : Fin N → ℝ) (k : Fin N) :
    HasDerivAt (fun u : ℝ => heatSlice N y t (Function.update x k u))
      (∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        -((x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) / t) *
          heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose)
          ∂(haarSO (2 * N + 1))) (x k) := by
  have hconj_skew := conj_blockSkew_transpose N y
  have hconj_cont := continuous_conj_blockSkew N y
  have hblock_cont : Continuous (fun u : ℝ => blockSkew N (Function.update x k u)) :=
    (continuous_blockSkew N).comp (continuous_pi fun i => by
      by_cases hik : i = k
      · subst hik; simp [Function.update_self]; exact continuous_id
      · simp [Function.update_of_ne hik]; exact continuous_const)
  let cO : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → Fin N → ℝ :=
    fun O => cartanProj N (O.1 * blockSkew N y * O.1.transpose)
  have hcOk_cont : Continuous (fun O => cO O k) := continuous_cartanProj_conj N y k
  let F : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun u O => heatKernel N t (blockSkew N (Function.update x k u)) (O.1 * blockSkew N y * O.1.transpose)
  let F' : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun u O => -((u - cO O k) / t) * F u O
  have hF_cont : Continuous (fun p' : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F p'.1 p'.2) :=
    continuous_heatKernel_comp N t (hblock_cont.comp continuous_fst) (hconj_cont.comp continuous_snd)
  have hF'_cont : Continuous (fun p' : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F' p'.1 p'.2) :=
    ((((continuous_fst.sub (hcOk_cont.comp continuous_snd)).div_const t).neg)).mul hF_cont
  have hd : ∀ O u, HasDerivAt (fun r => F r O) (F' u O) u := by
    intro O u
    have heq : (fun r => F r O) = fun r =>
        ((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) *
          Real.exp (-((∑ i ∈ Finset.univ.erase k, (x i - cO O i) ^ 2) +
            perpNormSq N (O.1 * blockSkew N y * O.1.transpose)) / (2 * t))) *
        Real.exp (-(r - cO O k) ^ 2 / (2 * t)) := by
      funext r
      simp only [F, heatKernel, skewNormSq_blockSkew_sub N _ (hconj_skew O), cO]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      have herase : (∑ i ∈ Finset.univ.erase k,
          (Function.update x k r i - cartanProj N (O.1 * blockSkew N y * O.1.transpose) i) ^ 2) =
          ∑ i ∈ Finset.univ.erase k, (x i - cartanProj N (O.1 * blockSkew N y * O.1.transpose) i) ^ 2 := by
        apply Finset.sum_congr rfl; intro i hi
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase]
      symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq]
    have hq : HasDerivAt (fun r : ℝ => -(r - cO O k) ^ 2 / (2 * t)) (-((u - cO O k) / t)) u := by
      have h1 := (((hasDerivAt_id u).sub_const (cO O k)).pow 2).neg.div_const (2 * t)
      refine h1.congr_deriv ?_; simp only [id_eq]; field_simp [ht.ne']; ring
    have hexp := hq.exp.const_mul
      ((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) *
        Real.exp (-((∑ i ∈ Finset.univ.erase k, (x i - cO O i) ^ 2) +
          perpNormSq N (O.1 * blockSkew N y * O.1.transpose)) / (2 * t)))
    refine hexp.congr_deriv ?_
    have hequ := congrFun heq u
    simp only [F', hequ]; ring
  have hres := hasDerivAt_integral_haarSO F F' (x k) 1 zero_lt_one
    hF_cont.continuousOn hF'_cont.continuousOn (fun O u _ => hd O u)
  have hup : Function.update x k (x k) = x := Function.update_eq_self k x
  simpa only [heatSlice, heatAvg, F, F', cO, hup] using hres

/-- Second coordinate partial derivative of `heatSlice` explicitly as an `SO(2N+1)` integral. -/
private lemma hasDerivAt_heatSlice_coord2 (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t)
    (x : Fin N → ℝ) (k : Fin N) :
    HasDerivAt (fun u : ℝ => deriv (fun v => heatSlice N y t (Function.update x k v)) u)
      (∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        (((x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 / t ^ 2 - 1 / t)) *
          heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose)
          ∂(haarSO (2 * N + 1))) (x k) := by
  have hconj_skew := conj_blockSkew_transpose N y
  have hconj_cont := continuous_conj_blockSkew N y
  have hblock_cont : Continuous (fun u : ℝ => blockSkew N (Function.update x k u)) :=
    (continuous_blockSkew N).comp (continuous_pi fun i => by
      by_cases hik : i = k
      · subst hik; simp [Function.update_self]; exact continuous_id
      · simp [Function.update_of_ne hik]; exact continuous_const)
  let cO : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → Fin N → ℝ :=
    fun O => cartanProj N (O.1 * blockSkew N y * O.1.transpose)
  have hcOk_cont : Continuous (fun O => cO O k) := continuous_cartanProj_conj N y k
  let F : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun u O => heatKernel N t (blockSkew N (Function.update x k u)) (O.1 * blockSkew N y * O.1.transpose)
  let F1 : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun u O => -((u - cO O k) / t) * F u O
  let F2 : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun u O => (((u - cO O k) ^ 2 / t ^ 2 - 1 / t)) * F u O
  have hderiv_eq : (fun u : ℝ => deriv (fun v => heatSlice N y t (Function.update x k v)) u) =
      fun u => ∫ O, F1 u O ∂(haarSO (2 * N + 1)) := by
    funext u
    have h1 := hasDerivAt_heatSlice_coord N y t ht (Function.update x k u) k
    have h2 : (fun v => heatSlice N y t (Function.update (Function.update x k u) k v)) =
        fun v => heatSlice N y t (Function.update x k v) := by
      funext v; simp [Function.update_idem]
    rw [h2, Function.update_self] at h1
    exact h1.deriv
  rw [hderiv_eq]
  have hF_cont : Continuous (fun p' : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F p'.1 p'.2) :=
    continuous_heatKernel_comp N t (hblock_cont.comp continuous_fst) (hconj_cont.comp continuous_snd)
  have hF1_cont : Continuous (fun p' : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F1 p'.1 p'.2) :=
    ((((continuous_fst.sub (hcOk_cont.comp continuous_snd)).div_const t).neg)).mul hF_cont
  have hF2_cont : Continuous (fun p' : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F2 p'.1 p'.2) :=
    ((((continuous_fst.sub (hcOk_cont.comp continuous_snd)).pow 2).div_const (t ^ 2)).sub
      continuous_const).mul hF_cont
  have hdF : ∀ O u, HasDerivAt (fun r => F r O) (F1 u O) u := by
    intro O u
    have heq : (fun r => F r O) = fun r =>
        ((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) *
          Real.exp (-((∑ i ∈ Finset.univ.erase k, (x i - cO O i) ^ 2) +
            perpNormSq N (O.1 * blockSkew N y * O.1.transpose)) / (2 * t))) *
        Real.exp (-(r - cO O k) ^ 2 / (2 * t)) := by
      funext r
      simp only [F, heatKernel, skewNormSq_blockSkew_sub N _ (hconj_skew O), cO]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      have herase : (∑ i ∈ Finset.univ.erase k,
          (Function.update x k r i - cartanProj N (O.1 * blockSkew N y * O.1.transpose) i) ^ 2) =
          ∑ i ∈ Finset.univ.erase k, (x i - cartanProj N (O.1 * blockSkew N y * O.1.transpose) i) ^ 2 := by
        apply Finset.sum_congr rfl; intro i hi
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase]
      symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq]
    have hq : HasDerivAt (fun r : ℝ => -(r - cO O k) ^ 2 / (2 * t)) (-((u - cO O k) / t)) u := by
      have h1 := (((hasDerivAt_id u).sub_const (cO O k)).pow 2).neg.div_const (2 * t)
      refine h1.congr_deriv ?_; simp only [id_eq]; field_simp [ht.ne']; ring
    refine (hq.exp.const_mul _).congr_deriv ?_
    have hequ := congrFun heq u
    simp only [F1, hequ]; ring
  have hdF1 : ∀ O u, HasDerivAt (fun r => F1 r O) (F2 u O) u := by
    intro O u
    have hc : HasDerivAt (fun r : ℝ => -((r - cO O k) / t)) (-(1 / t)) u := by
      have h1 := (((hasDerivAt_id u).sub_const (cO O k)).div_const t).neg
      refine h1.congr_deriv ?_; ring
    refine (hc.mul (hdF O u)).congr_deriv ?_
    simp only [F2, F1]; field_simp [ht.ne']; ring
  have hres := hasDerivAt_integral_haarSO F1 F2 (x k) 1 zero_lt_one
    hF1_cont.continuousOn hF2_cont.continuousOn (fun O u _ => hdF1 O u)
  have hup : Function.update x k (x k) = x := Function.update_eq_self k x
  simpa only [F2, F, cO, hup] using hres

/-- Cartan perturbation `B_x + s E_{2i, 2i+1} = B_{update x i (x i + s)}`. -/
private lemma blockSkew_add_cartan_basis (N : ℕ) (x : Fin N → ℝ) (i : Fin N) (s : ℝ) :
    blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ =
      blockSkew N (Function.update x i (x i + s)) := by
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, skewBasis, Matrix.of_apply]
  by_cases h1 : p = ⟨2 * i.1, by omega⟩ ∧ q = ⟨2 * i.1 + 1, by omega⟩
  · rcases h1 with ⟨rfl, rfl⟩
    have hne : ¬((⟨2 * i.1, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * i.1 + 1, by omega⟩ ∧
        (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * i.1, by omega⟩) := by
      intro hc; have := congrArg Fin.val hc.1; dsimp only at this; omega
    simp only [hne, ↓reduceIte, and_self, (blockSkew_apply_pair N _ i).1, Function.update_self]
    ring
  · by_cases h2 : p = ⟨2 * i.1 + 1, by omega⟩ ∧ q = ⟨2 * i.1, by omega⟩
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [h1, ↓reduceIte, and_self, (blockSkew_apply_pair N _ i).2, Function.update_self]
      ring
    · simp only [h1, h2, ↓reduceIte, sub_self, mul_zero, add_zero]
      by_cases hpi : p.1 / 2 < N
      · by_cases heq : (⟨p.1 / 2, hpi⟩ : Fin N) = i
        · have hp : p.1 = 2 * i.1 ∨ p.1 = 2 * i.1 + 1 := by
            have := congrArg Fin.val heq; dsimp only at this; omega
          rw [blockSkew_apply_other, blockSkew_apply_other]
          · rintro ⟨j, ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩⟩
            · have hji : j = i := by ext; omega
              subst hji; exact h1 ⟨Fin.ext hp1, Fin.ext hq1⟩
            · have hji : j = i := by ext; omega
              subst hji; exact h2 ⟨Fin.ext hp1, Fin.ext hq1⟩
          · rintro ⟨j, ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩⟩
            · have hji : j = i := by ext; omega
              subst hji; exact h1 ⟨Fin.ext hp1, Fin.ext hq1⟩
            · have hji : j = i := by ext; omega
              subst hji; exact h2 ⟨Fin.ext hp1, Fin.ext hq1⟩
        · simp only [blockSkew, Matrix.of_apply, hpi, ↓reduceDIte]
          split_ifs
          · rw [Function.update_of_ne heq]
          · rw [Function.update_of_ne heq]
          · rfl
      · simp only [blockSkew, Matrix.of_apply, hpi, ↓reduceDIte]

/-- Cartan second directional derivative equals the `i`-th coordinate second partial of `heatSlice`. -/
private lemma heatAvg_dir2_cartan (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    deriv (deriv (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩))) (0 : ℝ) =
    deriv (deriv (fun u => heatSlice N y t (Function.update x i u))) (x i) := by
  have heq : (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩)) =
      fun s => (fun u => heatSlice N y t (Function.update x i u)) (x i + s) := by
    funext s; rw [blockSkew_add_cartan_basis]; rfl
  rw [heq]
  have hd1 : deriv (fun s : ℝ => (fun u => heatSlice N y t (Function.update x i u)) (x i + s)) =
      fun s => deriv (fun u => heatSlice N y t (Function.update x i u)) (x i + s) := by
    funext s
    exact deriv_comp_const_add (f := fun u => heatSlice N y t (Function.update x i u)) (x i) s
  rw [hd1]
  have := deriv_comp_const_add
    (f := deriv (fun u => heatSlice N y t (Function.update x i u))) (x i) 0
  simpa using this

/-- Plane-to-axis second directional derivative for both `(2i, 2N)` and `(2i+1, 2N)`. -/
private lemma heatAvg_dir2_axis (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t)
    (x : Fin N → ℝ) (i : Fin N) (hxi : x i ≠ 0) :
    deriv (deriv (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * N, by omega⟩))) (0 : ℝ) =
      (1 / x i) * deriv (fun u => heatSlice N y t (Function.update x i u)) (x i) ∧
    deriv (deriv (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * N, by omega⟩))) (0 : ℝ) =
      (1 / x i) * deriv (fun u => heatSlice N y t (Function.update x i u)) (x i) := by
  have hrot : ∀ s : ℝ,
      heatAvg N y t (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * N, by omega⟩) =
      heatAvg N y t (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * N, by omega⟩) := by
    intro s
    rw [← heatAvg_conj N y t (rot90SO N i)
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * N, by omega⟩)]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      rot90SO_conj_blockSkew N i x,
      rot90SO_conj_skewBasis N i ⟨2 * N, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
  have haxis_eq : ∀ s : ℝ,
      heatAvg N y t (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * N, by omega⟩) =
      heatSlice N y t (Function.update x i (x i * Real.sqrt (1 + s ^ 2 / x i ^ 2))) := by
    intro s
    rcases so3Axis_conj N i x hxi s with ⟨Q, hQ⟩
    rw [← heatAvg_conj N y t Q, hQ]; rfl
  let r : ℝ → ℝ := fun s => x i * Real.sqrt (1 + s ^ 2 / x i ^ 2)
  let h : ℝ → ℝ := fun u => heatSlice N y t (Function.update x i u)
  have hr0 : r 0 = x i := by simp [r]
  have hr_deriv : ∀ s : ℝ,
      HasDerivAt r (s / (x i * Real.sqrt (1 + s ^ 2 / x i ^ 2))) s := by
    intro s
    have hpos : 0 < 1 + s ^ 2 / x i ^ 2 := by positivity
    have hinner : HasDerivAt (fun u : ℝ => 1 + u ^ 2 / x i ^ 2) (2 * s / x i ^ 2) s := by
      have h1 := ((hasDerivAt_pow 2 s).div_const (x i ^ 2)).const_add (1 : ℝ)
      refine h1.congr_deriv ?_; ring
    have hsq := (hinner.sqrt hpos.ne').const_mul (x i)
    refine hsq.congr_deriv ?_
    have hsq_ne : Real.sqrt (1 + s ^ 2 / x i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hxi, hsq_ne]
  have hr'_deriv0 : HasDerivAt (fun s => s / (x i * Real.sqrt (1 + s ^ 2 / x i ^ 2))) (1 / x i) 0 := by
    have hnum : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
    have hden : HasDerivAt r 0 0 := by simpa using hr_deriv 0
    have hdiv := hnum.div hden (by rw [hr0]; exact hxi)
    refine hdiv.congr_deriv ?_
    rw [hr0]; field_simp [hxi]; ring
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (deriv h u) u := fun u => by
    have h1 := hasDerivAt_heatSlice_coord N y t ht (Function.update x i u) i
    have h2 : (fun v => heatSlice N y t (Function.update (Function.update x i u) i v)) = h := by
      funext v; simp [h, Function.update_idem]
    rw [h2, Function.update_self] at h1
    exact h1.deriv ▸ h1
  have hh'_diff : DifferentiableAt ℝ (deriv h) (x i) :=
    (hasDerivAt_heatSlice_coord2 N y t ht x i).differentiableAt
  have hcomp1 : ∀ s : ℝ,
      HasDerivAt (fun u => h (r u)) (deriv h (r s) * (s / (x i * Real.sqrt (1 + s ^ 2 / x i ^ 2)))) s :=
    fun s => (hh_deriv (r s)).comp s (hr_deriv s)
  have hcomp1_eq : deriv (fun u => h (r u)) =
      fun s => deriv h (r s) * (s / (x i * Real.sqrt (1 + s ^ 2 / x i ^ 2))) := by
    funext s; exact (hcomp1 s).deriv
  have hcomp2 : HasDerivAt (fun s => deriv h (r s) * (s / (x i * Real.sqrt (1 + s ^ 2 / x i ^ 2))))
      (deriv h (x i) * (1 / x i)) 0 := by
    have hleft : DifferentiableAt ℝ (fun s => deriv h (r s)) 0 := by
      have h1 : DifferentiableAt ℝ (deriv h) (r 0) := by rw [hr0]; exact hh'_diff
      exact h1.comp 0 (hr_deriv 0).differentiableAt
    have hmul := hleft.hasDerivAt.mul hr'_deriv0
    refine hmul.congr_deriv ?_
    rw [hr0]; ring
  have hmain : deriv (deriv (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * N, by omega⟩))) (0 : ℝ) =
      (1 / x i) * deriv h (x i) := by
    have heq : (fun s : ℝ => heatAvg N y t
        (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * N, by omega⟩)) =
        fun s => h (r s) := funext haxis_eq
    rw [heq, hcomp1_eq, hcomp2.deriv]; ring
  refine ⟨hmain, ?_⟩
  have heq2 : (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * N, by omega⟩)) =
      fun s : ℝ => heatAvg N y t
        (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * N, by omega⟩) :=
    funext hrot
  rw [heq2, hmain]

/-- Helper definitions matching the explicit `so4Plane_conj` curves `θ(s), φ(s), α(s), β(s)`. -/
private noncomputable def so4Theta (a b s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.arctan (2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2))

private noncomputable def so4Phi (a b s : ℝ) : ℝ :=
  let θ := so4Theta a b s
  Real.arctan ((s * Real.cos θ - b * Real.sin θ) / (a * Real.cos θ))

private noncomputable def so4Alpha (a b s : ℝ) : ℝ :=
  let θ := so4Theta a b s
  let φ := so4Phi a b s
  a * Real.cos θ * Real.cos φ + (s * Real.cos θ - b * Real.sin θ) * Real.sin φ

private noncomputable def so4Beta (a b s : ℝ) : ℝ :=
  let θ := so4Theta a b s
  let φ := so4Phi a b s
  (-a) * Real.sin θ * Real.sin φ + (b * Real.cos θ + s * Real.sin θ) * Real.cos φ

/-- Exact 0th, 1st, and 2nd derivatives of `so4Alpha` and `so4Beta` at `s = 0`, deduced
algebraically from the exact invariants `α(s)^2 + β(s)^2 = a^2 + b^2 + s^2` and `α(s) β(s) = a b`. -/
private lemma so4Alpha_beta_deriv2 (a b : ℝ) (ha : a ≠ 0) (hab : a ^ 2 ≠ b ^ 2) :
    so4Alpha a b 0 = a ∧ so4Beta a b 0 = b ∧
    ContDiffAt ℝ 2 (so4Alpha a b) 0 ∧ ContDiffAt ℝ 2 (so4Beta a b) 0 ∧
    deriv (so4Alpha a b) 0 = 0 ∧ deriv (so4Beta a b) 0 = 0 ∧
    deriv (deriv (so4Alpha a b)) 0 = a / (a ^ 2 - b ^ 2) ∧
    deriv (deriv (so4Beta a b)) 0 = b / (b ^ 2 - a ^ 2) := by
  have hden0 : b ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hα0 : so4Alpha a b 0 = a := by
    simp [so4Alpha, so4Phi, so4Theta]
  have hβ0 : so4Beta a b 0 = b := by
    simp [so4Beta, so4Phi, so4Theta]
  -- Smoothness (C^2) at 0
  have hθ_c2 : ContDiffAt ℝ 2 (so4Theta a b) 0 := by
    unfold so4Theta
    have hnum : ContDiffAt ℝ 2 (fun s : ℝ => 2 * b * s) 0 :=
      contDiffAt_const.mul contDiffAt_id
    have hden : ContDiffAt ℝ 2 (fun s : ℝ => b ^ 2 - a ^ 2 - s ^ 2) 0 :=
      contDiffAt_const.sub (contDiffAt_id.pow 2)
    have hq : ContDiffAt ℝ 2 (fun s : ℝ => 2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2)) 0 :=
      hnum.div hden (by simpa using hden0)
    have hat : ContDiffAt ℝ 2 Real.arctan (2 * b * 0 / (b ^ 2 - a ^ 2 - 0 ^ 2)) :=
      Real.contDiff_arctan.contDiffAt
    exact contDiffAt_const.mul (ContDiffAt.comp (g := Real.arctan) 0 hat hq)
  have hcosθ_c2 : ContDiffAt ℝ 2 (fun s => Real.cos (so4Theta a b s)) 0 :=
    ContDiffAt.comp (g := Real.cos) 0 Real.contDiff_cos.contDiffAt hθ_c2
  have hsinθ_c2 : ContDiffAt ℝ 2 (fun s => Real.sin (so4Theta a b s)) 0 :=
    ContDiffAt.comp (g := Real.sin) 0 Real.contDiff_sin.contDiffAt hθ_c2
  have hφ_c2 : ContDiffAt ℝ 2 (so4Phi a b) 0 := by
    unfold so4Phi
    have hnum : ContDiffAt ℝ 2 (fun s => s * Real.cos (so4Theta a b s) - b * Real.sin (so4Theta a b s)) 0 :=
      (contDiffAt_id.mul hcosθ_c2).sub (contDiffAt_const.mul hsinθ_c2)
    have hden : ContDiffAt ℝ 2 (fun s => a * Real.cos (so4Theta a b s)) 0 :=
      contDiffAt_const.mul hcosθ_c2
    have hden_ne : a * Real.cos (so4Theta a b 0) ≠ 0 := by
      simp [so4Theta, ha]
    have hq := hnum.div hden hden_ne
    have hat : ContDiffAt ℝ 2 Real.arctan
        ((0 * Real.cos (so4Theta a b 0) - b * Real.sin (so4Theta a b 0)) /
          (a * Real.cos (so4Theta a b 0))) := Real.contDiff_arctan.contDiffAt
    exact ContDiffAt.comp (g := Real.arctan) 0 hat hq
  have hcosφ_c2 : ContDiffAt ℝ 2 (fun s => Real.cos (so4Phi a b s)) 0 :=
    ContDiffAt.comp (g := Real.cos) 0 Real.contDiff_cos.contDiffAt hφ_c2
  have hsinφ_c2 : ContDiffAt ℝ 2 (fun s => Real.sin (so4Phi a b s)) 0 :=
    ContDiffAt.comp (g := Real.sin) 0 Real.contDiff_sin.contDiffAt hφ_c2
  have hα_c2 : ContDiffAt ℝ 2 (so4Alpha a b) 0 := by
    unfold so4Alpha
    exact ((contDiffAt_const.mul hcosθ_c2).mul hcosφ_c2).add
      (((contDiffAt_id.mul hcosθ_c2).sub (contDiffAt_const.mul hsinθ_c2)).mul hsinφ_c2)
  have hβ_c2 : ContDiffAt ℝ 2 (so4Beta a b) 0 := by
    unfold so4Beta
    exact ((contDiffAt_const.mul hsinθ_c2).mul hsinφ_c2).add
      (((contDiffAt_const.mul hcosθ_c2).add (contDiffAt_id.mul hsinθ_c2)).mul hcosφ_c2)
  -- Exact polynomial invariants on a neighborhood of 0
  have hinv : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      so4Alpha a b s ^ 2 + so4Beta a b s ^ 2 = a ^ 2 + b ^ 2 + s ^ 2 ∧
      so4Alpha a b s * so4Beta a b s = a * b := by
    have hden_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), b ^ 2 - a ^ 2 - s ^ 2 ≠ 0 :=
      (by fun_prop : Continuous (fun s : ℝ => b ^ 2 - a ^ 2 - s ^ 2)).continuousAt.eventually_ne
        (by simpa using hden0)
    filter_upwards [hden_ev] with s hden
    set θ := so4Theta a b s
    set φ := so4Phi a b s
    set α := so4Alpha a b s
    set β := so4Beta a b s
    have hθ_bd : |θ| < Real.pi / 4 := by
      have hat := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2)),
        Real.arctan_lt_pi_div_two _⟩
      simp only [θ, so4Theta, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
      linarith
    have hcθ_pos : 0 < Real.cos θ := by
      apply Real.cos_pos_of_mem_Ioo
      have h1 := (abs_lt.mp hθ_bd).1; have h2 := (abs_lt.mp hθ_bd).2
      constructor <;> linarith [Real.pi_pos]
    have hcφ_pos : 0 < Real.cos φ := Real.cos_arctan_pos _
    have hcos2θ_ne : Real.cos (2 * θ) ≠ 0 := by
      apply ne_of_gt; apply Real.cos_pos_of_mem_Ioo
      have h1 := (abs_lt.mp hθ_bd).1; have h2 := (abs_lt.mp hθ_bd).2
      constructor <;> linarith [Real.pi_pos]
    have htan2θ : Real.tan (2 * θ) = 2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2) := by
      have h2θ : 2 * θ = Real.arctan (2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2)) := by
        simp only [θ, so4Theta]; ring
      rw [h2θ, Real.tan_arctan]
    have hθ_rel : (b ^ 2 - a ^ 2 - s ^ 2) * (Real.sin θ * Real.cos θ) =
        b * s * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
      have h1 : Real.sin (2 * θ) / Real.cos (2 * θ) = 2 * b * s / (b ^ 2 - a ^ 2 - s ^ 2) := by
        rw [← Real.tan_eq_sin_div_cos, htan2θ]
      have h2 : (b ^ 2 - a ^ 2 - s ^ 2) * Real.sin (2 * θ) = 2 * b * s * Real.cos (2 * θ) := by
        linarith [(div_eq_div_iff hcos2θ_ne hden).mp h1]
      rw [Real.sin_two_mul, Real.cos_two_mul'] at h2
      linarith [Real.sin_sq_add_cos_sq θ]
    have htanφ : Real.sin φ / Real.cos φ = (s * Real.cos θ - b * Real.sin θ) / (a * Real.cos θ) := by
      rw [← Real.tan_eq_sin_div_cos]
      simp only [φ, so4Phi, θ, Real.tan_arctan]
    have hN02 : a * Real.cos θ * Real.sin φ - (s * Real.cos θ - b * Real.sin θ) * Real.cos φ = 0 := by
      linarith [(div_eq_div_iff hcφ_pos.ne' (mul_ne_zero ha hcθ_pos.ne')).mp htanφ]
    have hN31 : a * Real.sin θ * Real.cos φ + (b * Real.cos θ + s * Real.sin θ) * Real.sin φ = 0 := by
      have hmul : (a * Real.cos θ) *
          (a * Real.sin θ * Real.cos φ + (b * Real.cos θ + s * Real.sin θ) * Real.sin φ) = 0 := by
        have hsφ : a * Real.cos θ * Real.sin φ = (s * Real.cos θ - b * Real.sin θ) * Real.cos φ := by
          linarith
        calc
          (a * Real.cos θ) * (a * Real.sin θ * Real.cos φ + (b * Real.cos θ + s * Real.sin θ) * Real.sin φ)
              = a ^ 2 * Real.sin θ * Real.cos θ * Real.cos φ +
                (b * Real.cos θ + s * Real.sin θ) * (a * Real.cos θ * Real.sin φ) := by ring
          _ = (a ^ 2 * (Real.sin θ * Real.cos θ) +
                (b * Real.cos θ + s * Real.sin θ) * (s * Real.cos θ - b * Real.sin θ)) * Real.cos φ := by
              rw [hsφ]; ring
          _ = (b * s * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
                (b ^ 2 - a ^ 2 - s ^ 2) * (Real.sin θ * Real.cos θ)) * Real.cos φ := by ring
          _ = 0 := by rw [hθ_rel, sub_self, zero_mul]
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha hcθ_pos.ne')
    have hscθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hscφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    constructor
    · have h1 : α ^ 2 + (a * Real.cos θ * Real.sin φ - (s * Real.cos θ - b * Real.sin θ) * Real.cos φ) ^ 2 =
          ((a * Real.cos θ) ^ 2 + (s * Real.cos θ - b * Real.sin θ) ^ 2) *
            (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by simp only [α, so4Alpha, θ, φ]; ring
      have h2 : β ^ 2 + (a * Real.sin θ * Real.cos φ + (b * Real.cos θ + s * Real.sin θ) * Real.sin φ) ^ 2 =
          ((a * Real.sin θ) ^ 2 + (b * Real.cos θ + s * Real.sin θ) ^ 2) *
            (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by simp only [β, so4Beta, θ, φ]; ring
      rw [hN02, hscφ] at h1
      rw [hN31, hscφ] at h2
      have h3 : ((a * Real.cos θ) ^ 2 + (s * Real.cos θ - b * Real.sin θ) ^ 2) +
          ((a * Real.sin θ) ^ 2 + (b * Real.cos θ + s * Real.sin θ) ^ 2) =
          (a ^ 2 + b ^ 2 + s ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      rw [hscθ] at h3
      linarith
    · have h1 : α * β +
          (a * Real.cos θ * Real.sin φ - (s * Real.cos θ - b * Real.sin θ) * Real.cos φ) *
          (a * Real.sin θ * Real.cos φ + (b * Real.cos θ + s * Real.sin θ) * Real.sin φ) =
          a * b * (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
        simp only [α, β, so4Alpha, so4Beta, θ, φ]; ring
      rw [hN02, hscθ, hscφ] at h1
      linarith
  -- Extract HasDerivAt for α, β, α', β' near 0 from ContDiffAt 2
  have hα_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (so4Alpha a b) s :=
    hα_c2.eventually (by norm_num)
  have hβ_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (so4Beta a b) s :=
    hβ_c2.eventually (by norm_num)
  rcases Metric.mem_nhds_iff.mp (hα_ev.and hβ_ev) with ⟨δ0, hδ0_pos, hδ0⟩
  have hα_on : ContDiffOn ℝ 2 (so4Alpha a b) (Metric.ball 0 δ0) :=
    fun s hs => (hδ0 hs).1.contDiffWithinAt
  have hβ_on : ContDiffOn ℝ 2 (so4Beta a b) (Metric.ball 0 δ0) :=
    fun s hs => (hδ0 hs).2.contDiffWithinAt
  have hα'_c1 : ContDiffAt ℝ 1 (deriv (so4Alpha a b)) 0 :=
    (hα_on.deriv_of_isOpen Metric.isOpen_ball (by norm_num)).contDiffAt
      (Metric.ball_mem_nhds 0 hδ0_pos)
  have hβ'_c1 : ContDiffAt ℝ 1 (deriv (so4Beta a b)) 0 :=
    (hβ_on.deriv_of_isOpen Metric.isOpen_ball (by norm_num)).contDiffAt
      (Metric.ball_mem_nhds 0 hδ0_pos)
  -- Differentiate both invariants on a neighborhood of 0
  have hd_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
      2 * so4Alpha a b s * deriv (so4Alpha a b) s + 2 * so4Beta a b s * deriv (so4Beta a b) s = 2 * s ∧
      deriv (so4Alpha a b) s * so4Beta a b s + so4Alpha a b s * deriv (so4Beta a b) s = 0 := by
    have hinv_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
        (fun r => so4Alpha a b r ^ 2 + so4Beta a b r ^ 2) =ᶠ[𝓝 s] (fun r => a ^ 2 + b ^ 2 + r ^ 2) ∧
        (fun r => so4Alpha a b r * so4Beta a b r) =ᶠ[𝓝 s] (fun _ => a * b) := by
      filter_upwards [hinv.eventually_nhds] with s hs
      exact ⟨hs.mono fun r hr => hr.1, hs.mono fun r hr => hr.2⟩
    filter_upwards [hinv_ev, hα_ev, hβ_ev] with s ⟨h1, h2⟩ hαs hβs
    have hdα : HasDerivAt (so4Alpha a b) (deriv (so4Alpha a b) s) s :=
      (hαs.differentiableAt (by norm_num)).hasDerivAt
    have hdβ : HasDerivAt (so4Beta a b) (deriv (so4Beta a b) s) s :=
      (hβs.differentiableAt (by norm_num)).hasDerivAt
    have hsq_d : HasDerivAt (fun r => so4Alpha a b r ^ 2 + so4Beta a b r ^ 2)
        (2 * so4Alpha a b s * deriv (so4Alpha a b) s + 2 * so4Beta a b s * deriv (so4Beta a b) s) s := by
      have ha2 := (hdα.pow 2)
      have hb2 := (hdβ.pow 2)
      refine (ha2.add hb2).congr_deriv ?_; ring
    have hrhs_sq : HasDerivAt (fun r : ℝ => a ^ 2 + b ^ 2 + r ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add (a ^ 2 + b ^ 2)
    have hmul_d : HasDerivAt (fun r => so4Alpha a b r * so4Beta a b r)
        (deriv (so4Alpha a b) s * so4Beta a b s + so4Alpha a b s * deriv (so4Beta a b) s) s :=
      hdα.mul hdβ
    have hrhs_mul : HasDerivAt (fun _ : ℝ => a * b) 0 s := hasDerivAt_const s (a * b)
    exact ⟨(hsq_d.congr_of_eventuallyEq h1.symm).unique hrhs_sq,
      (hmul_d.congr_of_eventuallyEq h2.symm).unique hrhs_mul⟩
  -- Evaluate at s = 0 to get α'(0) = 0, β'(0) = 0
  have hd0 := hd_ev.self_of_nhds
  rw [hα0, hβ0] at hd0
  have hα'0 : deriv (so4Alpha a b) 0 = 0 := by
    have h1 : (a ^ 2 - b ^ 2) * deriv (so4Alpha a b) 0 = 0 := by
      have hid : 2 * (a ^ 2 - b ^ 2) * deriv (so4Alpha a b) 0 =
          a * (2 * a * deriv (so4Alpha a b) 0 + 2 * b * deriv (so4Beta a b) 0) -
          2 * b * (deriv (so4Alpha a b) 0 * b + a * deriv (so4Beta a b) 0) := by ring
      rw [hd0.1, hd0.2] at hid; linarith
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hab)
  have hβ'0 : deriv (so4Beta a b) 0 = 0 := by
    have h1 : (b ^ 2 - a ^ 2) * deriv (so4Beta a b) 0 = 0 := by
      have hid : 2 * (b ^ 2 - a ^ 2) * deriv (so4Beta a b) 0 =
          b * (2 * a * deriv (so4Alpha a b) 0 + 2 * b * deriv (so4Beta a b) 0) -
          2 * a * (deriv (so4Alpha a b) 0 * b + a * deriv (so4Beta a b) 0) := by ring
      rw [hd0.1, hd0.2] at hid; linarith
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (Ne.symm hab))
  -- Differentiate once more at s = 0
  have hdα0 : HasDerivAt (so4Alpha a b) 0 0 := by
    simpa only [hα'0] using (hα_c2.differentiableAt (by norm_num)).hasDerivAt
  have hdβ0 : HasDerivAt (so4Beta a b) 0 0 := by
    simpa only [hβ'0] using (hβ_c2.differentiableAt (by norm_num)).hasDerivAt
  have hdα'0 : HasDerivAt (deriv (so4Alpha a b)) (deriv (deriv (so4Alpha a b)) 0) 0 :=
    (hα'_c1.differentiableAt (by norm_num)).hasDerivAt
  have hdβ'0 : HasDerivAt (deriv (so4Beta a b)) (deriv (deriv (so4Beta a b)) 0) 0 :=
    (hβ'_c1.differentiableAt (by norm_num)).hasDerivAt
  have h2_1 : 2 * a * deriv (deriv (so4Alpha a b)) 0 + 2 * b * deriv (deriv (so4Beta a b)) 0 = 2 := by
    have hL : HasDerivAt (fun s => 2 * so4Alpha a b s * deriv (so4Alpha a b) s +
        2 * so4Beta a b s * deriv (so4Beta a b) s)
        (2 * a * deriv (deriv (so4Alpha a b)) 0 + 2 * b * deriv (deriv (so4Beta a b)) 0) 0 := by
      have ha' := (hdα0.const_mul 2).mul hdα'0
      have hb' := (hdβ0.const_mul 2).mul hdβ'0
      refine (ha'.add hb').congr_deriv ?_
      rw [hα0, hβ0, hα'0, hβ'0]; ring
    have hR : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have hEv : (fun s : ℝ => 2 * s) =ᶠ[𝓝 (0 : ℝ)]
        (fun s => 2 * so4Alpha a b s * deriv (so4Alpha a b) s +
          2 * so4Beta a b s * deriv (so4Beta a b) s) :=
      hd_ev.mono fun s hs => hs.1.symm
    exact (hL.congr_of_eventuallyEq hEv).unique hR
  have h2_2 : deriv (deriv (so4Alpha a b)) 0 * b + a * deriv (deriv (so4Beta a b)) 0 = 0 := by
    have hL : HasDerivAt (fun s => deriv (so4Alpha a b) s * so4Beta a b s +
        so4Alpha a b s * deriv (so4Beta a b) s)
        (deriv (deriv (so4Alpha a b)) 0 * b + a * deriv (deriv (so4Beta a b)) 0) 0 := by
      have h1 := hdα'0.mul hdβ0
      have h2 := hdα0.mul hdβ'0
      refine (h1.add h2).congr_deriv ?_
      rw [hα0, hβ0, hα'0, hβ'0]; ring
    have hR : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
    have hEv : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s => deriv (so4Alpha a b) s * so4Beta a b s +
          so4Alpha a b s * deriv (so4Beta a b) s) :=
      hd_ev.mono fun s hs => hs.2.symm
    exact (hL.congr_of_eventuallyEq hEv).unique hR
  have hα''0 : deriv (deriv (so4Alpha a b)) 0 = a / (a ^ 2 - b ^ 2) := by
    have hne : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab
    rw [eq_div_iff hne]
    have hid : 2 * (deriv (deriv (so4Alpha a b)) 0 * (a ^ 2 - b ^ 2)) =
        a * (2 * a * deriv (deriv (so4Alpha a b)) 0 + 2 * b * deriv (deriv (so4Beta a b)) 0) -
        2 * b * (deriv (deriv (so4Alpha a b)) 0 * b + a * deriv (deriv (so4Beta a b)) 0) := by ring
    rw [h2_1, h2_2] at hid; linarith
  have hβ''0 : deriv (deriv (so4Beta a b)) 0 = b / (b ^ 2 - a ^ 2) := by
    have hne : b ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    rw [eq_div_iff hne]
    have hid : 2 * (deriv (deriv (so4Beta a b)) 0 * (b ^ 2 - a ^ 2)) =
        b * (2 * a * deriv (deriv (so4Alpha a b)) 0 + 2 * b * deriv (deriv (so4Beta a b)) 0) -
        2 * a * (deriv (deriv (so4Alpha a b)) 0 * b + a * deriv (deriv (so4Beta a b)) 0) := by ring
    rw [h2_1, h2_2] at hid; linarith
  exact ⟨hα0, hβ0, hα_c2, hβ_c2, hα'0, hβ'0, hα''0, hβ''0⟩

/-- Helper: `skewBasis d p q = -skewBasis d q p`. -/
private lemma skewBasis_swap (d : ℕ) (p q : Fin d) :
    skewBasis d p q = -(skewBasis d q p) := by
  ext i j
  simp only [skewBasis, Matrix.neg_apply, Matrix.of_apply]; ring

/-- Plane-to-plane second directional derivatives for all 4 pairs `(2i+ε₁, 2j+ε₂)` (`i < j`). -/
private lemma heatAvg_dir2_plane (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t)
    (x : Fin N → ℝ) {i j : Fin N} (hij : i < j) (hxi : x i ≠ 0) (hxij : x i ^ 2 ≠ x j ^ 2) :
    let val : ℝ :=
      (x i / (x i ^ 2 - x j ^ 2)) * deriv (fun u => heatSlice N y t (Function.update x i u)) (x i) +
      (x j / (x j ^ 2 - x i ^ 2)) * deriv (fun u => heatSlice N y t (Function.update x j u)) (x j)
    deriv (deriv (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩))) (0 : ℝ) = val ∧
    deriv (deriv (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩))) (0 : ℝ) = val ∧
    deriv (deriv (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩))) (0 : ℝ) = val ∧
    deriv (deriv (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩))) (0 : ℝ) = val := by
  intro val
  have hne_ij : i ≠ j := ne_of_lt hij
  -- All 4 pairs have identical heatAvg via rot90SO N i and rot90SO N j
  have hrot_i : ∀ (q : Fin (2 * N + 1)) (_hq1 : q.1 ≠ 2 * i.1) (_hq2 : q.1 ≠ 2 * i.1 + 1) (s : ℝ),
      heatAvg N y t (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ q) =
      heatAvg N y t (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ q) := by
    intro q hq1 hq2 s
    rw [← heatAvg_conj N y t (rot90SO N i)
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ q)]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      rot90SO_conj_blockSkew N i x, rot90SO_conj_skewBasis N i q hq1 hq2]
  have hrot_j : ∀ (p : Fin (2 * N + 1)) (_hp1 : p.1 ≠ 2 * j.1) (_hp2 : p.1 ≠ 2 * j.1 + 1) (s : ℝ),
      heatAvg N y t (blockSkew N x + s • skewBasis (2 * N + 1) p ⟨2 * j.1 + 1, by omega⟩) =
      heatAvg N y t (blockSkew N x + s • skewBasis (2 * N + 1) p ⟨2 * j.1, by omega⟩) := by
    intro p hp1 hp2 s
    rw [← heatAvg_conj N y t (rot90SO N j)
      (blockSkew N x + s • skewBasis (2 * N + 1) p ⟨2 * j.1, by omega⟩)]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      rot90SO_conj_blockSkew N j x]
    congr 1
    rw [skewBasis_swap (2 * N + 1) p ⟨2 * j.1, by omega⟩,
      skewBasis_swap (2 * N + 1) p ⟨2 * j.1 + 1, by omega⟩,
      Matrix.mul_neg, Matrix.neg_mul,
      rot90SO_conj_skewBasis N j p hp1 hp2]
  have hij_lt : i.1 < j.1 := hij
  have heq_10 : (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩)) =
      fun s : ℝ => heatAvg N y t
        (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩) :=
    funext fun s => hrot_i ⟨2 * j.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) s
  have heq_01 : (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩)) =
      fun s : ℝ => heatAvg N y t
        (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩) :=
    funext fun s => hrot_j ⟨2 * i.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) s
  have heq_11 : (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩)) =
      fun s : ℝ => heatAvg N y t
        (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩) :=
    funext fun s => (hrot_i ⟨2 * j.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) s).trans
      (hrot_j ⟨2 * i.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) s)
  -- Compute the (2i, 2j) second derivative via so4Plane_conj and 1D differentiation under haarSO
  have hmain : deriv (deriv (fun s : ℝ => heatAvg N y t
      (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩))) (0 : ℝ) = val := by
    let α := so4Alpha (x i) (x j)
    let β := so4Beta (x i) (x j)
    rcases so4Alpha_beta_deriv2 (x i) (x j) hxi hxij with
      ⟨hα0, hβ0, hα_c2, hβ_c2, hα'0, hβ'0, hα''0, hβ''0⟩
    have hconj_ev : (fun s : ℝ => heatAvg N y t
        (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ => heatSlice N y t (Function.update (Function.update x i (α s)) j (β s))) := by
      filter_upwards [so4Plane_conj N i j hij x hxi hxij] with s hs
      rcases hs with ⟨Q, hQ⟩
      rw [← heatAvg_conj N y t Q, hQ]
      simp only [heatSlice, α, β, so4Alpha, so4Beta, so4Phi, so4Theta]
    have hd_congr : deriv (deriv (fun s : ℝ => heatAvg N y t
        (blockSkew N x + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩))) (0 : ℝ) =
        deriv (deriv (fun s : ℝ => heatSlice N y t (Function.update (Function.update x i (α s)) j (β s)))) (0 : ℝ) := by
      have h1 := hconj_ev.deriv
      exact h1.deriv.eq_of_nhds
    rw [hd_congr]
    -- Choose ε > 0 where α, β are C^2 on ball 0 δ ⊇ closedBall 0 ε
    have hα_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 α s := hα_c2.eventually (by norm_num)
    have hβ_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 β s := hβ_c2.eventually (by norm_num)
    rcases Metric.mem_nhds_iff.mp (hα_ev.and hβ_ev) with ⟨δ, hδ_pos, hδ⟩
    let ε : ℝ := δ / 2
    have hε : 0 < ε := by positivity
    have hcb_sub : Metric.closedBall (0 : ℝ) ε ⊆ Metric.ball (0 : ℝ) δ :=
      Metric.closedBall_subset_ball (by linarith [show ε = δ / 2 from rfl])
    have hα_on : ContDiffOn ℝ 2 α (Metric.ball 0 δ) := fun s hs => (hδ hs).1.contDiffWithinAt
    have hβ_on : ContDiffOn ℝ 2 β (Metric.ball 0 δ) := fun s hs => (hδ hs).2.contDiffWithinAt
    have hα'_on : ContDiffOn ℝ 1 (deriv α) (Metric.ball 0 δ) :=
      hα_on.deriv_of_isOpen Metric.isOpen_ball (by norm_num)
    have hβ'_on : ContDiffOn ℝ 1 (deriv β) (Metric.ball 0 δ) :=
      hβ_on.deriv_of_isOpen Metric.isOpen_ball (by norm_num)
    have hα''_on : ContDiffOn ℝ 0 (deriv (deriv α)) (Metric.ball 0 δ) :=
      hα'_on.deriv_of_isOpen Metric.isOpen_ball (by norm_num)
    have hβ''_on : ContDiffOn ℝ 0 (deriv (deriv β)) (Metric.ball 0 δ) :=
      hβ'_on.deriv_of_isOpen Metric.isOpen_ball (by norm_num)
    have hα_cont : ContinuousOn α (Metric.closedBall 0 ε) := hα_on.continuousOn.mono hcb_sub
    have hβ_cont : ContinuousOn β (Metric.closedBall 0 ε) := hβ_on.continuousOn.mono hcb_sub
    have hα'_cont : ContinuousOn (deriv α) (Metric.closedBall 0 ε) := hα'_on.continuousOn.mono hcb_sub
    have hβ'_cont : ContinuousOn (deriv β) (Metric.closedBall 0 ε) := hβ'_on.continuousOn.mono hcb_sub
    have hα''_cont : ContinuousOn (deriv (deriv α)) (Metric.closedBall 0 ε) := hα''_on.continuousOn.mono hcb_sub
    have hβ''_cont : ContinuousOn (deriv (deriv β)) (Metric.closedBall 0 ε) := hβ''_on.continuousOn.mono hcb_sub
    -- Factor heatKernel along z(s) = update (update x i (α s)) j (β s)
    have hconj_skew := conj_blockSkew_transpose N y
    have hconj_cont := continuous_conj_blockSkew N y
    let cO : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → Fin N → ℝ :=
      fun O => cartanProj N (O.1 * blockSkew N y * O.1.transpose)
    have hcO_cont : ∀ k : Fin N, Continuous (fun O => cO O k) :=
      fun k => continuous_cartanProj_conj N y k
    let F : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
      fun s O => heatKernel N t (blockSkew N (Function.update (Function.update x i (α s)) j (β s)))
        (O.1 * blockSkew N y * O.1.transpose)
    let L1 : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
      fun s O => -((α s - cO O i) / t) * deriv α s - ((β s - cO O j) / t) * deriv β s
    let L1' : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
      fun s O => -((deriv α s) ^ 2 / t + (α s - cO O i) / t * deriv (deriv α) s) -
        ((deriv β s) ^ 2 / t + (β s - cO O j) / t * deriv (deriv β) s)
    let F1 : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
      fun s O => L1 s O * F s O
    let F2 : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
      fun s O => (L1' s O + (L1 s O) ^ 2) * F s O
    have hF_fac : ∀ (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) (s : ℝ),
        F s O =
          ((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) *
            Real.exp (-((∑ k ∈ (Finset.univ.erase j).erase i, (x k - cO O k) ^ 2) +
              perpNormSq N (O.1 * blockSkew N y * O.1.transpose)) / (2 * t))) *
          Real.exp (-((α s - cO O i) ^ 2 + (β s - cO O j) ^ 2) / (2 * t)) := by
      intro O s
      simp only [F, heatKernel, skewNormSq_blockSkew_sub N _ (hconj_skew O), cO]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) _ hi_mem,
        Function.update_self, Function.update_of_ne hne_ij, Function.update_self]
      have herase : (∑ k ∈ (Finset.univ.erase j).erase i,
          (Function.update (Function.update x i (α s)) j (β s) k -
            cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2) =
          ∑ k ∈ (Finset.univ.erase j).erase i,
            (x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 := by
        apply Finset.sum_congr rfl; intro k hk
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        rw [Function.update_of_ne hkj, Function.update_of_ne hki]
      rw [herase]
      symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hS_cont_on : ContinuousOn
        (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F p.1 p.2)
        (Metric.closedBall 0 ε ×ˢ Set.univ) := by
      have hperp_cont : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
          perpNormSq N (O.1 * blockSkew N y * O.1.transpose)) := by
        unfold perpNormSq
        have hcb : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
            blockSkew N (cartanProj N (O.1 * blockSkew N y * O.1.transpose))) := by
          apply continuous_pi; intro p; apply continuous_pi; intro q
          simp only [blockSkew, Matrix.of_apply]
          by_cases h1 : p.1 / 2 < N
          · simp only [h1, ↓reduceDIte]
            split_ifs
            · exact (hcO_cont ⟨p.1 / 2, h1⟩).neg
            · exact hcO_cont ⟨p.1 / 2, h1⟩
            · exact continuous_const
          · simp only [h1, ↓reduceDIte]; exact continuous_const
        exact continuous_skewNormSq.comp (hconj_cont.sub hcb)
      have hK0_cont : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
          (2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) *
            Real.exp (-((∑ k ∈ (Finset.univ.erase j).erase i, (x k - cO O k) ^ 2) +
              perpNormSq N (O.1 * blockSkew N y * O.1.transpose)) / (2 * t))) := by
        refine continuous_const.mul (Real.continuous_exp.comp ?_)
        refine (((continuous_finsetSum _ fun k _ =>
          (continuous_const.sub (hcO_cont k)).pow 2).add hperp_cont).neg).div_const (2 * t)
      have hEq : (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F p.1 p.2) =
          fun p =>
            ((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) *
              Real.exp (-((∑ k ∈ (Finset.univ.erase j).erase i, (x k - cO p.2 k) ^ 2) +
                perpNormSq N (p.2.1 * blockSkew N y * p.2.1.transpose)) / (2 * t))) *
            Real.exp (-((α p.1 - cO p.2 i) ^ 2 + (β p.1 - cO p.2 j) ^ 2) / (2 * t)) :=
        funext fun p => hF_fac p.2 p.1
      rw [hEq]
      refine (hK0_cont.comp continuous_snd).continuousOn.mul (Real.continuous_exp.comp_continuousOn ?_)
      have hαp : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => α p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hα_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      have hβp : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => β p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hβ_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      exact ((((hαp.sub ((hcO_cont i).comp continuous_snd).continuousOn).pow 2).add
        ((hβp.sub ((hcO_cont j).comp continuous_snd).continuousOn).pow 2)).neg).div_const (2 * t)
    have hL1_cont : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => L1 p.1 p.2)
        (Metric.closedBall 0 ε ×ˢ Set.univ) := by
      have hαp : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => α p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hα_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      have hβp : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => β p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hβ_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      have hα'p : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => deriv α p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hα'_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      have hβ'p : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => deriv β p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hβ'_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      exact (((((hαp.sub ((hcO_cont i).comp continuous_snd).continuousOn).div_const t).neg).mul hα'p).sub
        ((((hβp.sub ((hcO_cont j).comp continuous_snd).continuousOn).div_const t)).mul hβ'p))
    have hL1'_cont : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => L1' p.1 p.2)
        (Metric.closedBall 0 ε ×ˢ Set.univ) := by
      have hαp : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => α p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hα_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      have hβp : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => β p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hβ_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      have hα'p : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => deriv α p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hα'_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      have hβ'p : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => deriv β p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hβ'_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      have hα''p : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => deriv (deriv α) p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hα''_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      have hβ''p : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => deriv (deriv β) p.1)
          (Metric.closedBall 0 ε ×ˢ Set.univ) :=
        hβ''_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      exact ((((hα'p.pow 2).div_const t).add
          (((hαp.sub ((hcO_cont i).comp continuous_snd).continuousOn).div_const t).mul hα''p)).neg).sub
        (((hβ'p.pow 2).div_const t).add
          (((hβp.sub ((hcO_cont j).comp continuous_snd).continuousOn).div_const t).mul hβ''p))
    have hF1_cont : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F1 p.1 p.2)
        (Metric.closedBall 0 ε ×ˢ Set.univ) :=
      hL1_cont.mul hS_cont_on
    have hF2_cont : ContinuousOn (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ => F2 p.1 p.2)
        (Metric.closedBall 0 ε ×ˢ Set.univ) :=
      (hL1'_cont.add (hL1_cont.pow 2)).mul hS_cont_on
    have hdF : ∀ O s, s ∈ Metric.ball (0 : ℝ) ε → HasDerivAt (fun r => F r O) (F1 s O) s := by
      intro O s hs
      have hsδ : s ∈ Metric.ball (0 : ℝ) δ := hcb_sub (Metric.ball_subset_closedBall hs)
      have hdα : HasDerivAt α (deriv α s) s :=
        ((hα_on.differentiableOn (by norm_num) s hsδ).differentiableAt
          (Metric.isOpen_ball.mem_nhds hsδ)).hasDerivAt
      have hdβ : HasDerivAt β (deriv β s) s :=
        ((hβ_on.differentiableOn (by norm_num) s hsδ).differentiableAt
          (Metric.isOpen_ball.mem_nhds hsδ)).hasDerivAt
      have heq : (fun r => F r O) = fun r => _ * Real.exp (-((α r - cO O i) ^ 2 + (β r - cO O j) ^ 2) / (2 * t)) :=
        funext (hF_fac O)
      rw [heq]
      have hexp_d : HasDerivAt (fun r => -((α r - cO O i) ^ 2 + (β r - cO O j) ^ 2) / (2 * t)) (L1 s O) s := by
        have h1 := ((hdα.sub_const (cO O i)).pow 2).add ((hdβ.sub_const (cO O j)).pow 2)
        refine (h1.neg.div_const (2 * t)).congr_deriv ?_
        simp only [L1]; field_simp [ht.ne']; ring
      refine (hexp_d.exp.const_mul _).congr_deriv ?_
      simp only [F1, hF_fac O s]; ring
    have hdF1 : ∀ O s, s ∈ Metric.ball (0 : ℝ) ε → HasDerivAt (fun r => F1 r O) (F2 s O) s := by
      intro O s hs
      have hsδ : s ∈ Metric.ball (0 : ℝ) δ := hcb_sub (Metric.ball_subset_closedBall hs)
      have hdα : HasDerivAt α (deriv α s) s :=
        ((hα_on.differentiableOn (by norm_num) s hsδ).differentiableAt
          (Metric.isOpen_ball.mem_nhds hsδ)).hasDerivAt
      have hdβ : HasDerivAt β (deriv β s) s :=
        ((hβ_on.differentiableOn (by norm_num) s hsδ).differentiableAt
          (Metric.isOpen_ball.mem_nhds hsδ)).hasDerivAt
      have hdα' : HasDerivAt (deriv α) (deriv (deriv α) s) s :=
        ((hα'_on.differentiableOn (by norm_num) s hsδ).differentiableAt
          (Metric.isOpen_ball.mem_nhds hsδ)).hasDerivAt
      have hdβ' : HasDerivAt (deriv β) (deriv (deriv β) s) s :=
        ((hβ'_on.differentiableOn (by norm_num) s hsδ).differentiableAt
          (Metric.isOpen_ball.mem_nhds hsδ)).hasDerivAt
      have hdL : HasDerivAt (fun r => L1 r O) (L1' s O) s := by
        have h1 := (((hdα.sub_const (cO O i)).div_const t).neg).mul hdα'
        have h2 := ((hdβ.sub_const (cO O j)).div_const t).mul hdβ'
        refine (h1.sub h2).congr_deriv ?_
        simp only [L1', Pi.neg_apply]; field_simp [ht.ne']; ring
      refine (hdL.mul (hdF O s hs)).congr_deriv ?_
      simp only [F2, F1]; ring
    -- First derivative on ball 0 (ε / 2)
    have hε2 : 0 < ε / 2 := by positivity
    have hg1_ev : deriv (fun r => heatSlice N y t (Function.update (Function.update x i (α r)) j (β r))) =ᶠ[𝓝 (0 : ℝ)]
        (fun s => ∫ O, F1 s O ∂(haarSO (2 * N + 1))) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε2] with s hs
      have hsub : Metric.closedBall s (ε / 2) ⊆ Metric.closedBall 0 ε := by
        intro r hr
        rw [Metric.mem_closedBall] at hr ⊢
        rw [Metric.mem_ball] at hs
        linarith [dist_triangle r s 0]
      have hsub_ball : Metric.ball s (ε / 2) ⊆ Metric.ball 0 ε := by
        intro r hr
        rw [Metric.mem_ball] at hr hs ⊢
        linarith [dist_triangle r s 0]
      have hds := hasDerivAt_integral_haarSO F F1 s (ε / 2) hε2
        (hS_cont_on.mono (Set.prod_mono hsub Set.Subset.rfl))
        (hF1_cont.mono (Set.prod_mono hsub Set.Subset.rfl))
        (fun O r hr => hdF O r (hsub_ball hr))
      exact hds.deriv
    have hg2 : HasDerivAt (fun s => ∫ O, F1 s O ∂(haarSO (2 * N + 1)))
        (∫ O, F2 0 O ∂(haarSO (2 * N + 1))) 0 :=
      hasDerivAt_integral_haarSO F1 F2 0 ε hε hF1_cont hF2_cont (fun O r hr => hdF1 O r hr)
    rw [hg1_ev.deriv.eq_of_nhds, hg2.deriv]
    -- Evaluate F2 0 O
    have hF2_0 : ∀ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        F2 0 O =
          (x i / (x i ^ 2 - x j ^ 2)) *
            (-((x i - cO O i) / t) * heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose)) +
          (x j / (x j ^ 2 - x i ^ 2)) *
            (-((x j - cO O j) / t) * heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose)) := by
      intro O
      simp only [F2, L1', L1, F, α, β, hα0, hβ0, hα'0, hβ'0, hα''0, hβ''0, Function.update_eq_self]
      ring
    simp_rw [hF2_0]
    have hint_k : ∀ k : Fin N,
        Integrable (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
          -((x k - cO O k) / t) *
            heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose)) (haarSO (2 * N + 1)) := by
      intro k
      have hc : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
          -((x k - cO O k) / t) *
            heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose)) :=
        (((continuous_const.sub (hcO_cont k)).div_const t).neg).mul
          (continuous_heatKernel_comp N t continuous_const hconj_cont)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add ((hint_k i).const_mul _) ((hint_k j).const_mul _),
      integral_const_mul, integral_const_mul,
      ← (hasDerivAt_heatSlice_coord N y t ht x i).deriv,
      ← (hasDerivAt_heatSlice_coord N y t ht x j).deriv]
  refine ⟨hmain, ?_, ?_, ?_⟩
  · rw [heq_10, hmain]
  · rw [heq_01, hmain]
  · rw [heq_11, hmain]

/-- Logarithmic coordinate partial derivative of `weylDelta` at a regular point `x`. -/
private lemma hasDerivAt_weylDelta_coord (N : ℕ) (x : Fin N → ℝ) (k : Fin N)
    (hx0 : ∀ i, x i ≠ 0) (hx2 : ∀ i j, i ≠ j → x i ^ 2 ≠ x j ^ 2) :
    HasDerivAt (fun u : ℝ => weylDelta N (Function.update x k u))
      (weylDelta N x * (1 / x k + ∑ j ∈ Finset.univ.erase k, 2 * x k / (x k ^ 2 - x j ^ 2)))
      (x k) := by
  -- Express weylDelta N (update x k u) = C * u * ∏_{j ≠ k} (if k < j then x_j^2 - u^2 else u^2 - x_j^2)
  let g : Fin N → ℝ → ℝ := fun j u =>
    if k < j then x j ^ 2 - u ^ 2 else u ^ 2 - x j ^ 2
  let g' : Fin N → ℝ := fun j =>
    if k < j then -(2 * x k) else 2 * x k
  let C1 : ℝ := ∏ i ∈ Finset.univ.erase k, x i
  let C2 : ℝ := ∏ i ∈ Finset.univ.erase k,
    ∏ j ∈ (Finset.univ.filter (fun j : Fin N => i < j)).erase k, (x j ^ 2 - x i ^ 2)
  have hfac : ∀ u : ℝ,
      weylDelta N (Function.update x k u) =
        (C1 * C2) * (u * ∏ j ∈ Finset.univ.erase k, g j u) := by
    intro u
    unfold weylDelta vandermondeProd
    have hprod1 : (∏ i : Fin N, Function.update x k u i) = u * C1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      congr 1
      apply Finset.prod_congr rfl; intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hprod2 :
        (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (Function.update x k u j ^ 2 - Function.update x k u i ^ 2)) =
        C2 * ∏ j ∈ Finset.univ.erase k, g j u := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      -- First factor: i = k, j > k
      have hk_row : (∏ j ∈ Finset.univ.filter (fun j : Fin N => k < j),
          (Function.update x k u j ^ 2 - Function.update x k u k ^ 2)) =
          ∏ j ∈ (Finset.univ.erase k).filter (fun j : Fin N => k < j), g j u := by
        have hset : Finset.univ.filter (fun j : Fin N => k < j) =
            (Finset.univ.erase k).filter (fun j : Fin N => k < j) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, and_true, true_and]
          exact ⟨fun h => ⟨ne_of_gt h, h⟩, fun h => h.2⟩
        rw [hset]
        apply Finset.prod_congr rfl; intro j hj
        have hkj := (Finset.mem_filter.mp hj).2
        have hjk : j ≠ k := ne_of_gt hkj
        rw [Function.update_of_ne hjk, Function.update_self]
        simp [g, hkj]
      -- Remaining rows: i ≠ k, split off j = k when i < k
      have hother_rows :
          (∏ i ∈ Finset.univ.erase k,
            ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
              (Function.update x k u j ^ 2 - Function.update x k u i ^ 2)) =
          C2 * ∏ i ∈ (Finset.univ.erase k).filter (fun i : Fin N => ¬(k < i)), g i u := by
        have hrow : ∀ i ∈ Finset.univ.erase k,
            (∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
              (Function.update x k u j ^ 2 - Function.update x k u i ^ 2)) =
            (∏ j ∈ (Finset.univ.filter (fun j : Fin N => i < j)).erase k, (x j ^ 2 - x i ^ 2)) *
              (if ¬(k < i) then g i u else 1) := by
          intro i hi
          have hik : i ≠ k := Finset.ne_of_mem_erase hi
          by_cases hki : k < i
          · simp only [hki, not_true_eq_false, ↓reduceIte, mul_one]
            have hnotmem : k ∉ Finset.univ.filter (fun j : Fin N => i < j) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact not_lt.mpr hki.le
            rw [Finset.erase_eq_of_notMem hnotmem]
            apply Finset.prod_congr rfl; intro j hj
            have hjk : j ≠ k := ne_of_gt (lt_trans hki (Finset.mem_filter.mp hj).2)
            rw [Function.update_of_ne hjk, Function.update_of_ne hik]
          · have hlt : i < k := lt_of_le_of_ne (not_lt.mp hki) hik
            have hmem : k ∈ Finset.univ.filter (fun j : Fin N => i < j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
            rw [← Finset.mul_prod_erase _ _ hmem, Function.update_self, Function.update_of_ne hik]
            simp only [hki, not_false_eq_true, ↓reduceIte, g]
            rw [mul_comm]
            congr 1
            apply Finset.prod_congr rfl; intro j hj
            have hjk : j ≠ k := Finset.ne_of_mem_erase hj
            simp only [Function.update_of_ne hjk]
        rw [Finset.prod_congr rfl hrow, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      rw [hk_row, hother_rows]
      have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase k) (fun j => k < j)
        (fun j => g j u)
      linarith [hsplit.symm ▸ (by ring :
        (∏ j ∈ (Finset.univ.erase k).filter (fun j : Fin N => k < j), g j u) *
        (C2 * ∏ i ∈ (Finset.univ.erase k).filter (fun i : Fin N => ¬(k < i)), g i u) =
        C2 * ((∏ j ∈ (Finset.univ.erase k).filter (fun j : Fin N => k < j), g j u) *
          ∏ i ∈ (Finset.univ.erase k).filter (fun i : Fin N => ¬(k < i)), g i u))]
    rw [hprod1, hprod2]; ring
  have hweyl_eq : weylDelta N x = (C1 * C2) * (x k * ∏ j ∈ Finset.univ.erase k, g j (x k)) := by
    have := hfac (x k); rwa [Function.update_eq_self] at this
  have hfun : (fun u => weylDelta N (Function.update x k u)) =
      fun u => (C1 * C2) * (u * ∏ j ∈ Finset.univ.erase k, g j u) := funext hfac
  rw [hfun]
  have hdg : ∀ j ∈ Finset.univ.erase k, HasDerivAt (g j) (g' j) (x k) := by
    intro j _
    unfold g g'
    split_ifs
    · have := ((hasDerivAt_const (x k) (x j ^ 2)).sub (hasDerivAt_pow 2 (x k)))
      refine this.congr_deriv ?_; ring
    · have := ((hasDerivAt_pow 2 (x k)).sub_const (x j ^ 2))
      refine this.congr_deriv ?_; ring
  have hprod_d := HasDerivAt.fun_finsetProd (u := Finset.univ.erase k) (f := g) (f' := g')
    (x := x k) hdg
  have hmain := ((hasDerivAt_id (x k)).mul hprod_d).const_mul (C1 * C2)
  refine hmain.congr_deriv ?_
  rw [hweyl_eq]
  have hne_g : ∀ j ∈ Finset.univ.erase k, g j (x k) ≠ 0 := by
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    unfold g; split_ifs
    · exact sub_ne_zero.mpr (hx2 j k hjk)
    · exact sub_ne_zero.mpr (hx2 k j hjk.symm)
  have hsum_eq :
      (∑ j ∈ Finset.univ.erase k,
        (∏ i ∈ (Finset.univ.erase k).erase j, g i (x k)) • g' j) =
      (∏ j ∈ Finset.univ.erase k, g j (x k)) *
        ∑ j ∈ Finset.univ.erase k, 2 * x k / (x k ^ 2 - x j ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    rw [← Finset.mul_prod_erase (Finset.univ.erase k) (fun i => g i (x k)) hj, smul_eq_mul]
    have hgj : g j (x k) ≠ 0 := hne_g j hj
    have hrat : g' j = g j (x k) * (2 * x k / (x k ^ 2 - x j ^ 2)) := by
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      have hne : x k ^ 2 - x j ^ 2 ≠ 0 := sub_ne_zero.mpr (hx2 k j hjk.symm)
      unfold g g'; split_ifs
      · field_simp [hne]; ring
      · field_simp [hne]
    rw [hrat]; ring
  rw [hsum_eq]
  have hxk : x k ≠ 0 := hx0 k
  simp only [id_eq]
  field_simp [hxk]

/-- Weyl-weighted heat solution `u(t, x) = Δ_W(x) * heatAvg N y t (blockSkew N x)`. -/
private noncomputable def heatU (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (x : Fin N → ℝ) : ℝ :=
  weylDelta N x * heatSlice N y t x

/-- Regular points `U_reg = {x | ∀ i, x_i ≠ 0 ∧ ∀ i ≠ j, x_i^2 ≠ x_j^2}` are dense in `ℝ^N`. -/
private lemma dense_regular_points (N : ℕ) :
    Dense {x : Fin N → ℝ | (∀ i, x i ≠ 0) ∧ (∀ i j, i ≠ j → x i ^ 2 ≠ x j ^ 2)} := by
  rw [Metric.dense_iff]
  intro x ε hε
  -- Along the ray s ↦ x + s • c with c_i = i + 1, only finitely many s hit a root hyperplane.
  let c : Fin N → ℝ := fun i => (i.1 + 1 : ℝ)
  have hc_pos : ∀ i : Fin N, 0 < c i := fun i => by simp only [c]; positivity
  have hc_inj : Function.Injective c := fun i j h => by
    have : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := h
    have : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective this)
  let bad1 : Finset ℝ := Finset.univ.image (fun i : Fin N => -(x i / c i))
  let bad2 : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image
    (fun ij : Fin N × Fin N => if ij.1 = ij.2 then 0 else -(x ij.1 - x ij.2) / (c ij.1 - c ij.2))
  let bad3 : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image
    (fun ij : Fin N × Fin N => -(x ij.1 + x ij.2) / (c ij.1 + c ij.2))
  let bad : Finset ℝ := bad1 ∪ bad2 ∪ bad3
  let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
  have hne : ((Set.Ioo (0 : ℝ) δ) \ (bad : Set ℝ)).Nonempty :=
    (hinf.sdiff bad.finite_toSet).nonempty
  rcases hne with ⟨s, hs_ioo, hs_nbad⟩
  have hs_pos : 0 < s := hs_ioo.1
  have hs_lt : s < δ := hs_ioo.2
  let x' : Fin N → ℝ := fun i => x i + s * c i
  refine ⟨x', ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    have hdiff : x' i - x i = s * c i := by simp [x']
    rw [hdiff, abs_of_pos (mul_pos hs_pos (hc_pos i))]
    have hci_le : c i ≤ (N : ℝ) + 1 := by
      simp only [c]; have := i.2; exact_mod_cast (show i.1 + 1 ≤ N + 1 by omega)
    calc
      s * c i ≤ s * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hci_le hs_pos.le
      _ < δ * ((N : ℝ) + 1) := mul_lt_mul_of_pos_right hs_lt (by positivity)
      _ = ε / 2 := by simp only [δ]; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
      _ < ε := by linarith
  · refine ⟨?_, ?_⟩
    · intro i h0
      apply hs_nbad
      apply Finset.mem_coe.mpr
      apply Finset.mem_union_left; apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      have hci : c i ≠ 0 := (hc_pos i).ne'
      simp only [x'] at h0
      field_simp [hci]; linarith
    · intro i j hij hsq
      have hdiff_or : x' i - x' j = 0 ∨ x' i + x' j = 0 := by
        have hfac : (x' i - x' j) * (x' i + x' j) = 0 := by nlinarith
        exact mul_eq_zero.mp hfac
      rcases hdiff_or with hsub | hadd
      · apply hs_nbad
        apply Finset.mem_coe.mpr
        apply Finset.mem_union_left; apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, ?_⟩
        simp only [hij, ↓reduceIte]
        have hcne : c i - c j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hc_inj h))
        simp only [x'] at hsub
        field_simp [hcne]; linarith
      · apply hs_nbad
        apply Finset.mem_coe.mpr
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, ?_⟩
        have hcpos : c i + c j ≠ 0 := by linarith [hc_pos i, hc_pos j]
        simp only [x'] at hadd
        field_simp [hcpos]; linarith

private lemma continuous_weylDelta (N : ℕ) : Continuous (weylDelta N) := by
  unfold weylDelta vandermondeProd
  exact (continuous_finsetProd _ fun i _ => continuous_apply i).mul
    (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      ((continuous_apply j).pow 2).sub ((continuous_apply i).pow 2))

private lemma heatU_coord_deriv2_eq (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t)
    (z : Fin N → ℝ) (k : Fin N) :
    deriv (deriv (fun u => heatU N y t (Function.update z k u))) (z k) =
      deriv (deriv (fun u => weylDelta N (Function.update z k u))) (z k) * heatSlice N y t z +
      2 * deriv (fun u => weylDelta N (Function.update z k u)) (z k) *
        deriv (fun u => heatSlice N y t (Function.update z k u)) (z k) +
      weylDelta N z * deriv (deriv (fun u => heatSlice N y t (Function.update z k u))) (z k) := by
  let w : ℝ → ℝ := fun u => weylDelta N (Function.update z k u)
  let f : ℝ → ℝ := fun u => heatSlice N y t (Function.update z k u)
  have hw_c2 : ContDiff ℝ 2 w := by
    have hfinprod : ∀ (s : Finset (Fin N)) (g : Fin N → ℝ → ℝ),
        (∀ i ∈ s, ContDiff ℝ 2 (g i)) → ContDiff ℝ 2 (fun u => ∏ i ∈ s, g i u) := by
      intro s g hg
      induction s using Finset.cons_induction with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | cons a s ha ih =>
        simp_rw [Finset.prod_cons]
        exact (hg a (Finset.mem_cons_self a s)).mul
          (ih fun i hi => hg i (Finset.mem_cons_of_mem hi))
    have hup_c2 : ∀ i : Fin N, ContDiff ℝ 2 (fun u : ℝ => Function.update z k u i) := fun i => by
      by_cases hik : i = k
      · subst hik; simp [Function.update_self]; exact contDiff_id
      · simp [Function.update_of_ne hik]; exact contDiff_const
    exact (hfinprod Finset.univ (fun i u => Function.update z k u i) fun i _ => hup_c2 i).mul
      (hfinprod Finset.univ (fun i u => ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (Function.update z k u j ^ 2 - Function.update z k u i ^ 2))
        fun i _ => hfinprod (Finset.univ.filter (fun j : Fin N => i < j))
          (fun j u => Function.update z k u j ^ 2 - Function.update z k u i ^ 2)
          fun j _ => ((hup_c2 j).pow 2).sub ((hup_c2 i).pow 2))
  have hf_d : ∀ u : ℝ, HasDerivAt f (deriv f u) u := fun u => by
    have h1 := hasDerivAt_heatSlice_coord N y t ht (Function.update z k u) k
    have h2 : (fun v => heatSlice N y t (Function.update (Function.update z k u) k v)) = f := by
      funext v; simp [f, Function.update_idem]
    rw [h2, Function.update_self] at h1
    exact h1.deriv ▸ h1
  have hw_d : ∀ u : ℝ, HasDerivAt w (deriv w u) u := fun u =>
    (hw_c2.differentiable (by norm_num) u).hasDerivAt
  have h1_eq : deriv (fun u => heatU N y t (Function.update z k u)) =
      fun u => deriv w u * f u + w u * deriv f u := by
    funext u; exact ((hw_d u).mul (hf_d u)).deriv
  have hw'_d : HasDerivAt (deriv w) (deriv (deriv w) (z k)) (z k) :=
    ((hw_c2.contDiffOn.deriv_of_isOpen (m := 1) isOpen_univ (by norm_num)).differentiableOn
      (by norm_num) (z k) (Set.mem_univ _)).differentiableAt
        (isOpen_univ.mem_nhds (Set.mem_univ _)) |>.hasDerivAt
  have hf'_d : HasDerivAt (deriv f) (deriv (deriv f) (z k)) (z k) := by
    have h2 := hasDerivAt_heatSlice_coord2 N y t ht z k; exact h2.deriv ▸ h2
  have h2 := (hw'_d.mul (hf_d (z k))).add ((hw_d (z k)).mul hf'_d)
  rw [h1_eq]
  change deriv (deriv w * f + w * deriv f) (z k) = _
  rw [h2.deriv]
  have hw0 : w (z k) = weylDelta N z := by simp [w, Function.update_eq_self]
  have hf0 : f (z k) = heatSlice N y t z := by simp [f, Function.update_eq_self]
  rw [hw0, hf0]; ring

private lemma continuous_deriv_t_heatU (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t) :
    Continuous (fun z : Fin N → ℝ => deriv (fun r => heatU N y r z) t) := by
  have heq : (fun z : Fin N → ℝ => deriv (fun r => heatU N y r z) t) =
      fun z => weylDelta N z *
        ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
          (skewNormSq (blockSkew N z - O.1 * blockSkew N y * O.1.transpose) / (2 * t ^ 2) -
            (dimSO N : ℝ) / (2 * t)) *
            heatKernel N t (blockSkew N z) (O.1 * blockSkew N y * O.1.transpose)
          ∂(haarSO (2 * N + 1)) := by
    funext z
    exact ((hasDerivAt_heatAvg_t N y t ht (blockSkew N z)).const_mul (weylDelta N z)).deriv
  rw [heq]
  have hK : Continuous (fun p : (Fin N → ℝ) × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      heatKernel N t (blockSkew N p.1) (p.2.1 * blockSkew N y * p.2.1.transpose)) :=
    continuous_heatKernel_comp N t
      ((continuous_blockSkew N).comp continuous_fst)
      ((continuous_conj_blockSkew N y).comp continuous_snd)
  have hS : Continuous (fun p : (Fin N → ℝ) × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      skewNormSq (blockSkew N p.1 - p.2.1 * blockSkew N y * p.2.1.transpose)) :=
    continuous_skewNormSq.comp
      (((continuous_blockSkew N).comp continuous_fst).sub
        ((continuous_conj_blockSkew N y).comp continuous_snd))
  exact (continuous_weylDelta N).mul
    (continuous_integral_haarSO _ (((hS.div_const (2 * t ^ 2)).sub continuous_const).mul hK))

private lemma continuous_heatU_coord_deriv2 (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t) (k : Fin N) :
    Continuous (fun z : Fin N → ℝ =>
      deriv (deriv (fun u => heatU N y t (Function.update z k u))) (z k)) := by
  have hK : Continuous (fun p : (Fin N → ℝ) × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      heatKernel N t (blockSkew N p.1) (p.2.1 * blockSkew N y * p.2.1.transpose)) :=
    continuous_heatKernel_comp N t
      ((continuous_blockSkew N).comp continuous_fst)
      ((continuous_conj_blockSkew N y).comp continuous_snd)
  have hf_cont : Continuous (heatSlice N y t) := continuous_integral_haarSO _ hK
  have hdk_eq : (fun z : Fin N → ℝ =>
      deriv (deriv (fun u => heatU N y t (Function.update z k u))) (z k)) =
      fun z =>
        deriv (deriv (fun u => weylDelta N (Function.update z k u))) (z k) * heatSlice N y t z +
        2 * deriv (fun u => weylDelta N (Function.update z k u)) (z k) *
          deriv (fun u => heatSlice N y t (Function.update z k u)) (z k) +
        weylDelta N z * deriv (deriv (fun u => heatSlice N y t (Function.update z k u))) (z k) :=
    funext fun z => heatU_coord_deriv2_eq N y t ht z k
  rw [hdk_eq]
  have hdw_cont : Continuous (fun z : Fin N → ℝ =>
      deriv (fun u => weylDelta N (Function.update z k u)) (z k)) := by
    have h1 : (fun z : Fin N → ℝ => deriv (fun u => weylDelta N (Function.update z k u)) (z k)) =
        fun z => ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (((2 * (σ k).1 + 1 : ℕ) : ℝ) * z k ^ (2 * (σ k).1) *
              ∏ i ∈ Finset.univ.erase k, z i ^ (2 * (σ i).1 + 1)) := by
      funext z
      have hfun : (fun u : ℝ => weylDelta N (Function.update z k u)) =
          fun u => ∑ σ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (u ^ (2 * (σ k).1 + 1) *
                ∏ i ∈ Finset.univ.erase k, z i ^ (2 * (σ i).1 + 1)) := by
        funext u
        rw [weylDelta_eq_det, ← Matrix.det_transpose, Matrix.det_apply']
        apply Finset.sum_congr rfl; intro σ _
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
        congr 1
        apply Finset.prod_congr rfl; intro i hi
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hfun]
      exact (HasDerivAt.fun_sum (u := Finset.univ)
        (fun σ _ => by
          simpa using ((hasDerivAt_pow (2 * (σ k).1 + 1) (z k)).mul_const
            (∏ i ∈ Finset.univ.erase k, z i ^ (2 * (σ i).1 + 1))).const_mul
              ((Equiv.Perm.sign σ : ℤ) : ℝ))).deriv
    rw [h1]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul ((continuous_const.mul ((continuous_apply k).pow _)).mul
        (continuous_finsetProd _ fun i _ => (continuous_apply i).pow _))
  have hd2w_cont : Continuous (fun z : Fin N → ℝ =>
      deriv (deriv (fun u => weylDelta N (Function.update z k u))) (z k)) := by
    have h1 : (fun z : Fin N → ℝ =>
        deriv (deriv (fun u => weylDelta N (Function.update z k u))) (z k)) =
        fun z => ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (((2 * (σ k).1 + 1 : ℕ) : ℝ) * ((2 * (σ k).1 : ℕ) : ℝ) *
              z k ^ (2 * (σ k).1 - 1) *
              ∏ i ∈ Finset.univ.erase k, z i ^ (2 * (σ i).1 + 1)) := by
      funext z
      have hfun : (fun u : ℝ => weylDelta N (Function.update z k u)) =
          fun u => ∑ σ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (u ^ (2 * (σ k).1 + 1) *
                ∏ i ∈ Finset.univ.erase k, z i ^ (2 * (σ i).1 + 1)) := by
        funext u
        rw [weylDelta_eq_det, ← Matrix.det_transpose, Matrix.det_apply']
        apply Finset.sum_congr rfl; intro σ _
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
        congr 1
        apply Finset.prod_congr rfl; intro i hi
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hd1 : deriv (fun u => weylDelta N (Function.update z k u)) =
          fun s => ∑ σ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (((2 * (σ k).1 + 1 : ℕ) : ℝ) * s ^ (2 * (σ k).1) *
                ∏ i ∈ Finset.univ.erase k, z i ^ (2 * (σ i).1 + 1)) := by
        funext s; rw [hfun]
        exact (HasDerivAt.fun_sum (u := Finset.univ)
          (fun σ _ => by
            simpa using ((hasDerivAt_pow (2 * (σ k).1 + 1) s).mul_const
              (∏ i ∈ Finset.univ.erase k, z i ^ (2 * (σ i).1 + 1))).const_mul
                ((Equiv.Perm.sign σ : ℤ) : ℝ))).deriv
      rw [hd1]
      exact (HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun σ (s : ℝ) => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (((2 * (σ k).1 + 1 : ℕ) : ℝ) * s ^ (2 * (σ k).1) *
            ∏ i ∈ Finset.univ.erase k, z i ^ (2 * (σ i).1 + 1)))
        (A' := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (((2 * (σ k).1 + 1 : ℕ) : ℝ) * ((2 * (σ k).1 : ℕ) : ℝ) *
            z k ^ (2 * (σ k).1 - 1) *
            ∏ i ∈ Finset.univ.erase k, z i ^ (2 * (σ i).1 + 1)))
        (fun σ _ => by
          have hp := ((hasDerivAt_pow (2 * (σ k).1) (z k)).const_mul
            ((2 * (σ k).1 + 1 : ℕ) : ℝ)).mul_const
              (∏ i ∈ Finset.univ.erase k, z i ^ (2 * (σ i).1 + 1))
          refine (hp.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr_deriv ?_
          ring)).deriv
    rw [h1]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (((continuous_const.mul continuous_const).mul ((continuous_apply k).pow _)).mul
        (continuous_finsetProd _ fun i _ => (continuous_apply i).pow _))
  have hcOk_cont := continuous_cartanProj_conj N y k
  have hdf_cont : Continuous (fun z : Fin N → ℝ =>
      deriv (fun u => heatSlice N y t (Function.update z k u)) (z k)) := by
    have heq : (fun z : Fin N → ℝ =>
        deriv (fun u => heatSlice N y t (Function.update z k u)) (z k)) =
        fun z => ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
          -((z k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) / t) *
            heatKernel N t (blockSkew N z) (O.1 * blockSkew N y * O.1.transpose)
            ∂(haarSO (2 * N + 1)) :=
      funext fun z => (hasDerivAt_heatSlice_coord N y t ht z k).deriv
    rw [heq]
    exact continuous_integral_haarSO _
      ((((((continuous_apply k).comp continuous_fst).sub
        (hcOk_cont.comp continuous_snd)).div_const t).neg).mul hK)
  have hd2f_cont : Continuous (fun z : Fin N → ℝ =>
      deriv (deriv (fun u => heatSlice N y t (Function.update z k u))) (z k)) := by
    have heq : (fun z : Fin N → ℝ =>
        deriv (deriv (fun u => heatSlice N y t (Function.update z k u))) (z k)) =
        fun z => ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
          (((z k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 / t ^ 2 - 1 / t)) *
            heatKernel N t (blockSkew N z) (O.1 * blockSkew N y * O.1.transpose)
            ∂(haarSO (2 * N + 1)) :=
      funext fun z => (hasDerivAt_heatSlice_coord2 N y t ht z k).deriv
    rw [heq]
    exact continuous_integral_haarSO _
      (((((((continuous_apply k).comp continuous_fst).sub
        (hcOk_cont.comp continuous_snd)).pow 2).div_const (t ^ 2)).sub continuous_const).mul hK)
  exact ((hd2w_cont.mul hf_cont).add ((continuous_const.mul hdw_cont).mul hdf_cont)).add
    ((continuous_weylDelta N).mul hd2f_cont)

private lemma continuous_laplacian_heatU (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t) :
    Continuous (fun z : Fin N → ℝ =>
      (1 / 2 : ℝ) * ∑ k : Fin N,
        deriv (deriv (fun u => heatU N y t (Function.update z k u))) (z k)) :=
  continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_heatU_coord_deriv2 N y t ht k)

/-- **Main Result of Part 2C.2:** The Weyl-weighted orbital heat function
`u(t, x) = Δ_W(x) * heatAvg N y t (blockSkew N x)` satisfies the Euclidean heat equation
`∂_t u(t, x) = (1/2) Δ_{ℝ^N} u(t, x)` for ALL `t > 0` and ALL `x : Fin N → ℝ`. -/
private lemma heatU_heat_equation (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) :
    deriv (fun r => heatU N y r x) t =
      (1 / 2 : ℝ) * ∑ k : Fin N,
        deriv (deriv (fun u => heatU N y t (Function.update x k u))) (x k) := by
  have hreg : ∀ z : Fin N → ℝ, (∀ i, z i ≠ 0) → (∀ i j, i ≠ j → z i ^ 2 ≠ z j ^ 2) →
      deriv (fun r => heatU N y r z) t =
        (1 / 2 : ℝ) * ∑ k : Fin N,
          deriv (deriv (fun u => heatU N y t (Function.update z k u))) (z k) := by
    intro z hz0 hz2
    have hlhs : deriv (fun r => heatU N y r z) t =
        weylDelta N z * deriv (fun r => heatAvg N y r (blockSkew N z)) t := by
      unfold heatU heatSlice
      have hd := (hasDerivAt_heatAvg_t N y t ht (blockSkew N z)).const_mul (weylDelta N z)
      rw [hd.deriv, (hasDerivAt_heatAvg_t N y t ht (blockSkew N z)).deriv]
    rw [hlhs, heatAvg_so_heat_eq N y t ht (blockSkew_transpose N z)]
    rw [sum_pairsLT_split]
    have hcart : (∑ i : Fin N,
        deriv (deriv (fun s : ℝ => heatAvg N y t
          (blockSkew N z + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩))) (0 : ℝ)) =
        ∑ i : Fin N, deriv (deriv (fun u => heatSlice N y t (Function.update z i u))) (z i) :=
      Finset.sum_congr rfl fun i _ => heatAvg_dir2_cartan N y t z i
    have haxis : (∑ i : Fin N,
        (deriv (deriv (fun s : ℝ => heatAvg N y t
          (blockSkew N z + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * N, by omega⟩))) (0 : ℝ) +
         deriv (deriv (fun s : ℝ => heatAvg N y t
          (blockSkew N z + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * N, by omega⟩))) (0 : ℝ))) =
        ∑ i : Fin N, (2 / z i) * deriv (fun u => heatSlice N y t (Function.update z i u)) (z i) := by
      apply Finset.sum_congr rfl; intro i _
      have ha := heatAvg_dir2_axis N y t ht z i (hz0 i)
      rw [ha.1, ha.2]; ring
    have hplane :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (deriv (deriv (fun s : ℝ => heatAvg N y t
            (blockSkew N z + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩))) (0 : ℝ) +
           deriv (deriv (fun s : ℝ => heatAvg N y t
            (blockSkew N z + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩))) (0 : ℝ) +
           deriv (deriv (fun s : ℝ => heatAvg N y t
            (blockSkew N z + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩))) (0 : ℝ) +
           deriv (deriv (fun s : ℝ => heatAvg N y t
            (blockSkew N z + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩))) (0 : ℝ))) =
        ∑ k : Fin N, (∑ j ∈ Finset.univ.erase k, 4 * z k / (z k ^ 2 - z j ^ 2)) *
          deriv (fun u => heatSlice N y t (Function.update z k u)) (z k) := by
      let df : Fin N → ℝ := fun k => deriv (fun u => heatSlice N y t (Function.update z k u)) (z k)
      have hstep :
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            (deriv (deriv (fun s : ℝ => heatAvg N y t
              (blockSkew N z + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩))) (0 : ℝ) +
             deriv (deriv (fun s : ℝ => heatAvg N y t
              (blockSkew N z + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩))) (0 : ℝ) +
             deriv (deriv (fun s : ℝ => heatAvg N y t
              (blockSkew N z + s • skewBasis (2 * N + 1) ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩))) (0 : ℝ) +
             deriv (deriv (fun s : ℝ => heatAvg N y t
              (blockSkew N z + s • skewBasis (2 * N + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩))) (0 : ℝ))) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            ((4 * z i / (z i ^ 2 - z j ^ 2)) * df i + (4 * z j / (z j ^ 2 - z i ^ 2)) * df j) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j hj
        have hij : i < j := (Finset.mem_filter.mp hj).2
        have hp := heatAvg_dir2_plane N y t ht z hij (hz0 i) (hz2 i j (ne_of_lt hij))
        rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]; simp only [df]; ring
      rw [hstep]
      have hsplit2 :
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            ((4 * z i / (z i ^ 2 - z j ^ 2)) * df i + (4 * z j / (z j ^ 2 - z i ^ 2)) * df j)) =
          (∑ i : Fin N, ∑ j : Fin N, if i < j then (4 * z i / (z i ^ 2 - z j ^ 2)) * df i else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if i < j then (4 * z j / (z j ^ 2 - z i ^ 2)) * df j else 0) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_filter]
      rw [hsplit2]
      have hswap : (∑ i : Fin N, ∑ j : Fin N, if i < j then (4 * z j / (z j ^ 2 - z i ^ 2)) * df j else 0) =
          ∑ k : Fin N, ∑ j : Fin N, if j < k then (4 * z k / (z k ^ 2 - z j ^ 2)) * df k else 0 := by
        rw [Finset.sum_comm]
      rw [hswap, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.erase k))]
      · apply Finset.sum_congr rfl; intro j hj
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        rcases lt_or_gt_of_ne hjk with h | h
        · simp only [h, not_lt.mpr h.le, ↓reduceIte, zero_add, df]
        · simp only [h, not_lt.mpr h.le, ↓reduceIte, add_zero, df]
      · intro j _ hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hj
        subst hj; simp
    rw [hcart, haxis, hplane]
    simp_rw [heatU_coord_deriv2_eq N y t ht z, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, laplacian_weylDelta_eq_zero N z, zero_mul, zero_add]
    have hmid : (∑ k : Fin N,
        2 * deriv (fun u => weylDelta N (Function.update z k u)) (z k) *
          deriv (fun u => heatSlice N y t (Function.update z k u)) (z k)) =
        weylDelta N z *
          ((∑ i : Fin N, (2 / z i) * deriv (fun u => heatSlice N y t (Function.update z i u)) (z i)) +
           ∑ k : Fin N, (∑ j ∈ Finset.univ.erase k, 4 * z k / (z k ^ 2 - z j ^ 2)) *
             deriv (fun u => heatSlice N y t (Function.update z k u)) (z k)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [(hasDerivAt_weylDelta_coord N z k hz0 hz2).deriv]
      have h4 : (∑ j ∈ Finset.univ.erase k, 4 * z k / (z k ^ 2 - z j ^ 2)) =
          2 * ∑ j ∈ Finset.univ.erase k, 2 * z k / (z k ^ 2 - z j ^ 2) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [h4]; ring
    rw [hmid, ← Finset.mul_sum]; ring
  have hcl : closure {z : Fin N → ℝ | (∀ i, z i ≠ 0) ∧ (∀ i j, i ≠ j → z i ^ 2 ≠ z j ^ 2)} ⊆
      {z : Fin N → ℝ | deriv (fun r => heatU N y r z) t =
        (1 / 2 : ℝ) * ∑ k : Fin N,
          deriv (deriv (fun u => heatU N y t (Function.update z k u))) (z k)} :=
    closure_minimal (fun z hz => hreg z hz.1 hz.2)
      (isClosed_eq (continuous_deriv_t_heatU N y t ht) (continuous_laplacian_heatU N y t ht))
  exact hcl (dense_regular_points N x)

end Part2C2HeatEquation

/-! ## Part 2D: Heat-Kernel Fourier Constancy, `t → +∞` & `t → 0⁺` Limits, and `part2_orbital_integral` -/

section Part2DOrbitalIntegral

attribute [local instance] haarSO_isProbabilityMeasure haarSO_isMulLeftInvariant

/-- The `SO(2N+1)` orbital integral `Φ_N(ξ, y) = ∫_{SO(2N+1)} exp(i ⟨O B_ξ Oᵀ, B_y⟩) dO`. -/
private noncomputable def orbitalPhi (N : ℕ) (ξ y : Fin N → ℝ) : ℂ :=
  ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
    Complex.exp (Complex.I *
      (skewInner (O.1 * blockSkew N ξ * O.1.transpose) (blockSkew N y) : ℂ))
    ∂(haarSO (2 * N + 1))

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
          (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))
      (le_trans (hf a (Finset.mem_cons_self a s)) (hfg a (Finset.mem_cons_self a s)))

private lemma haarSO_isMulRightInvariant (d : ℕ) : (haarSO d).IsMulRightInvariant := by
  have _ : (haarSO d).IsHaarMeasure := by unfold haarSO; infer_instance
  refine ⟨fun g => ?_⟩
  let μ' := (haarSO d).map (· * g)
  have hcr : Continuous (fun x : Matrix.specialOrthogonalGroup (Fin d) ℝ => x * g) :=
    continuous_id.mul continuous_const
  have hprob : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply hcr.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : μ'.IsMulLeftInvariant := ⟨fun h => by
    have hcl : Continuous (fun x : Matrix.specialOrthogonalGroup (Fin d) ℝ => h * x) :=
      continuous_const.mul continuous_id
    simp only [μ']
    rw [Measure.map_map hcl.measurable hcr.measurable]
    have hcomm : (h * ·) ∘ (· * g) = (· * g) ∘ (h * ·) := funext fun x => (mul_assoc h x g).symm
    rw [hcomm, ← Measure.map_map hcr.measurable hcl.measurable,
      MeasureTheory.map_mul_left_eq_self (haarSO d) h]⟩
  have hopen : μ'.IsOpenPosMeasure := ⟨fun U hU hne => by
    simp only [μ']
    rw [Measure.map_apply hcr.measurable hU.measurableSet]
    exact ne_of_gt ((hU.preimage hcr).measure_pos (haarSO d)
      (by rcases hne with ⟨x, hx⟩; exact ⟨x * g⁻¹, by simpa using hx⟩))⟩
  have _ : μ'.IsHaarMeasure := {}
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ' (haarSO d)

private lemma haarSO_isInvInvariant (d : ℕ) : (haarSO d).IsInvInvariant := by
  have _ : (haarSO d).IsHaarMeasure := by unfold haarSO; infer_instance
  have _ : (haarSO d).IsMulRightInvariant := haarSO_isMulRightInvariant d
  refine ⟨?_⟩
  let μ' := (haarSO d).inv
  have hprob : IsProbabilityMeasure μ' :=
    ⟨by simp only [μ', Measure.inv]
        rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : μ'.IsMulLeftInvariant := ⟨fun h => by
    have hcl : Continuous (fun x : Matrix.specialOrthogonalGroup (Fin d) ℝ => h * x) :=
      continuous_const.mul continuous_id
    have hcr : Continuous (fun x : Matrix.specialOrthogonalGroup (Fin d) ℝ => x * h⁻¹) :=
      continuous_id.mul continuous_const
    simp only [μ', Measure.inv]
    rw [Measure.map_map hcl.measurable continuous_inv.measurable]
    have hcomm : (h * ·) ∘ Inv.inv = Inv.inv ∘ (· * h⁻¹) := funext fun x => by simp [mul_inv_rev]
    rw [hcomm, ← Measure.map_map continuous_inv.measurable hcr.measurable,
      MeasureTheory.map_mul_right_eq_self (haarSO d) h⁻¹]⟩
  have hopen : μ'.IsOpenPosMeasure := ⟨fun U hU hne => by
    simp only [μ', Measure.inv]
    rw [Measure.map_apply continuous_inv.measurable hU.measurableSet]
    exact ne_of_gt ((hU.preimage continuous_inv).measure_pos (haarSO d)
      (by rcases hne with ⟨x, hx⟩; exact ⟨x⁻¹, by simpa using hx⟩))⟩
  have _ : μ'.IsHaarMeasure := {}
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ' (haarSO d)

private lemma orbitalPhi_eq_cartan (N : ℕ) (ξ y : Fin N → ℝ) :
    orbitalPhi N ξ y =
      ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        Complex.exp (Complex.I *
          (∑ k : Fin N, ξ k * cartanProj N (O.1 * blockSkew N y * O.1.transpose) k : ℝ))
        ∂(haarSO (2 * N + 1)) := by
  unfold orbitalPhi
  have h1 : ∀ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      skewInner (O.1 * blockSkew N ξ * O.1.transpose) (blockSkew N y) =
      ∑ k : Fin N, ξ k * cartanProj N (O⁻¹.1 * blockSkew N y * O⁻¹.1.transpose) k := by
    intro O
    rw [skewInner_conj_left O (blockSkew N ξ) (blockSkew N y)]
    have hinv : O⁻¹.1 = O.1.transpose := rfl
    have hinvT : O⁻¹.1.transpose = O.1 := by rw [hinv, Matrix.transpose_transpose]
    rw [← hinv, ← hinvT]
    exact skewInner_blockSkew N ξ (conj_blockSkew_transpose N y O⁻¹)
  simp_rw [h1]
  have _ : (haarSO (2 * N + 1)).IsInvInvariant := haarSO_isInvInvariant (2 * N + 1)
  exact MeasureTheory.integral_inv_eq_self
    (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      Complex.exp (Complex.I *
        ((∑ k : Fin N, ξ k * cartanProj N (O.1 * blockSkew N y * O.1.transpose) k : ℝ) : ℂ)))
    (haarSO (2 * N + 1))

private lemma orbitalPhi_neg_left (N : ℕ) (ξ y : Fin N → ℝ) :
    orbitalPhi N (-ξ) y = orbitalPhi N ξ y := by
  rw [orbitalPhi_eq_cartan, orbitalPhi_eq_cartan]
  let w : WeylBN N := (fun _ => true, 1)
  have hneg : ∀ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      (∑ k : Fin N, (-ξ) k * cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) =
      ∑ k : Fin N, ξ k * cartanProj N (((weylMat N w * O).1) * blockSkew N y * (weylMat N w * O).1.transpose) k := by
    intro O
    have hassoc : (weylMat N w * O).1 * blockSkew N y * (weylMat N w * O).1.transpose =
        (weylMat N w).1 * (O.1 * blockSkew N y * O.1.transpose) * (weylMat N w).1.transpose := by
      simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc, weylMat_cartanProj N w (conj_blockSkew_transpose N y O)]
    apply Finset.sum_congr rfl; intro k _
    simp only [Pi.neg_apply, weylAct, w, ↓reduceIte, inv_one, Equiv.Perm.one_apply]
    ring
  simp_rw [hneg]
  exact integral_mul_left_eq_self
    (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      Complex.exp (Complex.I *
        ((∑ k : Fin N, ξ k * cartanProj N (O.1 * blockSkew N y * O.1.transpose) k : ℝ) : ℂ)))
    (weylMat N w)

private lemma orbitalPhi_eq_neg_cartan (N : ℕ) (ξ y : Fin N → ℝ) :
    (∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      Complex.exp (-Complex.I *
        (∑ k : Fin N, ξ k * cartanProj N (O.1 * blockSkew N y * O.1.transpose) k : ℝ))
      ∂(haarSO (2 * N + 1))) = orbitalPhi N ξ y := by
  rw [← orbitalPhi_neg_left, orbitalPhi_eq_cartan]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with O
  congr 1
  have hsum : (∑ k : Fin N, (-ξ) k * cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) =
      -(∑ k : Fin N, ξ k * cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; simp
  rw [hsum]; push_cast; ring

private lemma continuous_orbitalPhi (N : ℕ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => orbitalPhi N p.1 p.2) := by
  have heq : (fun p : (Fin N → ℝ) × (Fin N → ℝ) => orbitalPhi N p.1 p.2) =
      fun p => ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        Complex.exp (Complex.I *
          (∑ k : Fin N, p.1 k * cartanProj N (O.1 * blockSkew N p.2 * O.1.transpose) k : ℝ))
        ∂(haarSO (2 * N + 1)) :=
    funext fun p => orbitalPhi_eq_cartan N p.1 p.2
  rw [heq, continuous_iff_continuousAt]
  intro p0
  have hconj : Continuous (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) ×
      Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      q.2.1 * blockSkew N q.1.2 * q.2.1.transpose) :=
    ((continuous_subtype_val.comp continuous_snd).matrix_mul
      ((continuous_blockSkew N).comp (continuous_snd.comp continuous_fst))).matrix_mul
      (continuous_subtype_val.comp continuous_snd).matrix_transpose
  have hG : Continuous (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) ×
      Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      Complex.exp (Complex.I *
        (∑ k : Fin N, q.1.1 k * cartanProj N (q.2.1 * blockSkew N q.1.2 * q.2.1.transpose) k : ℝ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun k _ =>
        ((continuous_apply k).comp (continuous_fst.comp continuous_fst)).mul
          (continuous_matrix_apply hconj ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩))))
  refine continuousAt_of_dominated (μ := haarSO (2 * N + 1))
    (F := fun p O => Complex.exp (Complex.I *
      (∑ k : Fin N, p.1 k * cartanProj N (O.1 * blockSkew N p.2 * O.1.transpose) k : ℝ)))
    (x₀ := p0) (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · exact Filter.Eventually.of_forall fun p =>
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p => Filter.Eventually.of_forall fun O => by
      rw [Complex.norm_exp]; simp
  · exact Filter.Eventually.of_forall fun O =>
      (hG.comp (continuous_id.prodMk continuous_const)).continuousAt

private lemma continuous_orbitalPhi_comp (N : ℕ) {f g : ℝ → Fin N → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s : ℝ => orbitalPhi N (f s) (g s)) := by
  have heq : (fun s : ℝ => orbitalPhi N (f s) (g s)) =
      fun s => ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        Complex.exp (Complex.I *
          (∑ k : Fin N, f s k * cartanProj N (O.1 * blockSkew N (g s) * O.1.transpose) k : ℝ))
        ∂(haarSO (2 * N + 1)) :=
    funext fun s => orbitalPhi_eq_cartan N (f s) (g s)
  rw [heq, continuous_iff_continuousAt]
  intro s0
  have hconj : Continuous (fun q : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      q.2.1 * blockSkew N (g q.1) * q.2.1.transpose) :=
    ((continuous_subtype_val.comp continuous_snd).matrix_mul
      ((continuous_blockSkew N).comp (hg.comp continuous_fst))).matrix_mul
      (continuous_subtype_val.comp continuous_snd).matrix_transpose
  have hG : Continuous (fun q : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      Complex.exp (Complex.I *
        (∑ k : Fin N, f q.1 k * cartanProj N (q.2.1 * blockSkew N (g q.1) * q.2.1.transpose) k : ℝ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun k _ =>
        ((continuous_apply k).comp (hf.comp continuous_fst)).mul
          (continuous_matrix_apply hconj ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩))))
  refine continuousAt_of_dominated (μ := haarSO (2 * N + 1))
    (F := fun s O => Complex.exp (Complex.I *
      (∑ k : Fin N, f s k * cartanProj N (O.1 * blockSkew N (g s) * O.1.transpose) k : ℝ)))
    (x₀ := s0) (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · exact Filter.Eventually.of_forall fun s =>
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun O => by
      rw [Complex.norm_exp]; simp
  · exact Filter.Eventually.of_forall fun O =>
      (hG.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Fourier-transformed Weyl-weighted heat solution `g(t; ξ, y) = e^{t‖ξ‖^2/2} ∫ e^{-i⟨ξ,x⟩} u(t, x) dx`. -/
private noncomputable def heatFourier (N : ℕ) (ξ y : Fin N → ℝ) (t : ℝ) : ℂ :=
  Complex.exp ((t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ)) *
    ∫ x : Fin N → ℝ,
      Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) * (heatU N y t x : ℂ)

/-- Integrability of any coordinate monomial times an isotropic Gaussian on `Fin N → ℝ`. -/
private lemma integrable_monomial_gauss (N : ℕ) (α : ℝ) (hα : 0 < α) (p : Fin N → ℕ) :
    Integrable (fun x : Fin N → ℝ =>
      (∏ k : Fin N, |x k| ^ p k) * Real.exp (-α * ∑ k : Fin N, x k ^ 2)) := by
  have heq : (fun x : Fin N → ℝ =>
      (∏ k : Fin N, |x k| ^ p k) * Real.exp (-α * ∑ k : Fin N, x k ^ 2)) =
      fun x => ∏ k : Fin N, (|x k| ^ p k * Real.exp (-α * x k ^ 2)) := by
    funext x
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
  rw [heq]
  refine Integrable.fintype_prod (f := fun k (xk : ℝ) => |xk| ^ p k * Real.exp (-α * xk ^ 2)) ?_
  intro k
  have h1 := integrable_real_pow_mul_exp_neg_quad (1 / (2 * α)) 0 0 (by positivity) (p k)
  refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
  have hne : α ≠ 0 := hα.ne'
  dsimp only; congr 2; field_simp [hne]; ring

/-- Integrability of `|weylDelta N x| * (1 + ∑ k, x_k^2)^m * exp(-α ∑ x_k^2)` on `Fin N → ℝ`. -/
private lemma integrable_weylDelta_poly_gauss (N : ℕ) (α : ℝ) (hα : 0 < α) (m : ℕ) :
    Integrable (fun x : Fin N → ℝ =>
      |weylDelta N x| * (1 + ∑ k : Fin N, x k ^ 2) ^ m * Real.exp (-α * ∑ k : Fin N, x k ^ 2)) := by
  have hcont : Continuous (fun x : Fin N → ℝ =>
      |weylDelta N x| * (1 + ∑ k : Fin N, x k ^ 2) ^ m * Real.exp (-α * ∑ k : Fin N, x k ^ 2)) :=
    (((continuous_weylDelta N).abs).mul
      ((continuous_const.add (continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2)).pow m)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2)))
  -- Bound (1 + ∑ x_k^2)^m ≤ C_m * exp((α/2) * ∑ x_k^2)
  have hpoly_exp : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin N → ℝ,
      (1 + ∑ k : Fin N, x k ^ 2) ^ m * Real.exp (-(α / 2) * ∑ k : Fin N, x k ^ 2) ≤ C := by
    have hlim : Tendsto (fun u : ℝ => (1 + u) ^ m * Real.exp (-(α / 2) * u)) atTop (nhds 0) := by
      have h1 : ∀ u : ℝ, (1 + u) ^ m * Real.exp (-(α / 2) * u) =
          Real.exp (α / 2) * ((1 + u) ^ m * Real.exp (-(α / 2) * (1 + u))) := by
        intro u; rw [← mul_assoc, mul_comm (Real.exp (α / 2)), mul_assoc, ← Real.exp_add]
        congr 2; ring
      simp_rw [h1]
      have h0 : Tendsto (fun v : ℝ => v ^ m * Real.exp (-(α / 2) * v)) atTop (nhds 0) := by
        have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
          (tendsto_id.const_mul_atTop (show 0 < α / 2 by positivity))
        have heq : (fun v : ℝ => v ^ m * Real.exp (-(α / 2) * v)) =
            fun v => ((α / 2) ^ m)⁻¹ * (((α / 2) * v) ^ m * Real.exp (-((α / 2) * v))) := by
          funext v; rw [mul_pow]; have hne : (α / 2) ^ m ≠ 0 := pow_ne_zero m (by positivity)
          field_simp [hne]
        rw [heq]; simpa using hl.const_mul ((α / 2) ^ m)⁻¹
      simpa using (h0.comp (Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul
        (Real.exp (α / 2))
    rcases (Metric.tendsto_atTop.mp hlim 1 zero_lt_one) with ⟨R0, hR0⟩
    let R : ℝ := max R0 0
    have hc : Continuous (fun u : ℝ => (1 + u) ^ m * Real.exp (-(α / 2) * u)) := by fun_prop
    rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 R) hc.continuousOn with ⟨M, hM⟩
    refine ⟨max M 1, le_trans zero_le_one (le_max_right _ _), fun x => ?_⟩
    set u := ∑ k : Fin N, x k ^ 2
    have hu0 : 0 ≤ u := Finset.sum_nonneg fun k _ => sq_nonneg (x k)
    by_cases hle : u ≤ R
    · exact le_trans (le_trans (le_abs_self _) (hM u ⟨hu0, hle⟩)) (le_max_left M 1)
    · have hge : R0 ≤ u := le_trans (le_max_left R0 0) (le_of_not_ge hle)
      have hbd := hR0 u hge
      rw [Real.dist_eq, sub_zero] at hbd
      exact le_trans (le_trans (le_abs_self _) hbd.le) (le_max_right M 1)
  rcases hpoly_exp with ⟨C, hC0, hC⟩
  -- Bound |weylDelta N x| ≤ ∑_σ ∏_k |x_k|^{2 (σ k) + 1}
  have hdom : Integrable (fun x : Fin N → ℝ =>
      C * ∑ σ : Equiv.Perm (Fin N), (∏ k : Fin N, |x k| ^ (2 * (σ k).1 + 1)) *
        Real.exp (-(α / 2) * ∑ k : Fin N, x k ^ 2)) := by
    apply Integrable.const_mul
    exact integrable_finsetSum _ fun σ _ =>
      integrable_monomial_gauss N (α / 2) (by positivity) (fun k => 2 * (σ k).1 + 1)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    have : 0 ≤ 1 + ∑ k : Fin N, x k ^ 2 := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => sq_nonneg (x k)]
    positivity)]
  have hweyl_le : |weylDelta N x| ≤ ∑ σ : Equiv.Perm (Fin N), ∏ k : Fin N, |x k| ^ (2 * (σ k).1 + 1) := by
    rw [weylDelta_eq_det, ← Matrix.det_transpose, Matrix.det_apply']
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun σ _ => ?_)
    simp only [Matrix.transpose_apply, Matrix.of_apply, abs_mul, Finset.abs_prod, abs_pow]
    have hsgn : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsgn, one_mul]
  have hexp_split : Real.exp (-α * ∑ k : Fin N, x k ^ 2) =
      Real.exp (-(α / 2) * ∑ k : Fin N, x k ^ 2) * Real.exp (-(α / 2) * ∑ k : Fin N, x k ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  have hC_x := hC x
  calc
    |weylDelta N x| * (1 + ∑ k : Fin N, x k ^ 2) ^ m *
        (Real.exp (-(α / 2) * ∑ k : Fin N, x k ^ 2) * Real.exp (-(α / 2) * ∑ k : Fin N, x k ^ 2))
        = |weylDelta N x| * ((1 + ∑ k : Fin N, x k ^ 2) ^ m * Real.exp (-(α / 2) * ∑ k : Fin N, x k ^ 2)) *
          Real.exp (-(α / 2) * ∑ k : Fin N, x k ^ 2) := by ring
    _ ≤ (∑ σ : Equiv.Perm (Fin N), ∏ k : Fin N, |x k| ^ (2 * (σ k).1 + 1)) * C *
          Real.exp (-(α / 2) * ∑ k : Fin N, x k ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul hweyl_le hC_x
          (mul_nonneg (pow_nonneg (by
            linarith [Finset.sum_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => sq_nonneg (x k)]) m)
            (Real.exp_nonneg _))
          (Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun k _ => pow_nonneg (abs_nonneg _) _)
    _ = C * ∑ σ : Equiv.Perm (Fin N), (∏ k : Fin N, |x k| ^ (2 * (σ k).1 + 1)) *
          Real.exp (-(α / 2) * ∑ k : Fin N, x k ^ 2) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum (a := C)]
        apply Finset.sum_congr rfl; intro σ _; ring

/-- Uniform bound on `cartanProj N (O B_y Oᵀ)` over compact `SO(2N+1)`. -/
private lemma exists_bound_cartanProj_conj (N : ℕ) (y : Fin N → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) (k : Fin N),
      |cartanProj N (O.1 * blockSkew N y * O.1.transpose) k| ≤ M := by
  have hc : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      ∑ k : Fin N, |cartanProj N (O.1 * blockSkew N y * O.1.transpose) k|) :=
    continuous_finsetSum _ fun k _ => (continuous_cartanProj_conj N y k).abs
  rcases isCompact_univ.exists_bound_of_continuousOn hc.continuousOn with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right M 0, fun O k => ?_⟩
  have h1 : |cartanProj N (O.1 * blockSkew N y * O.1.transpose) k| ≤
      ∑ i : Fin N, |cartanProj N (O.1 * blockSkew N y * O.1.transpose) i| :=
    Finset.single_le_sum (f := fun i : Fin N => |cartanProj N (O.1 * blockSkew N y * O.1.transpose) i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ k)
  have h2 := hM O (Set.mem_univ O)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)] at h2
  exact le_trans h1 (le_trans h2 (le_max_left M 0))

/-- Exact orbital formula for `heatFourier` via Fubini and `gaussian_weylDelta_integral`. -/
private lemma heatFourier_eq_orbital (N : ℕ) (ξ y : Fin N → ℝ) (t : ℝ) (ht : 0 < t) :
    heatFourier N ξ y t =
      ((2 * Real.pi * t : ℂ) ^ (N * N))⁻¹ *
        ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
          Complex.exp (-(perpNormSq N (O.1 * blockSkew N y * O.1.transpose) / (2 * t) : ℝ) -
            Complex.I * (∑ k : Fin N, ξ k * cartanProj N (O.1 * blockSkew N y * O.1.transpose) k : ℝ)) *
          weylDeltaC N (fun k => (cartanProj N (O.1 * blockSkew N y * O.1.transpose) k : ℂ) -
            Complex.I * t * ξ k)
        ∂(haarSO (2 * N + 1)) := by
  unfold heatFourier
  have h2pit : 0 < 2 * Real.pi * t := by positivity
  -- Rewrite heatU N y t x as a ℂ-valued SO(2N+1) integral
  let cO : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → Fin N → ℝ :=
    fun O => cartanProj N (O.1 * blockSkew N y * O.1.transpose)
  let pO : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun O => perpNormSq N (O.1 * blockSkew N y * O.1.transpose)
  let G : (Fin N → ℝ) → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℂ :=
    fun x O =>
      Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) *
        ((weylDelta N x : ℂ) * (heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose) : ℂ))
  have hU_eq : ∀ x : Fin N → ℝ,
      Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) * (heatU N y t x : ℂ) =
      ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ, G x O ∂(haarSO (2 * N + 1)) := by
    intro x
    unfold heatU heatSlice heatAvg
    rw [Complex.ofReal_mul, ← integral_complex_ofReal]
    rw [← integral_const_mul, ← integral_const_mul]
  simp_rw [hU_eq]
  -- Joint integrability of G on volume.prod (haarSO (2*N+1))
  rcases exists_bound_cartanProj_conj N y with ⟨M, hM0, hM⟩
  have hK_bd : ∀ (x : Fin N → ℝ) (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ),
      ‖G x O‖ ≤ ((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) *
        Real.exp ((N : ℝ) * M ^ 2 / (2 * t))) *
        (|weylDelta N x| * (1 + ∑ k : Fin N, x k ^ 2) ^ 0 *
          Real.exp (-(1 / (4 * t)) * ∑ k : Fin N, x k ^ 2)) := by
    intro x O
    simp only [G, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one]
    have hre : (-Complex.I * ((∑ k : Fin N, ξ k * x k : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero, one_mul]
    unfold heatKernel
    rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos h2pit _) (Real.exp_pos _))]
    rw [skewNormSq_blockSkew_sub N x (conj_blockSkew_transpose N y O)]
    have hp0 : 0 ≤ pO O := by
      unfold pO perpNormSq
      apply skewNormSq_nonneg
      rw [Matrix.transpose_sub, conj_blockSkew_transpose, blockSkew_transpose]; abel
    have hquad : (∑ k : Fin N, (x k - cO O k) ^ 2) + pO O ≥
        (1 / 2 : ℝ) * (∑ k : Fin N, x k ^ 2) - (N : ℝ) * M ^ 2 := by
      have hsum : (∑ k : Fin N, ((1 / 2 : ℝ) * x k ^ 2 - M ^ 2)) ≤
          ∑ k : Fin N, (x k - cO O k) ^ 2 := by
        apply Finset.sum_le_sum; intro k _
        have hck : (cO O k) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (cO O k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hM O k) 2
        nlinarith [sq_nonneg (x k - 2 * cO O k)]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
    have hexp_le : Real.exp (-((∑ k : Fin N, (x k - cO O k) ^ 2) + pO O) / (2 * t)) ≤
        Real.exp ((N : ℝ) * M ^ 2 / (2 * t)) * Real.exp (-(1 / (4 * t)) * ∑ k : Fin N, x k ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdiv : -((∑ k : Fin N, (x k - cO O k) ^ 2) + pO O) / (2 * t) ≤
          -((1 / 2 : ℝ) * (∑ k : Fin N, x k ^ 2) - (N : ℝ) * M ^ 2) / (2 * t) :=
        div_le_div_of_nonneg_right (neg_le_neg hquad) (by positivity)
      calc
        -((∑ k : Fin N, (x k - cO O k) ^ 2) + pO O) / (2 * t)
            ≤ -((1 / 2 : ℝ) * (∑ k : Fin N, x k ^ 2) - (N : ℝ) * M ^ 2) / (2 * t) := hdiv
        _ = (N : ℝ) * M ^ 2 / (2 * t) + -(1 / (4 * t)) * ∑ k : Fin N, x k ^ 2 := by
            field_simp [ht.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hexp_le
      (mul_nonneg (abs_nonneg (weylDelta N x)) (Real.rpow_pos_of_pos h2pit (-((dimSO N : ℝ) / 2))).le)
    linarith [show |weylDelta N x| * ((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) *
        (Real.exp ((N : ℝ) * M ^ 2 / (2 * t)) * Real.exp (-(1 / (4 * t)) * ∑ k : Fin N, x k ^ 2))) =
        ((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) * Real.exp ((N : ℝ) * M ^ 2 / (2 * t))) *
        (|weylDelta N x| * Real.exp (-(1 / (4 * t)) * ∑ k : Fin N, x k ^ 2)) by ring]
  have hG_cont : Continuous (Function.uncurry G) := by
    have hK := continuous_heatKernel_comp N t
      ((continuous_blockSkew N).comp continuous_fst)
      ((continuous_conj_blockSkew N y).comp continuous_snd)
    have hexp : Continuous (fun p : (Fin N → ℝ) × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
        Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * p.1 k : ℝ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply k).comp continuous_fst))))
    exact hexp.mul ((Complex.continuous_ofReal.comp ((continuous_weylDelta N).comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp hK))
  have hdom_x : Integrable (fun x : Fin N → ℝ =>
      ((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) * Real.exp ((N : ℝ) * M ^ 2 / (2 * t))) *
      (|weylDelta N x| * (1 + ∑ k : Fin N, x k ^ 2) ^ 0 *
        Real.exp (-(1 / (4 * t)) * ∑ k : Fin N, x k ^ 2))) :=
    (integrable_weylDelta_poly_gauss N (1 / (4 * t)) (by positivity) 0).const_mul _
  have hG_int : Integrable (Function.uncurry G) (volume.prod (haarSO (2 * N + 1))) := by
    have hdom_prod : Integrable (fun p : (Fin N → ℝ) × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
        (((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) * Real.exp ((N : ℝ) * M ^ 2 / (2 * t))) *
          (|weylDelta N p.1| * (1 + ∑ k : Fin N, p.1 k ^ 2) ^ 0 *
            Real.exp (-(1 / (4 * t)) * ∑ k : Fin N, p.1 k ^ 2))) * (1 : ℝ))
        (volume.prod (haarSO (2 * N + 1))) :=
      MeasureTheory.Integrable.mul_prod hdom_x (integrable_const (1 : ℝ))
    refine hdom_prod.mono' hG_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    change ‖G p.1 p.2‖ ≤ _
    simpa only [mul_one] using hK_bd p.1 p.2
  -- Swap integrals via Fubini
  rw [MeasureTheory.integral_integral_swap hG_int, ← integral_const_mul]
  rw [← integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with O
  -- Factor out O-dependent constants and apply gaussian_weylDelta_integral
  have hpow_split : (((2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) : ℝ) : ℂ) =
      ((2 * Real.pi * t : ℂ) ^ (N * N))⁻¹ * ((Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ ^ N) := by
    have hreal : (2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) =
        ((2 * Real.pi * t) ^ (N * N))⁻¹ * ((Real.sqrt (2 * Real.pi * t))⁻¹ ^ N) := by
      have h1 : (2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) =
          (2 * Real.pi * t) ^ (-(N * N : ℝ)) * (2 * Real.pi * t) ^ (-(N : ℝ) / 2) := by
        rw [← Real.rpow_add h2pit]; congr 1
        unfold dimSO; push_cast; ring
      have h2 : (2 * Real.pi * t) ^ (-(N * N : ℝ)) = ((2 * Real.pi * t) ^ (N * N))⁻¹ := by
        rw [Real.rpow_neg h2pit.le, ← Nat.cast_mul, Real.rpow_natCast]
      have h3 : (2 * Real.pi * t) ^ (-(N : ℝ) / 2) = (Real.sqrt (2 * Real.pi * t))⁻¹ ^ N := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pit.le, ← Real.rpow_natCast, ← Real.rpow_mul h2pit.le]
        congr 1; ring
      rw [h1, h2, h3]
    exact_mod_cast hreal
  have hG_O : ∀ x : Fin N → ℝ,
      G x O =
        (((2 * Real.pi * t : ℂ) ^ (N * N))⁻¹ * Complex.exp (-(pO O / (2 * t) : ℝ))) *
          (((Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ ^ N) *
            (Complex.exp (-((∑ k : Fin N, (x k - cO O k) ^ 2) / (2 * t) : ℝ) -
              Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) *
              weylDeltaC N (fun k => (x k : ℂ)))) := by
    intro x
    have hweylC : (weylDelta N x : ℂ) = weylDeltaC N (fun k => (x k : ℂ)) := by
      unfold weylDelta weylDeltaC vandermondeProd; push_cast; rfl
    simp only [G, heatKernel, skewNormSq_blockSkew_sub N x (conj_blockSkew_transpose N y O),
      Complex.ofReal_mul, hpow_split, hweylC]
    have hexp_fac :
        Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) *
          (Real.exp (-((∑ k : Fin N, (x k - cO O k) ^ 2) + pO O) / (2 * t)) : ℂ) =
        Complex.exp (-(pO O / (2 * t) : ℝ)) *
          Complex.exp (-((∑ k : Fin N, (x k - cO O k) ^ 2) / (2 * t) : ℝ) -
            Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) *
          (weylDeltaC N (fun k => (x k : ℂ)) *
            (((2 * Real.pi * t : ℂ) ^ (N * N))⁻¹ * (Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ ^ N *
              (Real.exp (-((∑ k : Fin N, (x k - cO O k) ^ 2) + pO O) / (2 * t)) : ℂ)))
          = ((2 * Real.pi * t : ℂ) ^ (N * N))⁻¹ * (Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ ^ N *
            (Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) *
              (Real.exp (-((∑ k : Fin N, (x k - cO O k) ^ 2) + pO O) / (2 * t)) : ℂ)) *
            weylDeltaC N (fun k => (x k : ℂ)) := by ring
      _ = _ := by rw [hexp_fac]; ring
  simp_rw [hG_O, integral_const_mul]
  rw [gaussian_weylDelta_integral N t ht (cO O) ξ]
  have hexp_comb :
      Complex.exp ((t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ)) *
        (Complex.exp (-(pO O / (2 * t) : ℝ)) *
          Complex.exp (-(t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ) -
            Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ))) =
      Complex.exp (-(pO O / (2 * t) : ℝ) - Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc
    Complex.exp ((t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ)) *
        (((2 * Real.pi * t : ℂ) ^ (N * N))⁻¹ * Complex.exp (-(pO O / (2 * t) : ℝ)) *
          (Complex.exp (-(t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ) -
              Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ)) *
            weylDeltaC N (fun k => (cO O k : ℂ) - Complex.I * t * ξ k)))
        = ((2 * Real.pi * t : ℂ) ^ (N * N))⁻¹ *
          ((Complex.exp ((t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ)) *
            (Complex.exp (-(pO O / (2 * t) : ℝ)) *
              Complex.exp (-(t * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ) -
                Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ)))) *
            weylDeltaC N (fun k => (cO O k : ℂ) - Complex.I * t * ξ k)) := by ring
    _ = _ := by rw [hexp_comb]

/-- Large-time limit `t → +∞` of `heatFourier N ξ y t`. -/
private lemma tendsto_heatFourier_atTop (N : ℕ) (ξ y : Fin N → ℝ) :
    Tendsto (heatFourier N ξ y) atTop
      (nhds (((2 * Real.pi : ℂ) ^ (N * N))⁻¹ * (-Complex.I) ^ (N * N) *
        weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y)) := by
  let cO : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → Fin N → ℝ :=
    fun O => cartanProj N (O.1 * blockSkew N y * O.1.transpose)
  let pO : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun O => perpNormSq N (O.1 * blockSkew N y * O.1.transpose)
  let H : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℂ :=
    fun t O =>
      Complex.exp (-(pO O / (2 * t) : ℝ) - Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ)) *
        weylDeltaC N (fun k => ((cO O k / t : ℝ) : ℂ) - Complex.I * ξ k)
  -- For t > 0, heatFourier N ξ y t = (2π)^{-N^2} * ∫ O, H t O ∂haarSO
  have hev : heatFourier N ξ y =ᶠ[atTop]
      fun t => ((2 * Real.pi : ℂ) ^ (N * N))⁻¹ * ∫ O, H t O ∂(haarSO (2 * N + 1)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [heatFourier_eq_orbital N ξ y t ht]
    have hsplit : ((2 * Real.pi * t : ℂ) ^ (N * N))⁻¹ =
        ((2 * Real.pi : ℂ) ^ (N * N))⁻¹ * ((t : ℂ)⁻¹ ^ (N * N)) := by
      rw [mul_pow, mul_inv, inv_pow]
    rw [hsplit, mul_assoc, ← integral_const_mul]
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with O
    have hscale : ((t : ℂ)⁻¹ ^ (N * N)) *
        weylDeltaC N (fun k => (cO O k : ℂ) - Complex.I * t * ξ k) =
        weylDeltaC N (fun k => ((cO O k / t : ℝ) : ℂ) - Complex.I * ξ k) := by
      rw [← weylDeltaC_smul]
      congr 1; funext k
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast; field_simp [htC]
    calc
      (t : ℂ)⁻¹ ^ (N * N) *
          (Complex.exp (-(pO O / (2 * t) : ℝ) - Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ)) *
            weylDeltaC N (fun k => (cO O k : ℂ) - Complex.I * t * ξ k))
          = Complex.exp (-(pO O / (2 * t) : ℝ) - Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ)) *
            ((t : ℂ)⁻¹ ^ (N * N) * weylDeltaC N (fun k => (cO O k : ℂ) - Complex.I * t * ξ k)) := by ring
      _ = H t O := by rw [hscale]
  rw [Filter.tendsto_congr' hev]
  -- Dominated convergence on compact SO(2N+1) as t → +∞
  rcases exists_bound_cartanProj_conj N y with ⟨M, hM0, hM⟩
  let Mξ : ℝ := ∑ k : Fin N, |ξ k|
  let B : ℝ := (Nat.factorial N : ℝ) * (M + Mξ + 1) ^ (N * N)
  have hlim_int : Tendsto (fun t => ∫ O, H t O ∂(haarSO (2 * N + 1))) atTop
      (nhds (∫ O, Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ)) *
        weylDeltaC N (fun k => -Complex.I * ξ k) ∂(haarSO (2 * N + 1)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ (integrable_const B) ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t _
      have hc : Continuous (H t) := by
        have hp_cont : Continuous pO := by
          unfold pO perpNormSq
          have hcb : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
              blockSkew N (cO O)) :=
            (continuous_blockSkew N).comp (continuous_pi fun k => continuous_cartanProj_conj N y k)
          exact continuous_skewNormSq.comp ((continuous_conj_blockSkew N y).sub hcb)
        have hexp_c : Continuous (fun O =>
            Complex.exp (-(pO O / (2 * t) : ℝ) - Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ))) :=
          Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp (hp_cont.div_const (2 * t))).neg).sub
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_cartanProj_conj N y k)))))
        have hweyl_c : Continuous (fun O =>
            weylDeltaC N (fun k => ((cO O k / t : ℝ) : ℂ) - Complex.I * ξ k)) := by
          unfold weylDeltaC
          refine (continuous_finsetProd _ fun k _ =>
            (Complex.continuous_ofReal.comp ((continuous_cartanProj_conj N y k).div_const t)).sub
              continuous_const).mul
            (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
              (((Complex.continuous_ofReal.comp ((continuous_cartanProj_conj N y j).div_const t)).sub
                continuous_const).pow 2).sub
              (((Complex.continuous_ofReal.comp ((continuous_cartanProj_conj N y i).div_const t)).sub
                continuous_const).pow 2))
        exact hexp_c.mul hweyl_c
      exact hc.aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht1
      refine Filter.Eventually.of_forall fun O => ?_
      simp only [H, norm_mul, Complex.norm_exp]
      have hp0 : 0 ≤ pO O := by
        unfold pO perpNormSq
        apply skewNormSq_nonneg
        rw [Matrix.transpose_sub, conj_blockSkew_transpose, blockSkew_transpose]; abel
      have hre_le : (-((pO O / (2 * t) : ℝ) : ℂ) -
          Complex.I * ((∑ k : Fin N, ξ k * cO O k : ℝ) : ℂ)).re ≤ 0 := by
        simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero]
        have : 0 ≤ pO O / (2 * t) := div_nonneg hp0 (by positivity)
        linarith
      have hexp1 : Real.exp (-((pO O / (2 * t) : ℝ) : ℂ) -
          Complex.I * ((∑ k : Fin N, ξ k * cO O k : ℝ) : ℂ)).re ≤ 1 :=
        Real.exp_le_one_iff.mpr hre_le
      have hΔ_bd : ‖weylDeltaC N (fun k => ((cO O k / t : ℝ) : ℂ) - Complex.I * ξ k)‖ ≤ B := by
        rw [weylDeltaC_eq_det, ← Matrix.det_transpose, Matrix.det_apply']
        refine le_trans (norm_sum_le _ _) ?_
        have hterm : ∀ σ : Equiv.Perm (Fin N),
            ‖((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin N, (((cO O k / t : ℝ) : ℂ) - Complex.I * ξ k) ^ (2 * (σ k).1 + 1)‖ ≤
            (M + Mξ + 1) ^ (N * N) := by
          intro σ
          rw [norm_mul, norm_prod]
          have hsgn : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsgn, one_mul]
          have hfac : ∀ k : Fin N,
              ‖(((cO O k / t : ℝ) : ℂ) - Complex.I * ξ k) ^ (2 * (σ k).1 + 1)‖ ≤
              (M + Mξ + 1) ^ (2 * (σ k).1 + 1) := by
            intro k
            rw [norm_pow]
            apply pow_le_pow_left₀ (norm_nonneg _)
            have htri := norm_sub_le ((cO O k / t : ℝ) : ℂ) (Complex.I * (ξ k : ℂ))
            have h1 : ‖((cO O k / t : ℝ) : ℂ)‖ ≤ M := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < t by linarith)]
              exact le_trans (div_le_self (abs_nonneg (cO O k)) ht1) (hM O k)
            have h2 : ‖Complex.I * (ξ k : ℂ)‖ ≤ Mξ := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              exact Finset.single_le_sum (fun i _ => abs_nonneg (ξ i)) (Finset.mem_univ k)
            linarith
          calc
            (∏ k : Fin N, ‖(((cO O k / t : ℝ) : ℂ) - Complex.I * ξ k) ^ (2 * (σ k).1 + 1)‖)
                ≤ ∏ k : Fin N, (M + Mξ + 1) ^ (2 * (σ k).1 + 1) :=
                  prod_le_prod_of_nonneg Finset.univ
                    (fun k => ‖(((cO O k / t : ℝ) : ℂ) - Complex.I * ξ k) ^ (2 * (σ k).1 + 1)‖)
                    (fun k => (M + Mξ + 1) ^ (2 * (σ k).1 + 1))
                    (fun k _ => norm_nonneg _) (fun k _ => hfac k)
            _ = (M + Mξ + 1) ^ (∑ k : Fin N, (2 * (σ k).1 + 1)) := Finset.prod_pow_eq_pow_sum _ _ _
            _ = (M + Mξ + 1) ^ (N * N) := by
                  congr 1
                  have hperm : (∑ k : Fin N, (2 * (σ k).1 + 1)) = ∑ j : Fin N, (2 * j.1 + 1) :=
                    Fintype.sum_equiv σ _ _ (fun _ => rfl)
                  rw [hperm]
                  have hsum : ∀ n : ℕ, (∑ j : Fin n, (2 * j.1 + 1)) = n * n := by
                    intro n; induction n with
                    | zero => simp
                    | succ n ih => rw [Fin.sum_univ_castSucc]; simp [ih]; ring
                  exact hsum N
        calc
          (∑ σ : Equiv.Perm (Fin N), _) ≤ ∑ _σ : Equiv.Perm (Fin N), (M + Mξ + 1) ^ (N * N) :=
            Finset.sum_le_sum fun σ _ => hterm σ
          _ = B := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
              Fintype.card_fin, nsmul_eq_mul, B]
      calc
        Real.exp (-((pO O / (2 * t) : ℝ) : ℂ) -
            Complex.I * ((∑ k : Fin N, ξ k * cO O k : ℝ) : ℂ)).re *
          ‖weylDeltaC N (fun k => ((cO O k / t : ℝ) : ℂ) - Complex.I * ξ k)‖
            ≤ 1 * B := mul_le_mul hexp1 hΔ_bd (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    · refine Filter.Eventually.of_forall fun O => ?_
      have ht_inv : Tendsto (fun t : ℝ => t⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
      have hexp_lim : Tendsto (fun t : ℝ =>
          Complex.exp (-(pO O / (2 * t) : ℝ) - Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ)))
          atTop (nhds (Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ)))) := by
        have harg : Tendsto (fun t : ℝ => -((pO O / (2 * t) : ℝ) : ℂ) -
            Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ))
            atTop (nhds (-Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ))) := by
          have hp0 : Tendsto (fun t : ℝ => -(pO O / (2 * t))) atTop (nhds 0) := by
            have heq : (fun t : ℝ => -(pO O / (2 * t))) = fun t => -(pO O / 2) * t⁻¹ := by
              funext t; ring
            rw [heq]; simpa using ht_inv.const_mul (-(pO O / 2))
          have h1 := ((Complex.continuous_ofReal.tendsto 0).comp hp0).sub
            (tendsto_const_nhds (x := Complex.I * ((∑ k : Fin N, ξ k * cO O k : ℝ) : ℂ)))
          simpa [zero_sub] using h1
        exact (Complex.continuous_exp.tendsto _).comp harg
      have hcoord : ∀ k : Fin N,
          Tendsto (fun t : ℝ => ((cO O k / t : ℝ) : ℂ) - Complex.I * ξ k)
            atTop (nhds (-Complex.I * ξ k)) := by
        intro k
        have h1 : Tendsto (fun t : ℝ => cO O k / t) atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using ht_inv.const_mul (cO O k)
        have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).sub
          (tendsto_const_nhds (x := Complex.I * (ξ k : ℂ)))
        simpa [zero_sub] using h2
      have hweyl_lim : Tendsto (fun t : ℝ =>
          weylDeltaC N (fun k => ((cO O k / t : ℝ) : ℂ) - Complex.I * ξ k))
          atTop (nhds (weylDeltaC N (fun k => -Complex.I * ξ k))) := by
        unfold weylDeltaC
        refine (tendsto_finsetProd _ fun k _ => hcoord k).mul
          (tendsto_finsetProd _ fun i _ => tendsto_finsetProd _ fun j _ =>
            ((hcoord j).pow 2).sub ((hcoord i).pow 2))
      exact hexp_lim.mul hweyl_lim
  have hrhs_eq :
      ((2 * Real.pi : ℂ) ^ (N * N))⁻¹ *
        (∫ O, Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ)) *
          weylDeltaC N (fun k => -Complex.I * ξ k) ∂(haarSO (2 * N + 1))) =
      ((2 * Real.pi : ℂ) ^ (N * N))⁻¹ * (-Complex.I) ^ (N * N) *
        weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y := by
    rw [integral_mul_const, orbitalPhi_eq_neg_cartan, weylDeltaC_smul]
    ring
  rw [← hrhs_eq]
  exact hlim_int.const_mul _

set_option maxHeartbeats 400000 in
/-- Uniform coordinate-wise decay bound for `heatU`, `∂_k heatU`, and `∂_k^2 heatU` on `ℝ^N`. -/
private lemma heatU_deriv_bounds (N : ℕ) (y : Fin N → ℝ) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : Fin N → ℝ,
        |heatU N y t x| ≤ C * |weylDelta N x| * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)) ∧
      (∀ (x : Fin N → ℝ) (k : Fin N),
        |deriv (fun u => heatU N y t (Function.update x k u)) (x k)| ≤
          C * (1 + ∑ i : Fin N, x i ^ 2) ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) ∧
        |deriv (deriv (fun u => heatU N y t (Function.update x k u))) (x k)| ≤
          C * (1 + ∑ i : Fin N, x i ^ 2) ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)) := by
  rcases exists_bound_cartanProj_conj N y with ⟨M, hM0, hM⟩
  have h2pit : 0 < 2 * Real.pi * t := by positivity
  let K0 : ℝ := (2 * Real.pi * t) ^ (-((dimSO N : ℝ) / 2)) * Real.exp ((N : ℝ) * M ^ 2 / (2 * t))
  have hK0_pos : 0 < K0 := by positivity
  -- Pointwise bound on heatKernel N t (B_x) (O B_y Oᵀ)
  have hK_le : ∀ (x : Fin N → ℝ) (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ),
      heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose) ≤
        K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
    intro x O
    unfold heatKernel
    rw [skewNormSq_blockSkew_sub N x (conj_blockSkew_transpose N y O)]
    have hp0 : 0 ≤ perpNormSq N (O.1 * blockSkew N y * O.1.transpose) := by
      unfold perpNormSq; apply skewNormSq_nonneg
      rw [Matrix.transpose_sub, conj_blockSkew_transpose, blockSkew_transpose]; abel
    have hquad : (∑ i : Fin N, (x i - cartanProj N (O.1 * blockSkew N y * O.1.transpose) i) ^ 2) +
        perpNormSq N (O.1 * blockSkew N y * O.1.transpose) ≥
        (1 / 2 : ℝ) * (∑ i : Fin N, x i ^ 2) - (N : ℝ) * M ^ 2 := by
      have hsum : (∑ i : Fin N, ((1 / 2 : ℝ) * x i ^ 2 - M ^ 2)) ≤
          ∑ i : Fin N, (x i - cartanProj N (O.1 * blockSkew N y * O.1.transpose) i) ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        have hci : (cartanProj N (O.1 * blockSkew N y * O.1.transpose) i) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM O i) 2
        nlinarith [sq_nonneg (x i - 2 * cartanProj N (O.1 * blockSkew N y * O.1.transpose) i)]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
    have hexp_le : Real.exp (-((∑ i : Fin N,
        (x i - cartanProj N (O.1 * blockSkew N y * O.1.transpose) i) ^ 2) +
        perpNormSq N (O.1 * blockSkew N y * O.1.transpose)) / (2 * t)) ≤
        Real.exp ((N : ℝ) * M ^ 2 / (2 * t)) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdiv := div_le_div_of_nonneg_right (neg_le_neg hquad) (show 0 ≤ 2 * t by positivity)
      calc
        _ ≤ -((1 / 2 : ℝ) * (∑ i : Fin N, x i ^ 2) - (N : ℝ) * M ^ 2) / (2 * t) := hdiv
        _ = (N : ℝ) * M ^ 2 / (2 * t) + -(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2 := by
            field_simp [ht.ne']; ring
    simpa [K0, mul_assoc] using mul_le_mul_of_nonneg_left hexp_le (Real.rpow_pos_of_pos h2pit _).le
  have hK_nonneg : ∀ (x : Fin N → ℝ) (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ),
      0 ≤ heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose) := fun x O =>
    mul_nonneg (Real.rpow_pos_of_pos h2pit _).le (Real.exp_nonneg _)
  -- Helper: |x_i| ≤ 1 + ∑ x_j^2, so |x_i|^m ≤ (1 + ∑ x_j^2)^m
  have hxi_le : ∀ (x : Fin N → ℝ) (i : Fin N), |x i| ≤ 1 + ∑ j : Fin N, x j ^ 2 := fun x i => by
    have h1 : x i ^ 2 ≤ ∑ j : Fin N, x j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have h2 : |x i| ≤ 1 + x i ^ 2 := by
      nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i)]
    linarith
  have h1S_ge1 : ∀ x : Fin N → ℝ, 1 ≤ 1 + ∑ j : Fin N, x j ^ 2 := fun x => by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => sq_nonneg (x j)]
  -- Bounds on |weylDelta|, |∂_k weylDelta|, |∂_k^2 weylDelta| by C_w * (1 + ∑ x_i^2)^{N^2}
  let Cw : ℝ := (Nat.factorial N : ℝ) * ((2 * N + 1 : ℝ) ^ 2)
  have hCw_pos : 0 < Cw := by positivity
  have hweyl_bds : ∀ (x : Fin N → ℝ) (k : Fin N),
      |weylDelta N x| ≤ Cw * (1 + ∑ i : Fin N, x i ^ 2) ^ (N * N) ∧
      |deriv (fun u => weylDelta N (Function.update x k u)) (x k)| ≤
        Cw * (1 + ∑ i : Fin N, x i ^ 2) ^ (N * N) ∧
      |deriv (deriv (fun u => weylDelta N (Function.update x k u))) (x k)| ≤
        Cw * (1 + ∑ i : Fin N, x i ^ 2) ^ (N * N) := by
    intro x k
    set S := 1 + ∑ i : Fin N, x i ^ 2
    have hS1 : 1 ≤ S := h1S_ge1 x
    have hsum_odd : ∀ σ : Equiv.Perm (Fin N), (∑ i : Fin N, (2 * (σ i).1 + 1)) = N * N := by
      intro σ
      have hperm : (∑ i : Fin N, (2 * (σ i).1 + 1)) = ∑ j : Fin N, (2 * j.1 + 1) :=
        Fintype.sum_equiv σ _ _ (fun _ => rfl)
      rw [hperm]
      have hrec : ∀ n : ℕ, (∑ j : Fin n, (2 * j.1 + 1)) = n * n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Fin.sum_univ_castSucc]; simp [ih]; ring
      exact hrec N
    have hprod_le : ∀ (σ : Equiv.Perm (Fin N)) (d : ℕ), d ≤ 2 * (σ k).1 + 1 →
        |x k| ^ d * (∏ i ∈ Finset.univ.erase k, |x i| ^ (2 * (σ i).1 + 1)) ≤ S ^ (N * N) := by
      intro σ d hd
      have h1 : |x k| ^ d ≤ S ^ d := pow_le_pow_left₀ (abs_nonneg _) (hxi_le x k) d
      have h2 : (∏ i ∈ Finset.univ.erase k, |x i| ^ (2 * (σ i).1 + 1)) ≤
          ∏ i ∈ Finset.univ.erase k, S ^ (2 * (σ i).1 + 1) :=
        prod_le_prod_of_nonneg (Finset.univ.erase k)
          (fun i => |x i| ^ (2 * (σ i).1 + 1))
          (fun i => S ^ (2 * (σ i).1 + 1))
          (fun i _ => pow_nonneg (abs_nonneg _) _)
          (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hxi_le x i) _)
      have h3 : S ^ d * (∏ i ∈ Finset.univ.erase k, S ^ (2 * (σ i).1 + 1)) ≤
          S ^ (2 * (σ k).1 + 1) * (∏ i ∈ Finset.univ.erase k, S ^ (2 * (σ i).1 + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hS1 hd)
          (Finset.prod_nonneg fun i _ => pow_nonneg (by linarith) _)
      rw [Finset.mul_prod_erase Finset.univ (fun i => S ^ (2 * (σ i).1 + 1)) (Finset.mem_univ k),
        Finset.prod_pow_eq_pow_sum Finset.univ, hsum_odd σ] at h3
      exact le_trans (mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => pow_nonneg (abs_nonneg _) _)
        (pow_nonneg (by linarith) _)) h3
    have hfun_det : (fun u : ℝ => weylDelta N (Function.update x k u)) =
        fun u => ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (u ^ (2 * (σ k).1 + 1) * ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)) := by
      funext u
      rw [weylDelta_eq_det, ← Matrix.det_transpose, Matrix.det_apply']
      apply Finset.sum_congr rfl; intro σ _
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      congr 1; apply Finset.prod_congr rfl; intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hd1_eq : deriv (fun u => weylDelta N (Function.update x k u)) =
        fun s => ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (((2 * (σ k).1 + 1 : ℕ) : ℝ) * s ^ (2 * (σ k).1) *
              ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)) := by
      funext s; rw [hfun_det]
      exact (HasDerivAt.fun_sum (u := Finset.univ)
        (fun σ _ => by
          simpa using ((hasDerivAt_pow (2 * (σ k).1 + 1) s).mul_const
            (∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1))).const_mul
              ((Equiv.Perm.sign σ : ℤ) : ℝ))).deriv
    have hd2_eq : deriv (deriv (fun u => weylDelta N (Function.update x k u))) (x k) =
        ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (((2 * (σ k).1 + 1 : ℕ) : ℝ) * ((2 * (σ k).1 : ℕ) : ℝ) *
              x k ^ (2 * (σ k).1 - 1) *
              ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)) := by
      rw [hd1_eq]
      exact (HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun σ (s : ℝ) => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (((2 * (σ k).1 + 1 : ℕ) : ℝ) * s ^ (2 * (σ k).1) *
            ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)))
        (A' := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (((2 * (σ k).1 + 1 : ℕ) : ℝ) * ((2 * (σ k).1 : ℕ) : ℝ) *
            x k ^ (2 * (σ k).1 - 1) *
            ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1)))
        (fun σ _ => by
          have hp := ((hasDerivAt_pow (2 * (σ k).1) (x k)).const_mul
            ((2 * (σ k).1 + 1 : ℕ) : ℝ)).mul_const
              (∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1))
          refine (hp.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr_deriv ?_; ring)).deriv
    refine ⟨?_, ?_, ?_⟩
    · rw [show weylDelta N x = (fun u => weylDelta N (Function.update x k u)) (x k) by simp, hfun_det]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle : ∀ σ : Equiv.Perm (Fin N),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) * (x k ^ (2 * (σ k).1 + 1) *
            ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1))| ≤
          ((2 * N + 1 : ℝ) ^ 2) * S ^ (N * N) := by
        intro σ
        simp only [abs_mul, Finset.abs_prod, abs_pow]
        have hsgn : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsgn, one_mul]
        have h1 : (1 : ℝ) ≤ (2 * (N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
        exact le_trans (hprod_le σ (2 * (σ k).1 + 1) le_rfl)
          (le_mul_of_one_le_left (pow_nonneg (by linarith) _) h1)
      calc
        _ ≤ ∑ _σ : Equiv.Perm (Fin N), ((2 * N + 1 : ℝ) ^ 2) * S ^ (N * N) :=
            Finset.sum_le_sum fun σ _ => hle σ
        _ = Cw * S ^ (N * N) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, Cw]; ring
    · rw [hd1_eq]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle : ∀ σ : Equiv.Perm (Fin N),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) * (((2 * (σ k).1 + 1 : ℕ) : ℝ) * x k ^ (2 * (σ k).1) *
            ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1))| ≤
          ((2 * N + 1 : ℝ) ^ 2) * S ^ (N * N) := by
        intro σ
        simp only [abs_mul, Finset.abs_prod, abs_pow]
        have hsgn : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsgn, one_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
        have hcoef : ((2 * (σ k).1 + 1 : ℕ) : ℝ) ≤ (2 * N + 1 : ℝ) ^ 2 := by
          have hlt : 2 * (σ k).1 + 1 ≤ 2 * N + 1 := by have := (σ k).2; omega
          have h1 : ((2 * (σ k).1 + 1 : ℕ) : ℝ) ≤ (2 * N + 1 : ℝ) := by exact_mod_cast hlt
          nlinarith
        exact mul_le_mul hcoef (hprod_le σ (2 * (σ k).1) (by omega))
          (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Finset.prod_nonneg fun i _ => pow_nonneg (abs_nonneg _) _))
          (by positivity)
      calc
        _ ≤ ∑ _σ : Equiv.Perm (Fin N), ((2 * N + 1 : ℝ) ^ 2) * S ^ (N * N) :=
            Finset.sum_le_sum fun σ _ => hle σ
        _ = Cw * S ^ (N * N) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, Cw]; ring
    · rw [hd2_eq]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle : ∀ σ : Equiv.Perm (Fin N),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) * (((2 * (σ k).1 + 1 : ℕ) : ℝ) * ((2 * (σ k).1 : ℕ) : ℝ) *
            x k ^ (2 * (σ k).1 - 1) * ∏ i ∈ Finset.univ.erase k, x i ^ (2 * (σ i).1 + 1))| ≤
          ((2 * N + 1 : ℝ) ^ 2) * S ^ (N * N) := by
        intro σ
        simp only [abs_mul, Finset.abs_prod, abs_pow]
        have hsgn : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsgn, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
        have hcoef : ((2 * (σ k).1 + 1 : ℕ) : ℝ) * ((2 * (σ k).1 : ℕ) : ℝ) ≤ (2 * N + 1 : ℝ) ^ 2 := by
          have hlt1 : 2 * (σ k).1 + 1 ≤ 2 * N + 1 := by have := (σ k).2; omega
          have hlt2 : 2 * (σ k).1 ≤ 2 * N + 1 := by have := (σ k).2; omega
          have h1 : ((2 * (σ k).1 + 1 : ℕ) : ℝ) ≤ 2 * N + 1 := by exact_mod_cast hlt1
          have h2 : ((2 * (σ k).1 : ℕ) : ℝ) ≤ 2 * N + 1 := by exact_mod_cast hlt2
          nlinarith
        have hre : ((2 * (σ k).1 + 1 : ℕ) : ℝ) * ((2 * (σ k).1 : ℕ) : ℝ) * |x k| ^ (2 * (σ k).1 - 1) *
            (∏ i ∈ Finset.univ.erase k, |x i| ^ (2 * (σ i).1 + 1)) =
            (((2 * (σ k).1 + 1 : ℕ) : ℝ) * ((2 * (σ k).1 : ℕ) : ℝ)) *
            (|x k| ^ (2 * (σ k).1 - 1) * ∏ i ∈ Finset.univ.erase k, |x i| ^ (2 * (σ i).1 + 1)) := by ring
        rw [hre]
        exact mul_le_mul hcoef (hprod_le σ (2 * (σ k).1 - 1) (by omega))
          (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Finset.prod_nonneg fun i _ => pow_nonneg (abs_nonneg _) _))
          (by positivity)
      calc
        _ ≤ ∑ _σ : Equiv.Perm (Fin N), ((2 * N + 1 : ℝ) ^ 2) * S ^ (N * N) :=
            Finset.sum_le_sum fun σ _ => hle σ
        _ = Cw * S ^ (N * N) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, Cw]; ring
  -- Bounds on |heatSlice|, |∂_k heatSlice|, |∂_k^2 heatSlice|
  let A1 : ℝ := (1 + M) / t
  let A2 : ℝ := (2 * (1 + M ^ 2)) / t ^ 2 + 1 / t
  let C : ℝ := max K0 (Cw * K0 * (1 + 2 * A1 + A2 + 2))
  have hC1 : K0 ≤ C := le_max_left _ _
  have hC2 : Cw * K0 * (1 + 2 * A1 + A2 + 2) ≤ C := le_max_right _ _
  have hf0_bd_all : ∀ x : Fin N → ℝ,
      |heatSlice N y t x| ≤ K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
    intro x; unfold heatSlice heatAvg
    calc
      |∫ O, heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1))|
          ≤ ∫ O, |heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose)| ∂(haarSO (2 * N + 1)) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _O, K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) ∂(haarSO (2 * N + 1)) := by
            apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _)
            refine Filter.Eventually.of_forall fun O => ?_
            dsimp only
            rw [abs_of_nonneg (hK_nonneg x O)]; exact hK_le x O
      _ = K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by simp
  refine ⟨C, le_trans hK0_pos.le (le_max_left _ _), ?_, fun x k => ?_⟩
  · intro x
    have hE : 0 ≤ Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := Real.exp_nonneg _
    unfold heatU; rw [abs_mul]
    calc
      |weylDelta N x| * |heatSlice N y t x|
          ≤ |weylDelta N x| * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)) :=
            mul_le_mul_of_nonneg_left (hf0_bd_all x) (abs_nonneg _)
      _ = K0 * |weylDelta N x| * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by ring
      _ ≤ C * |weylDelta N x| * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hE
            exact mul_le_mul_of_nonneg_right hC1 (abs_nonneg _)
  set S := 1 + ∑ i : Fin N, x i ^ 2
  have hS1 : 1 ≤ S := h1S_ge1 x
  have hE : 0 ≤ Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := Real.exp_nonneg _
  have hf0_bd := hf0_bd_all x
  have hf1_bd : |deriv (fun u => heatSlice N y t (Function.update x k u)) (x k)| ≤
      A1 * S * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)) := by
    rw [(hasDerivAt_heatSlice_coord N y t ht x k).deriv]
    calc
      |∫ O, -((x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) / t) *
          heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1))|
          ≤ ∫ O, |-((x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) / t) *
              heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose)| ∂(haarSO (2 * N + 1)) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _O, A1 * S * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)) ∂(haarSO (2 * N + 1)) := by
            apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _)
            refine Filter.Eventually.of_forall fun O => ?_
            dsimp only
            rw [abs_mul, abs_neg, abs_div, abs_of_pos ht, abs_of_nonneg (hK_nonneg x O)]
            have hsub : |x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k| ≤ (1 + M) * S := by
              have h1 := abs_sub (x k) (cartanProj N (O.1 * blockSkew N y * O.1.transpose) k)
              have h2 := hxi_le x k
              have h3 := hM O k
              nlinarith
            have hdiv : |x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k| / t ≤ A1 * S := by
              simp only [A1]; rw [mul_comm ((1 + M) / t), ← mul_div_assoc, mul_comm S]
              exact div_le_div_of_nonneg_right hsub ht.le
            exact mul_le_mul hdiv (hK_le x O) (hK_nonneg x O) (by positivity)
      _ = A1 * S * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)) := by simp
  have hf2_bd : |deriv (deriv (fun u => heatSlice N y t (Function.update x k u))) (x k)| ≤
      A2 * S ^ 2 * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)) := by
    rw [(hasDerivAt_heatSlice_coord2 N y t ht x k).deriv]
    calc
      |∫ O, ((x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 / t ^ 2 - 1 / t) *
          heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1))|
          ≤ ∫ O, |((x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 / t ^ 2 - 1 / t) *
              heatKernel N t (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose)| ∂(haarSO (2 * N + 1)) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _O, A2 * S ^ 2 * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)) ∂(haarSO (2 * N + 1)) := by
            apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _)
            refine Filter.Eventually.of_forall fun O => ?_
            dsimp only
            rw [abs_mul, abs_of_nonneg (hK_nonneg x O)]
            have hcoef : |(x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 / t ^ 2 - 1 / t| ≤
                A2 * S ^ 2 := by
              have htri := abs_sub ((x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 / t ^ 2) (1 / t)
              have ha1 : |(x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 / t ^ 2| =
                  (x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 / t ^ 2 :=
                abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg t))
              have ha2 : |1 / t| = 1 / t := abs_of_pos (by positivity)
              rw [ha1, ha2] at htri
              have hsq : (x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 ≤
                  2 * (1 + M ^ 2) * S ^ 2 := by
                have hxk : x k ^ 2 ≤ S ^ 2 := by
                  have h1 : x k ^ 2 ≤ S := by
                    have := Finset.single_le_sum (f := fun i : Fin N => x i ^ 2)
                      (fun i _ => sq_nonneg (x i)) (Finset.mem_univ k)
                    linarith
                  nlinarith
                have hck : (cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 ≤ M ^ 2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM O k) 2
                have hMS : M ^ 2 ≤ M ^ 2 * S ^ 2 := le_mul_of_one_le_right (sq_nonneg M) (by nlinarith)
                nlinarith [sq_nonneg (x k + cartanProj N (O.1 * blockSkew N y * O.1.transpose) k)]
              have h1 : (x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 / t ^ 2 ≤
                  (2 * (1 + M ^ 2)) / t ^ 2 * S ^ 2 := by
                rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsq (sq_nonneg t)
              have h2 : 1 / t ≤ (1 / t) * S ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
              simp only [A2]; linarith
            exact mul_le_mul hcoef (hK_le x O) (hK_nonneg x O) (by positivity)
      _ = A2 * S ^ 2 * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)) := by simp
  rcases hweyl_bds x k with ⟨hw0, hw1, hw2⟩
  refine ⟨?_, ?_⟩
  · -- First derivative of heatU by product rule
    have hprod1 : deriv (fun u => heatU N y t (Function.update x k u)) (x k) =
        deriv (fun u => weylDelta N (Function.update x k u)) (x k) * heatSlice N y t x +
        weylDelta N x * deriv (fun u => heatSlice N y t (Function.update x k u)) (x k) := by
      have hw_d : HasDerivAt (fun u => weylDelta N (Function.update x k u))
          (deriv (fun u => weylDelta N (Function.update x k u)) (x k)) (x k) := by
        have hdiff : DifferentiableAt ℝ (fun u => weylDelta N (Function.update x k u)) (x k) := by
          unfold weylDelta vandermondeProd
          have hup : ∀ i : Fin N, DifferentiableAt ℝ (fun u : ℝ => Function.update x k u i) (x k) := fun i => by
            by_cases hik : i = k
            · subst hik; simp [Function.update_self]
            · simp [Function.update_of_ne hik]
          have hfinprod_d : ∀ (s : Finset (Fin N)) (g : Fin N → ℝ → ℝ),
              (∀ i ∈ s, DifferentiableAt ℝ (g i) (x k)) →
              DifferentiableAt ℝ (fun u => ∏ i ∈ s, g i u) (x k) := by
            intro s g hg
            induction s using Finset.cons_induction with
            | empty => simp [differentiableAt_const]
            | cons a s ha ih =>
              simp_rw [Finset.prod_cons]
              exact (hg a (Finset.mem_cons_self a s)).mul
                (ih fun i hi => hg i (Finset.mem_cons_of_mem hi))
          exact (hfinprod_d Finset.univ (fun i u => Function.update x k u i) fun i _ => hup i).mul
            (hfinprod_d Finset.univ (fun i u => ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
                (Function.update x k u j ^ 2 - Function.update x k u i ^ 2)) fun i _ =>
              hfinprod_d (Finset.univ.filter (fun j : Fin N => i < j))
                (fun j u => Function.update x k u j ^ 2 - Function.update x k u i ^ 2) fun j _ =>
                ((hup j).pow 2).sub ((hup i).pow 2))
        exact hdiff.hasDerivAt
      have hf_d : HasDerivAt (fun u => heatSlice N y t (Function.update x k u))
          (deriv (fun u => heatSlice N y t (Function.update x k u)) (x k)) (x k) :=
        (hasDerivAt_heatSlice_coord N y t ht x k).deriv ▸ hasDerivAt_heatSlice_coord N y t ht x k
      have hm := hw_d.mul hf_d
      change deriv ((fun u => weylDelta N (Function.update x k u)) *
        (fun u => heatSlice N y t (Function.update x k u))) (x k) = _
      simpa only [Function.update_eq_self] using hm.deriv
    rw [hprod1]
    have htri := abs_add_le
      (deriv (fun u => weylDelta N (Function.update x k u)) (x k) * heatSlice N y t x)
      (weylDelta N x * deriv (fun u => heatSlice N y t (Function.update x k u)) (x k))
    rw [abs_mul, abs_mul] at htri
    have ht1 : |deriv (fun u => weylDelta N (Function.update x k u)) (x k)| * |heatSlice N y t x| ≤
        Cw * K0 * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
      have hpow : S ^ (N * N) ≤ S ^ (N * N + 2) := pow_le_pow_right₀ hS1 (by omega)
      have h1 := mul_le_mul hw1 hf0_bd (abs_nonneg _) (by positivity)
      calc
        _ ≤ Cw * S ^ (N * N) * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)) := h1
        _ = Cw * K0 * S ^ (N * N) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by ring
        _ ≤ Cw * K0 * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ hE
              exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have ht2 : |weylDelta N x| * |deriv (fun u => heatSlice N y t (Function.update x k u)) (x k)| ≤
        Cw * K0 * A1 * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
      have hpow : S ^ (N * N) * S ≤ S ^ (N * N + 2) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hS1 (by omega)
      have h1 := mul_le_mul hw0 hf1_bd (abs_nonneg _) (by positivity)
      calc
        _ ≤ Cw * S ^ (N * N) * (A1 * S * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2))) := h1
        _ = Cw * K0 * A1 * (S ^ (N * N) * S) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by ring
        _ ≤ Cw * K0 * A1 * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ hE
              exact mul_le_mul_of_nonneg_left hpow (by positivity)
    calc
      _ ≤ Cw * K0 * (1 + A1) * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by linarith
      _ ≤ C * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hE
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
            have hA20 : 0 ≤ A2 := by positivity
            have hA10 : 0 ≤ A1 := by positivity
            nlinarith
  · -- Second derivative of heatU by heatU_coord_deriv2_eq
    rw [heatU_coord_deriv2_eq N y t ht x k]
    have htri1 := abs_add_le
      (deriv (deriv (fun u => weylDelta N (Function.update x k u))) (x k) * heatSlice N y t x +
        2 * deriv (fun u => weylDelta N (Function.update x k u)) (x k) *
          deriv (fun u => heatSlice N y t (Function.update x k u)) (x k))
      (weylDelta N x * deriv (deriv (fun u => heatSlice N y t (Function.update x k u))) (x k))
    have htri2 := abs_add_le
      (deriv (deriv (fun u => weylDelta N (Function.update x k u))) (x k) * heatSlice N y t x)
      (2 * deriv (fun u => weylDelta N (Function.update x k u)) (x k) *
        deriv (fun u => heatSlice N y t (Function.update x k u)) (x k))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at htri2
    rw [abs_mul] at htri1
    have ht1 : |deriv (deriv (fun u => weylDelta N (Function.update x k u))) (x k)| * |heatSlice N y t x| ≤
        Cw * K0 * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
      have hpow : S ^ (N * N) ≤ S ^ (N * N + 2) := pow_le_pow_right₀ hS1 (by omega)
      have h1 := mul_le_mul hw2 hf0_bd (abs_nonneg _) (by positivity)
      calc
        _ ≤ Cw * S ^ (N * N) * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)) := h1
        _ = Cw * K0 * S ^ (N * N) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by ring
        _ ≤ Cw * K0 * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ hE
              exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have ht2 : 2 * |deriv (fun u => weylDelta N (Function.update x k u)) (x k)| *
        |deriv (fun u => heatSlice N y t (Function.update x k u)) (x k)| ≤
        Cw * K0 * (2 * A1) * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
      have hpow : S ^ (N * N) * S ≤ S ^ (N * N + 2) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hS1 (by omega)
      have h1 := mul_le_mul hw1 hf1_bd (abs_nonneg _) (by positivity)
      calc
        _ ≤ 2 * (Cw * S ^ (N * N) * (A1 * S * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2)))) := by
              nlinarith
        _ = Cw * K0 * (2 * A1) * (S ^ (N * N) * S) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by ring
        _ ≤ Cw * K0 * (2 * A1) * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ hE
              exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have ht3 : |weylDelta N x| * |deriv (deriv (fun u => heatSlice N y t (Function.update x k u))) (x k)| ≤
        Cw * K0 * A2 * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
      have hpow : S ^ (N * N) * S ^ 2 = S ^ (N * N + 2) := by rw [← pow_add]
      have h1 := mul_le_mul hw0 hf2_bd (abs_nonneg _) (by positivity)
      calc
        _ ≤ Cw * S ^ (N * N) * (A2 * S ^ 2 * (K0 * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2))) := h1
        _ = Cw * K0 * A2 * (S ^ (N * N) * S ^ 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by ring
        _ = Cw * K0 * A2 * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by rw [hpow]
    calc
      _ ≤ Cw * K0 * (1 + 2 * A1 + A2) * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
            linarith
      _ ≤ C * S ^ (N * N + 2) * Real.exp (-(1 / (4 * t)) * ∑ i : Fin N, x i ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hE
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
            have hA20 : 0 ≤ A2 := by positivity
            have hA10 : 0 ≤ A1 := by positivity
            nlinarith

/-- Twice integration by parts in coordinate `k` for `e^{-i⟨ξ,x⟩} ∂_k^2 u(t, x)` on `ℝ^N`. -/
private lemma heatU_fourier_ibp (N : ℕ) (ξ y : Fin N → ℝ) (t : ℝ) (ht : 0 < t) (k : Fin N) :
    (∫ x : Fin N → ℝ,
      Complex.exp (-Complex.I * (∑ i : Fin N, ξ i * x i : ℝ)) *
        Complex.ofReal (deriv (deriv (fun u => heatU N y t (Function.update x k u))) (x k))) =
    -((ξ k : ℂ) ^ 2) *
      ∫ x : Fin N → ℝ,
        Complex.exp (-Complex.I * (∑ i : Fin N, ξ i * x i : ℝ)) * (heatU N y t x : ℂ) := by
  cases N with
  | zero => exact Fin.elim0 k
  | succ n =>
    rcases heatU_deriv_bounds (n + 1) y t ht with ⟨C, hC0, hC0_bd, hC⟩
    -- 1D integration by parts along u ↦ Fin.insertNth k u x'
    have h1d : ∀ x' : Fin n → ℝ,
        (∫ u : ℝ,
          Complex.exp (-Complex.I * (ξ k * u : ℝ)) *
            Complex.ofReal (deriv (deriv (fun v =>
              heatU (n + 1) y t (Function.update (Fin.insertNth (α := fun _ => ℝ) k u x') k v))) u)) =
        -((ξ k : ℂ) ^ 2) *
          ∫ u : ℝ,
            Complex.exp (-Complex.I * (ξ k * u : ℝ)) *
              (heatU (n + 1) y t (Fin.insertNth (α := fun _ => ℝ) k u x') : ℂ) := by
      intro x'
      let ins : ℝ → Fin (n + 1) → ℝ := fun u => Fin.insertNth (α := fun _ => ℝ) k u x'
      let f : ℝ → ℝ := fun u => heatU (n + 1) y t (ins u)
      have hf_up : ∀ u v : ℝ, Function.update (ins u) k v = ins v := by
        intro u v; ext i
        by_cases hik : i = k
        · subst hik; simp [ins]
        · rcases Fin.exists_succAbove_eq hik with ⟨j, rfl⟩
          simp [ins]
      have hderiv_eq : ∀ u : ℝ,
          deriv (deriv (fun v => heatU (n + 1) y t (Function.update (ins u) k v))) u =
          deriv (deriv f) u := by
        intro u; simp_rw [hf_up u]; rfl
      have hins_k : ∀ u : ℝ, ins u k = u := fun u => by simp [ins]
      simp_rw [show ∀ u, Fin.insertNth (α := fun _ => ℝ) k u x' = ins u from fun _ => rfl, hderiv_eq]
      have hfinprod_c2 : ∀ (s : Finset (Fin (n + 1))) (g : Fin (n + 1) → ℝ → ℝ),
          (∀ i ∈ s, ContDiff ℝ 2 (g i)) → ContDiff ℝ 2 (fun u => ∏ i ∈ s, g i u) := by
        intro s g hg
        induction s using Finset.cons_induction with
        | empty => simp [contDiff_const]
        | cons a s ha ih =>
          simp_rw [Finset.prod_cons]
          exact (hg a (Finset.mem_cons_self a s)).mul
            (ih fun i hi => hg i (Finset.mem_cons_of_mem hi))
      have hw_c2 : ContDiff ℝ 2 (fun v => weylDelta (n + 1) (ins v)) := by
        have hcoord : ∀ i : Fin (n + 1), ContDiff ℝ 2 (fun v : ℝ => ins v i) := fun i => by
          by_cases hik : i = k
          · subst hik; simp [ins]; exact contDiff_id
          · rcases Fin.exists_succAbove_eq hik with ⟨j, rfl⟩; simp [ins]; exact contDiff_const
        unfold weylDelta vandermondeProd
        exact (hfinprod_c2 Finset.univ (fun i v => ins v i) fun i _ => hcoord i).mul
          (hfinprod_c2 Finset.univ (fun i v => ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i < j),
              (ins v j ^ 2 - ins v i ^ 2))
            fun i _ => hfinprod_c2 (Finset.univ.filter (fun j : Fin (n + 1) => i < j))
              (fun j v => ins v j ^ 2 - ins v i ^ 2)
              fun j _ => ((hcoord j).pow 2).sub ((hcoord i).pow 2))
      -- f is C^2 with HasDerivAt for f and deriv f everywhere
      have hf_d : ∀ u : ℝ, HasDerivAt f (deriv f u) u := by
        intro u
        have h1 := hasDerivAt_heatSlice_coord (n + 1) y t ht (ins u) k
        have h2 : (fun v => heatSlice (n + 1) y t (Function.update (ins u) k v)) =
            fun v => heatSlice (n + 1) y t (ins v) := funext fun v => by rw [hf_up]
        rw [h2, hins_k u] at h1
        exact ((hw_c2.differentiable (by norm_num) u).mul h1.differentiableAt).hasDerivAt
      have hf'_d : ∀ u : ℝ, HasDerivAt (deriv f) (deriv (deriv f) u) u := by
        intro u
        have h1_eq : deriv f = fun s =>
            deriv (fun v => weylDelta (n + 1) (ins v)) s *
              heatSlice (n + 1) y t (ins s) +
            weylDelta (n + 1) (ins s) *
              deriv (fun v => heatSlice (n + 1) y t (ins v)) s := by
          funext s
          have h1 := hasDerivAt_heatSlice_coord (n + 1) y t ht (ins s) k
          have h2 : (fun v => heatSlice (n + 1) y t (Function.update (ins s) k v)) =
              fun v => heatSlice (n + 1) y t (ins v) := funext fun v => by rw [hf_up]
          rw [h2, hins_k s] at h1
          exact (((hw_c2.differentiable (by norm_num) s).hasDerivAt).mul h1.differentiableAt.hasDerivAt).deriv
        have h2 : DifferentiableAt ℝ (deriv f) u := by
          rw [h1_eq]
          have hdw_diff : DifferentiableAt ℝ (deriv (fun v => weylDelta (n + 1) (ins v))) u :=
            ((hw_c2.contDiffOn.deriv_of_isOpen (m := 1) isOpen_univ (by norm_num)).differentiableOn
              (by norm_num) u (Set.mem_univ _)).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ _))
          have hf1_d := hasDerivAt_heatSlice_coord (n + 1) y t ht (ins u) k
          have hf2_d := hasDerivAt_heatSlice_coord2 (n + 1) y t ht (ins u) k
          have h2eq : (fun v => heatSlice (n + 1) y t (Function.update (ins u) k v)) =
              fun v => heatSlice (n + 1) y t (ins v) := funext fun v => by rw [hf_up]
          rw [h2eq, hins_k u] at hf1_d hf2_d
          exact (hdw_diff.mul hf1_d.differentiableAt).add
            ((hw_c2.differentiable (by norm_num) u).mul hf2_d.differentiableAt)
        exact h2.hasDerivAt
      -- 1D integrability of e^{-i ξ_k u} * f(u), f'(u), f''(u)
      have hint_1d : ∀ (g : ℝ → ℝ), Continuous g →
          (∀ u : ℝ, |g u| ≤ C * (1 + ∑ i : Fin (n + 1), (ins u i) ^ 2) ^ ((n + 1) * (n + 1) + 2) *
            Real.exp (-(1 / (4 * t)) * ∑ i : Fin (n + 1), (ins u i) ^ 2)) →
          Integrable (fun u : ℝ => Complex.exp (-Complex.I * (ξ k * u : ℝ)) * (g u : ℂ)) := by
        intro g hg hbd
        let S0 : ℝ := 1 + ∑ j : Fin n, x' j ^ 2
        have hS0 : 1 ≤ S0 := by
          linarith [Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => sq_nonneg (x' j)]
        let m := (n + 1) * (n + 1) + 2
        have hdom : Integrable (fun u : ℝ =>
            C * ((2 * S0) ^ m * (|u| ^ 0 * Real.exp (-(u - 0) ^ 2 / (2 * (2 * t)) + 0 * |u|)) +
              2 ^ m * (|u| ^ (2 * m) * Real.exp (-(u - 0) ^ 2 / (2 * (2 * t)) + 0 * |u|)))) :=
          (((integrable_real_pow_mul_exp_neg_quad (2 * t) 0 0 (by positivity) 0).const_mul _).add
            ((integrable_real_pow_mul_exp_neg_quad (2 * t) 0 0 (by positivity) (2 * m)).const_mul _)).const_mul C
        have hmeas : AEStronglyMeasurable (fun u : ℝ =>
            Complex.exp (-Complex.I * (ξ k * u : ℝ)) * (g u : ℂ)) volume :=
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
            (Complex.continuous_ofReal.comp hg)).aestronglyMeasurable
        refine hdom.mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (-Complex.I * ((ξ k * u : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [hre, Real.exp_zero, one_mul]
        have hsum_ins : (∑ i : Fin (n + 1), (ins u i) ^ 2) =
            u ^ 2 + ∑ j : Fin n, x' j ^ 2 := by
          rw [Fin.sum_univ_succAbove _ k]; simp [ins]
        have hbu := hbd u
        rw [hsum_ins] at hbu
        have hexp_le : Real.exp (-(1 / (4 * t)) * (u ^ 2 + ∑ j : Fin n, x' j ^ 2)) ≤
            Real.exp (-(u - 0) ^ 2 / (2 * (2 * t)) + 0 * |u|) := by
          apply Real.exp_le_exp.mpr
          have hsum0 : 0 ≤ ∑ j : Fin n, x' j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
          have h1 : -(1 / (4 * t)) * (u ^ 2 + ∑ j : Fin n, x' j ^ 2) ≤ -(1 / (4 * t)) * u ^ 2 := by
            nlinarith [show 0 < 1 / (4 * t) by positivity]
          calc
            _ ≤ -(1 / (4 * t)) * u ^ 2 := h1
            _ = -(u - 0) ^ 2 / (2 * (2 * t)) + 0 * |u| := by field_simp [ht.ne']; ring
        have hpow_le : (1 + (u ^ 2 + ∑ j : Fin n, x' j ^ 2)) ^ m ≤ (2 * S0) ^ m + 2 ^ m * |u| ^ (2 * m) := by
          have heqS : 1 + (u ^ 2 + ∑ j : Fin n, x' j ^ 2) = S0 + u ^ 2 := by simp [S0]; ring
          rw [heqS]
          by_cases hle : u ^ 2 ≤ S0
          · have h1 : (S0 + u ^ 2) ^ m ≤ (2 * S0) ^ m :=
              pow_le_pow_left₀ (by positivity) (by linarith) m
            linarith [mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m) (pow_nonneg (abs_nonneg u) (2 * m))]
          · have h1 : (S0 + u ^ 2) ^ m ≤ (2 * u ^ 2) ^ m :=
              pow_le_pow_left₀ (by positivity) (by linarith) m
            have h2 : (2 * u ^ 2) ^ m = 2 ^ m * |u| ^ (2 * m) := by
              rw [mul_pow, ← sq_abs u, ← pow_mul]
            rw [h2] at h1
            linarith [pow_nonneg (show 0 ≤ 2 * S0 by linarith) m]
        calc
          |g u| ≤ C * (1 + (u ^ 2 + ∑ j : Fin n, x' j ^ 2)) ^ m *
              Real.exp (-(1 / (4 * t)) * (u ^ 2 + ∑ j : Fin n, x' j ^ 2)) := hbu
          _ ≤ C * ((2 * S0) ^ m + 2 ^ m * |u| ^ (2 * m)) *
              Real.exp (-(u - 0) ^ 2 / (2 * (2 * t)) + 0 * |u|) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC0) hexp_le (Real.exp_nonneg _)
                  (mul_nonneg hC0 (by positivity))
          _ = C * ((2 * S0) ^ m * (|u| ^ 0 * Real.exp (-(u - 0) ^ 2 / (2 * (2 * t)) + 0 * |u|)) +
              2 ^ m * (|u| ^ (2 * m) * Real.exp (-(u - 0) ^ 2 / (2 * (2 * t)) + 0 * |u|))) := by
                simp only [pow_zero, one_mul]; ring
      have hf_cont : Continuous f :=
        continuous_iff_continuousAt.mpr fun u => (hf_d u).continuousAt
      have hf'_cont : Continuous (deriv f) :=
        continuous_iff_continuousAt.mpr fun u => (hf'_d u).continuousAt
      have hf''_cont : Continuous (deriv (deriv f)) := by
        have hcomp : deriv (deriv f) =
            (fun z : Fin (n + 1) → ℝ =>
              deriv (deriv (fun v => heatU (n + 1) y t (Function.update z k v))) (z k)) ∘ ins := by
          funext u; simp only [Function.comp_apply]
          rw [hins_k u, hderiv_eq u]
        rw [hcomp]
        have hins_c : Continuous ins := by
          apply continuous_pi; intro i
          by_cases hik : i = k
          · subst hik; simp [ins]; exact continuous_id
          · rcases Fin.exists_succAbove_eq hik with ⟨j, rfl⟩; simp [ins]; exact continuous_const
        exact (continuous_heatU_coord_deriv2 (n + 1) y t ht k).comp hins_c
      have hint0 : Integrable (fun u : ℝ => Complex.exp (-Complex.I * (ξ k * u : ℝ)) * (f u : ℂ)) := by
        have hweyl_poly : ∀ u : ℝ, |f u| ≤
            C * ((Nat.factorial (n + 1) : ℝ) *
              (1 + ∑ i : Fin (n + 1), (ins u i) ^ 2) ^ ((n + 1) * (n + 1))) *
            Real.exp (-(1 / (4 * t)) * ∑ i : Fin (n + 1), (ins u i) ^ 2) := by
          intro u
          have h0 := hC0_bd (ins u)
          have hW : |weylDelta (n + 1) (ins u)| ≤
              (Nat.factorial (n + 1) : ℝ) *
                (1 + ∑ i : Fin (n + 1), (ins u i) ^ 2) ^ ((n + 1) * (n + 1)) := by
            set z := ins u
            set S := 1 + ∑ i : Fin (n + 1), z i ^ 2
            rw [weylDelta_eq_det, ← Matrix.det_transpose, Matrix.det_apply']
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            have hterm : ∀ σ : Equiv.Perm (Fin (n + 1)),
                |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (n + 1), z i ^ (2 * (σ i).1 + 1)| ≤
                S ^ ((n + 1) * (n + 1)) := by
              intro σ
              simp only [abs_mul, Finset.abs_prod, abs_pow]
              have hsgn : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
                rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
              rw [hsgn, one_mul]
              have hle : (∏ i : Fin (n + 1), |z i| ^ (2 * (σ i).1 + 1)) ≤
                  ∏ i : Fin (n + 1), S ^ (2 * (σ i).1 + 1) :=
                prod_le_prod_of_nonneg Finset.univ
                  (fun i => |z i| ^ (2 * (σ i).1 + 1))
                  (fun i => S ^ (2 * (σ i).1 + 1))
                  (fun i _ => pow_nonneg (abs_nonneg _) _) (fun i _ =>
                  pow_le_pow_left₀ (abs_nonneg _) (by
                    have h1' : z i ^ 2 ≤ ∑ j : Fin (n + 1), z j ^ 2 :=
                      Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
                    have h2' : |z i| ≤ 1 + z i ^ 2 := by nlinarith [sq_nonneg (|z i| - 1), sq_abs (z i)]
                    linarith) _)
              rw [Finset.prod_pow_eq_pow_sum] at hle
              have hsum : (∑ i : Fin (n + 1), (2 * (σ i).1 + 1)) = (n + 1) * (n + 1) := by
                have hperm : (∑ i : Fin (n + 1), (2 * (σ i).1 + 1)) = ∑ j : Fin (n + 1), (2 * j.1 + 1) :=
                  Fintype.sum_equiv σ _ _ (fun _ => rfl)
                rw [hperm]
                have hrec : ∀ m : ℕ, (∑ j : Fin m, (2 * j.1 + 1)) = m * m := by
                  intro m; induction m with
                  | zero => simp
                  | succ m ih => rw [Fin.sum_univ_castSucc]; simp [ih]; ring
                exact hrec (n + 1)
              rwa [hsum] at hle
            calc
              _ ≤ ∑ _σ : Equiv.Perm (Fin (n + 1)), S ^ ((n + 1) * (n + 1)) :=
                  Finset.sum_le_sum fun σ _ => hterm σ
              _ = (Nat.factorial (n + 1) : ℝ) * S ^ ((n + 1) * (n + 1)) := by
                  simp [Finset.sum_const, Fintype.card_perm]
          calc
            |f u| ≤ C * |weylDelta (n + 1) (ins u)| *
                Real.exp (-(1 / (4 * t)) * ∑ i : Fin (n + 1), (ins u i) ^ 2) := h0
            _ ≤ C * ((Nat.factorial (n + 1) : ℝ) *
                  (1 + ∑ i : Fin (n + 1), (ins u i) ^ 2) ^ ((n + 1) * (n + 1))) *
                Real.exp (-(1 / (4 * t)) * ∑ i : Fin (n + 1), (ins u i) ^ 2) := by
                  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
                  exact mul_le_mul_of_nonneg_left hW hC0
        have hfact_pos : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) := by positivity
        have hint_scaled := hint_1d (fun u => ((Nat.factorial (n + 1) : ℝ))⁻¹ * f u)
          (continuous_const.mul hf_cont) (fun u => by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hfact_pos)]
            have hS1 : 1 ≤ 1 + ∑ i : Fin (n + 1), (ins u i) ^ 2 := by
              linarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
                sq_nonneg (ins u i)]
            have hpow : (1 + ∑ i : Fin (n + 1), (ins u i) ^ 2) ^ ((n + 1) * (n + 1)) ≤
                (1 + ∑ i : Fin (n + 1), (ins u i) ^ 2) ^ ((n + 1) * (n + 1) + 2) :=
              pow_le_pow_right₀ hS1 (by omega)
            have hu := hweyl_poly u
            have hmul := mul_le_mul_of_nonneg_left hu (inv_pos.mpr hfact_pos).le
            have hcan : ((Nat.factorial (n + 1) : ℝ))⁻¹ *
                (C * ((Nat.factorial (n + 1) : ℝ) *
                  (1 + ∑ i : Fin (n + 1), (ins u i) ^ 2) ^ ((n + 1) * (n + 1))) *
                  Real.exp (-(1 / (4 * t)) * ∑ i : Fin (n + 1), (ins u i) ^ 2)) =
                C * (1 + ∑ i : Fin (n + 1), (ins u i) ^ 2) ^ ((n + 1) * (n + 1)) *
                  Real.exp (-(1 / (4 * t)) * ∑ i : Fin (n + 1), (ins u i) ^ 2) := by
              field_simp [hfact_pos.ne']
            rw [hcan] at hmul
            exact le_trans hmul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0)
              (Real.exp_nonneg _)))
        have heq_s : (fun u : ℝ => Complex.exp (-Complex.I * (ξ k * u : ℝ)) * (f u : ℂ)) =
            fun u => ((Nat.factorial (n + 1) : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (ξ k * u : ℝ)) *
                ((((Nat.factorial (n + 1) : ℝ))⁻¹ * f u : ℝ) : ℂ)) := by
          funext u; push_cast
          have hne : ((Nat.factorial (n + 1) : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
          field_simp [hne]
        rw [heq_s]; exact hint_scaled.const_mul _
      have hint1 : Integrable (fun u : ℝ => Complex.exp (-Complex.I * (ξ k * u : ℝ)) * Complex.ofReal (deriv f u)) :=
        hint_1d (deriv f) hf'_cont (fun u => by
          have h := (hC (ins u) k).1
          simp_rw [hf_up u, hins_k u] at h; exact h)
      have hint2 : Integrable (fun u : ℝ => Complex.exp (-Complex.I * (ξ k * u : ℝ)) * Complex.ofReal (deriv (deriv f) u)) :=
        hint_1d (deriv (deriv f)) hf''_cont (fun u => by
          have h := (hC (ins u) k).2
          simp_rw [hf_up u, hins_k u] at h; exact h)
      -- Apply integral_eq_zero_of_hasDerivAt_of_integrable twice!
      have hexp_d : ∀ u : ℝ,
          HasDerivAt (fun v : ℝ => Complex.exp (-Complex.I * ((ξ k * v : ℝ) : ℂ)))
            (-Complex.I * (ξ k : ℂ) * Complex.exp (-Complex.I * ((ξ k * u : ℝ) : ℂ))) u := by
        intro u
        have hlin : HasDerivAt (fun v : ℝ => -Complex.I * ((ξ k * v : ℝ) : ℂ)) (-Complex.I * (ξ k : ℂ)) u := by
          have h1 : HasDerivAt (fun v : ℝ => ((v : ℂ))) 1 u := Complex.ofRealCLM.hasDerivAt
          have h2 : HasDerivAt (fun v : ℝ => (-Complex.I * (ξ k : ℂ)) * (v : ℂ)) (-Complex.I * (ξ k : ℂ)) u := by
            simpa using h1.const_mul (-Complex.I * (ξ k : ℂ))
          refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
          push_cast; ring
        simpa [mul_comm] using hlin.cexp
      have hibp1 : (∫ u : ℝ, Complex.exp (-Complex.I * (ξ k * u : ℝ)) * Complex.ofReal (deriv (deriv f) u)) =
          Complex.I * (ξ k : ℂ) *
            ∫ u : ℝ, Complex.exp (-Complex.I * (ξ k * u : ℝ)) * Complex.ofReal (deriv f u) := by
        have h0 : ∫ u : ℝ,
            (-Complex.I * (ξ k : ℂ) * (Complex.exp (-Complex.I * (ξ k * u : ℝ)) * Complex.ofReal (deriv f u)) +
              Complex.exp (-Complex.I * (ξ k * u : ℝ)) * Complex.ofReal (deriv (deriv f) u)) = 0 := by
          refine MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
            (f := fun u : ℝ => Complex.exp (-Complex.I * (ξ k * u : ℝ)) * Complex.ofReal (deriv f u))
            (fun u => ?_) ((hint1.const_mul _).add hint2) hint1
          have hd := (hexp_d u).mul ((hf'_d u).ofReal_comp)
          refine hd.congr_deriv ?_; ring
        rw [integral_add (hint1.const_mul _) hint2, integral_const_mul] at h0
        linear_combination h0
      have hibp2 : (∫ u : ℝ, Complex.exp (-Complex.I * (ξ k * u : ℝ)) * Complex.ofReal (deriv f u)) =
          Complex.I * (ξ k : ℂ) *
            ∫ u : ℝ, Complex.exp (-Complex.I * (ξ k * u : ℝ)) * (f u : ℂ) := by
        have h0 : ∫ u : ℝ,
            (-Complex.I * (ξ k : ℂ) * (Complex.exp (-Complex.I * (ξ k * u : ℝ)) * (f u : ℂ)) +
              Complex.exp (-Complex.I * (ξ k * u : ℝ)) * Complex.ofReal (deriv f u)) = 0 := by
          refine MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
            (f := fun u : ℝ => Complex.exp (-Complex.I * (ξ k * u : ℝ)) * (f u : ℂ))
            (fun u => ?_) ((hint0.const_mul _).add hint1) hint0
          have hd := (hexp_d u).mul ((hf_d u).ofReal_comp)
          refine hd.congr_deriv ?_; ring
        rw [integral_add (hint0.const_mul _) hint1, integral_const_mul] at h0
        linear_combination h0
      rw [hibp1, hibp2]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (ξ k : ℂ) ^ 2 * (∫ u : ℝ, Complex.exp (-Complex.I * (ξ k * u : ℝ)) * (f u : ℂ)) * hI2
    -- Lift 1D IBP to ℝ^{n+1} via volume_preserving_piFinSuccAbove + Fubini
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm
    let gL : (Fin (n + 1) → ℝ) → ℂ := fun x =>
      Complex.exp (-Complex.I * (∑ i : Fin (n + 1), ξ i * x i : ℝ)) *
        Complex.ofReal (deriv (deriv (fun u => heatU (n + 1) y t (Function.update x k u))) (x k))
    let gR : (Fin (n + 1) → ℝ) → ℂ := fun x =>
      Complex.exp (-Complex.I * (∑ i : Fin (n + 1), ξ i * x i : ℝ)) * (heatU (n + 1) y t x : ℂ)
    have hL_int : Integrable (gL ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm) := by
      rw [hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm.measurableEmbedding]
      have hdom : Integrable (fun x : Fin (n + 1) → ℝ =>
          C * ((1 + ∑ i : Fin (n + 1), x i ^ 2) ^ ((n + 1) * (n + 1) + 2) *
            Real.exp (-(1 / (4 * t)) * ∑ i : Fin (n + 1), x i ^ 2))) := by
        have hpe : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin (n + 1) → ℝ,
            (1 + ∑ i : Fin (n + 1), x i ^ 2) ^ ((n + 1) * (n + 1) + 2) *
              Real.exp (-(1 / (8 * t)) * ∑ i : Fin (n + 1), x i ^ 2) ≤ K := by
          let m := (n + 1) * (n + 1) + 2
          let α := (1 / (8 * t) : ℝ)
          have hα : 0 < α := by positivity
          have hlim : Tendsto (fun u : ℝ => (1 + u) ^ m * Real.exp (-α * u)) atTop (nhds 0) := by
            have h1' : ∀ u : ℝ, (1 + u) ^ m * Real.exp (-α * u) =
                Real.exp α * ((1 + u) ^ m * Real.exp (-α * (1 + u))) := by
              intro u; rw [← mul_assoc, mul_comm (Real.exp α), mul_assoc, ← Real.exp_add]; congr 2; ring
            simp_rw [h1']
            have h0 : Tendsto (fun v : ℝ => v ^ m * Real.exp (-α * v)) atTop (nhds 0) := by
              have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
                (tendsto_id.const_mul_atTop hα)
              have heq : (fun v : ℝ => v ^ m * Real.exp (-α * v)) =
                  fun v => (α ^ m)⁻¹ * ((α * v) ^ m * Real.exp (-(α * v))) := by
                funext v; rw [mul_pow]; have hne : α ^ m ≠ 0 := pow_ne_zero m hα.ne'
                field_simp [hne]
              rw [heq]; simpa using hl.const_mul (α ^ m)⁻¹
            simpa using (h0.comp (Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul
              (Real.exp α)
          rcases (Metric.tendsto_atTop.mp hlim 1 zero_lt_one) with ⟨R0, hR0⟩
          let R := max R0 0
          have hc : Continuous (fun u : ℝ => (1 + u) ^ m * Real.exp (-α * u)) := by fun_prop
          rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 R) hc.continuousOn with ⟨M0, hM0⟩
          refine ⟨max M0 1, le_trans zero_le_one (le_max_right _ _), fun x => ?_⟩
          set u := ∑ i : Fin (n + 1), x i ^ 2
          have hu0 : 0 ≤ u := Finset.sum_nonneg fun i _ => sq_nonneg _
          by_cases hle : u ≤ R
          · exact le_trans (le_trans (le_abs_self _) (hM0 u ⟨hu0, hle⟩)) (le_max_left M0 1)
          · have hbd := hR0 u (le_trans (le_max_left R0 0) (le_of_not_ge hle))
            rw [Real.dist_eq, sub_zero] at hbd
            exact le_trans (le_trans (le_abs_self _) hbd.le) (le_max_right M0 1)
        rcases hpe with ⟨K, hK0, hK⟩
        have hdom0 : Integrable (fun x : Fin (n + 1) → ℝ =>
            (C * K) * ((∏ i : Fin (n + 1), |x i| ^ 0) * Real.exp (-(1 / (8 * t)) * ∑ i : Fin (n + 1), x i ^ 2))) :=
          (integrable_monomial_gauss (n + 1) (1 / (8 * t)) (by positivity) (fun _ => 0)).const_mul (C * K)
        have hc : Continuous (fun x : Fin (n + 1) → ℝ =>
            C * ((1 + ∑ i : Fin (n + 1), x i ^ 2) ^ ((n + 1) * (n + 1) + 2) *
              Real.exp (-(1 / (4 * t)) * ∑ i : Fin (n + 1), x i ^ 2))) :=
          continuous_const.mul
            (((continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).pow _).mul
              (Real.continuous_exp.comp (continuous_const.mul
                (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2))))
        refine hdom0.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          have : 0 ≤ 1 + ∑ i : Fin (n + 1), x i ^ 2 := by
            linarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => sq_nonneg (x i)]
          positivity)]
        have hexp : Real.exp (-(1 / (4 * t)) * ∑ i : Fin (n + 1), x i ^ 2) =
            Real.exp (-(1 / (8 * t)) * ∑ i : Fin (n + 1), x i ^ 2) *
              Real.exp (-(1 / (8 * t)) * ∑ i : Fin (n + 1), x i ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        simp only [pow_zero, Finset.prod_const_one, one_mul]
        rw [hexp]
        have hKx := hK x
        have h1' := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hKx (Real.exp_nonneg (-(1 / (8 * t)) * ∑ i : Fin (n + 1), x i ^ 2))) hC0
        linarith
      have hmeas_L : AEStronglyMeasurable gL volume :=
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))))).mul
          (Complex.continuous_ofReal.comp (continuous_heatU_coord_deriv2 (n + 1) y t ht k))).aestronglyMeasurable
      refine hdom.mono' hmeas_L (Filter.Eventually.of_forall fun x => ?_)
      simp only [gL, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (-Complex.I * ((∑ i : Fin (n + 1), ξ i * x i : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [hre, Real.exp_zero, one_mul]
      simpa [mul_assoc] using (hC x k).2
    have hR_int : Integrable (gR ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm) := by
      rw [hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm.measurableEmbedding]
      have hdom := (integrable_weylDelta_poly_gauss (n + 1) (1 / (4 * t)) (by positivity) 0).const_mul C
      have hK_c := continuous_heatKernel_comp (n + 1) t
        ((continuous_blockSkew (n + 1)).comp continuous_fst)
        ((continuous_conj_blockSkew (n + 1) y).comp continuous_snd)
      have hU_c : Continuous (heatU (n + 1) y t) :=
        (continuous_weylDelta (n + 1)).mul (continuous_integral_haarSO _ hK_c)
      have hmeas_R : AEStronglyMeasurable gR volume :=
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))))).mul
          (Complex.continuous_ofReal.comp hU_c)).aestronglyMeasurable
      refine hdom.mono' hmeas_R (Filter.Eventually.of_forall fun x => ?_)
      simp only [gR, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (-Complex.I * ((∑ i : Fin (n + 1), ξ i * x i : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [hre, Real.exp_zero, one_mul]
      simpa only [pow_zero, mul_one, mul_assoc] using hC0_bd x
    have hL_eq : (∫ x : Fin (n + 1) → ℝ, gL x) =
        ∫ x' : Fin n → ℝ, ∫ u : ℝ,
          Complex.exp (-Complex.I * (∑ i : Fin (n + 1), ξ i * Fin.insertNth (α := fun _ => ℝ) k u x' i : ℝ)) *
            Complex.ofReal (deriv (deriv (fun v =>
              heatU (n + 1) y t (Function.update (Fin.insertNth (α := fun _ => ℝ) k u x') k v))) u) := by
      have hc := hmp.integral_comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm.measurableEmbedding gL
      rw [← hc]
      change (∫ z : ℝ × (Fin n → ℝ),
        (gL ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm) z ∂(volume.prod volume)) = _
      rw [MeasureTheory.integral_prod_symm _ hL_int]
      apply MeasureTheory.integral_congr_ae; filter_upwards with x'
      apply MeasureTheory.integral_congr_ae; filter_upwards with u
      simp only [gL, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]; rfl
    have hR_eq : (∫ x : Fin (n + 1) → ℝ, gR x) =
        ∫ x' : Fin n → ℝ, ∫ u : ℝ,
          Complex.exp (-Complex.I * (∑ i : Fin (n + 1), ξ i * Fin.insertNth (α := fun _ => ℝ) k u x' i : ℝ)) *
            (heatU (n + 1) y t (Fin.insertNth (α := fun _ => ℝ) k u x') : ℂ) := by
      have hc := hmp.integral_comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm.measurableEmbedding gR
      rw [← hc]
      change (∫ z : ℝ × (Fin n → ℝ),
        (gR ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm) z ∂(volume.prod volume)) = _
      rw [MeasureTheory.integral_prod_symm _ hR_int]
      rfl
    change (∫ x : Fin (n + 1) → ℝ, gL x) = -((ξ k : ℂ) ^ 2) * ∫ x : Fin (n + 1) → ℝ, gR x
    rw [hL_eq, hR_eq, ← integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x'
    have hsplit_exp : ∀ u : ℝ,
        Complex.exp (-Complex.I * (∑ i : Fin (n + 1), ξ i * Fin.insertNth (α := fun _ => ℝ) k u x' i : ℝ)) =
        Complex.exp (-Complex.I * (∑ j : Fin n, ξ (k.succAbove j) * x' j : ℝ)) *
          Complex.exp (-Complex.I * (ξ k * u : ℝ)) := by
      intro u
      rw [← Complex.exp_add, Fin.sum_univ_succAbove _ k]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      congr 1; push_cast; ring
    simp_rw [hsplit_exp, mul_assoc, integral_const_mul]
    rw [h1d x']; ring

/-- `heatFourier N ξ y` has zero derivative at every `t > 0`, hence is constant on `(0, ∞)`. -/
private lemma heatFourier_eq_inf (N : ℕ) (ξ y : Fin N → ℝ) (t : ℝ) (ht : 0 < t) :
    heatFourier N ξ y t =
      ((2 * Real.pi : ℂ) ^ (N * N))⁻¹ * (-Complex.I) ^ (N * N) *
        weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y := by
  have hderiv0 : ∀ s : ℝ, 0 < s → HasDerivAt (heatFourier N ξ y) 0 s := by
    intro s hs
    -- Differentiate I(r) = ∫ x, exp(-i ⟨ξ, x⟩) * heatU N y r x at r = s
    let ε : ℝ := s / 2
    have hε : 0 < ε := by positivity
    rcases exists_bound_cartanProj_conj N y with ⟨M, hM0, hM⟩
    have hr_bounds : ∀ r ∈ Metric.ball s ε, s / 2 < r ∧ r < 3 * s / 2 := by
      intro r hr
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have h1 := (abs_lt.mp hr).1; have h2 := (abs_lt.mp hr).2
      have hε_eq : ε = s / 2 := rfl
      constructor <;> linarith
    -- Uniform integrable bound on ∂_r heatU N y r x for r ∈ ball s ε
    let K1 : ℝ := (2 * Real.pi * (s / 2)) ^ (-((dimSO N : ℝ) / 2)) *
      Real.exp ((N : ℝ) * M ^ 2 / s)
    let C_dt : ℝ := K1 * ((2 * (1 + (N : ℝ) * M ^ 2) + 4 * (N : ℝ) * M ^ 2) / (2 * (s / 2) ^ 2) +
      (dimSO N : ℝ) / (2 * (s / 2)) + 2 / (2 * (s / 2) ^ 2))
    -- Wait: bound skewNormSq(B_x - O B_y Oᵀ) ≤ 2 ∑ x_i^2 + P_max on compact SO(2N+1)
    have hperp_bd : ∃ P : ℝ, 0 ≤ P ∧ ∀ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        perpNormSq N (O.1 * blockSkew N y * O.1.transpose) ≤ P := by
      have hp_c : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
          perpNormSq N (O.1 * blockSkew N y * O.1.transpose)) := by
        unfold perpNormSq
        exact continuous_skewNormSq.comp ((continuous_conj_blockSkew N y).sub
          ((continuous_blockSkew N).comp (continuous_pi fun k => continuous_cartanProj_conj N y k)))
      rcases isCompact_univ.exists_bound_of_continuousOn hp_c.continuousOn with ⟨P, hP⟩
      refine ⟨max P 0, le_max_right P 0, fun O => ?_⟩
      have h1 := hP O (Set.mem_univ O)
      rw [Real.norm_eq_abs] at h1
      exact le_trans (le_abs_self _) (le_trans h1 (le_max_left P 0))
    rcases hperp_bd with ⟨P, hP0, hP⟩
    let Bdt : ℝ := K1 * ((2 + 2 * (N : ℝ) * M ^ 2 + P) / (2 * (s / 2) ^ 2) + (dimSO N : ℝ) / s)
    have hI_d : HasDerivAt
        (fun r => ∫ x : Fin N → ℝ,
          Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) * (heatU N y r x : ℂ))
        (∫ x : Fin N → ℝ,
          Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) *
            Complex.ofReal (deriv (fun r => heatU N y r x) s)) s := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
        (F := fun r (x : Fin N → ℝ) =>
          Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) * (heatU N y r x : ℂ))
        (F' := fun r (x : Fin N → ℝ) =>
          Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) *
            Complex.ofReal (deriv (fun u => heatU N y u x) r))
        (x₀ := s) (s := Metric.ball s ε)
        (bound := fun x : Fin N → ℝ =>
          Bdt * (|weylDelta N x| * (1 + ∑ k : Fin N, x k ^ 2) ^ 1 *
            Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2)))
        (Metric.ball_mem_nhds s hε) ?_ ?_ ?_ ?_ ?_ ?_).2
      · filter_upwards [Metric.ball_mem_nhds s hε] with r hr
        have hK_c := continuous_heatKernel_comp N r
          ((continuous_blockSkew N).comp continuous_fst)
          ((continuous_conj_blockSkew N y).comp continuous_snd)
        have hU_c : Continuous (heatU N y r) :=
          (continuous_weylDelta N).mul (continuous_integral_haarSO _ hK_c)
        exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))))).mul
          (Complex.continuous_ofReal.comp hU_c)).aestronglyMeasurable
      · rcases heatU_deriv_bounds N y s hs with ⟨Cs, _hCs0, hCs0_bd, _hCs⟩
        have hdom := (integrable_weylDelta_poly_gauss N (1 / (4 * s)) (by positivity) 0).const_mul Cs
        have hK_c := continuous_heatKernel_comp N s
          ((continuous_blockSkew N).comp continuous_fst)
          ((continuous_conj_blockSkew N y).comp continuous_snd)
        have hU_c : Continuous (heatU N y s) :=
          (continuous_weylDelta N).mul (continuous_integral_haarSO _ hK_c)
        refine hdom.mono' (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))))).mul
          (Complex.continuous_ofReal.comp hU_c)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (-Complex.I * ((∑ k : Fin N, ξ k * x k : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [hre, Real.exp_zero, one_mul]
        simpa only [pow_zero, mul_one, mul_assoc] using hCs0_bd x
      · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))))).mul
          (Complex.continuous_ofReal.comp (continuous_deriv_t_heatU N y s hs))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x r hr => ?_
        rcases hr_bounds r hr with ⟨hr_lo, hr_hi⟩
        have hr_pos : 0 < r := by linarith
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (-Complex.I * ((∑ k : Fin N, ξ k * x k : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [hre, Real.exp_zero, one_mul]
        have hdt_eq : deriv (fun u => heatU N y u x) r =
            weylDelta N x * ∫ O,
              (skewNormSq (blockSkew N x - O.1 * blockSkew N y * O.1.transpose) / (2 * r ^ 2) -
                (dimSO N : ℝ) / (2 * r)) *
              heatKernel N r (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1)) := by
          unfold heatU heatSlice
          exact ((hasDerivAt_heatAvg_t N y r hr_pos (blockSkew N x)).const_mul (weylDelta N x)).deriv
        rw [hdt_eq, abs_mul]
        have hint_le : |∫ O,
            (skewNormSq (blockSkew N x - O.1 * blockSkew N y * O.1.transpose) / (2 * r ^ 2) -
              (dimSO N : ℝ) / (2 * r)) *
            heatKernel N r (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1))| ≤
            Bdt * ((1 + ∑ k : Fin N, x k ^ 2) * Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2)) := by
          calc
            _ ≤ ∫ O, |(skewNormSq (blockSkew N x - O.1 * blockSkew N y * O.1.transpose) / (2 * r ^ 2) -
                  (dimSO N : ℝ) / (2 * r)) *
                heatKernel N r (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose)| ∂(haarSO (2 * N + 1)) :=
              abs_integral_le_integral_abs
            _ ≤ ∫ _O, Bdt * ((1 + ∑ k : Fin N, x k ^ 2) *
                  Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2)) ∂(haarSO (2 * N + 1)) := by
              apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const _)
              refine Filter.Eventually.of_forall fun O => ?_
              dsimp only
              have h2pir : 0 < 2 * Real.pi * r := by positivity
              have hKnn : 0 ≤ heatKernel N r (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose) :=
                mul_nonneg (Real.rpow_pos_of_pos h2pir _).le (Real.exp_nonneg _)
              rw [abs_mul, abs_of_nonneg hKnn]
              -- Bound heatKernel N r ≤ K1 * exp(-(1/(6s)) ∑ x_k^2)
              have hKr_le : heatKernel N r (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose) ≤
                  K1 * Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2) := by
                unfold heatKernel
                rw [skewNormSq_blockSkew_sub N x (conj_blockSkew_transpose N y O)]
                have hrpow_le : (2 * Real.pi * r) ^ (-((dimSO N : ℝ) / 2)) ≤
                    (2 * Real.pi * (s / 2)) ^ (-((dimSO N : ℝ) / 2)) := by
                  rw [Real.rpow_neg h2pir.le, Real.rpow_neg (by positivity)]
                  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
                    (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by positivity))
                have hp0 : 0 ≤ perpNormSq N (O.1 * blockSkew N y * O.1.transpose) := by
                  unfold perpNormSq; apply skewNormSq_nonneg
                  rw [Matrix.transpose_sub, conj_blockSkew_transpose, blockSkew_transpose]; abel
                have hquad : (∑ k : Fin N, (x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2) +
                    perpNormSq N (O.1 * blockSkew N y * O.1.transpose) ≥
                    (1 / 2 : ℝ) * (∑ k : Fin N, x k ^ 2) - (N : ℝ) * M ^ 2 := by
                  have hsum : (∑ k : Fin N, ((1 / 2 : ℝ) * x k ^ 2 - M ^ 2)) ≤
                      ∑ k : Fin N, (x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 := by
                    apply Finset.sum_le_sum; intro k _
                    have hck : (cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 ≤ M ^ 2 := by
                      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM O k) 2
                    nlinarith [sq_nonneg (x k - 2 * cartanProj N (O.1 * blockSkew N y * O.1.transpose) k)]
                  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul] at hsum
                  linarith
                have hexp_le : Real.exp (-((∑ k : Fin N,
                    (x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2) +
                    perpNormSq N (O.1 * blockSkew N y * O.1.transpose)) / (2 * r)) ≤
                    Real.exp ((N : ℝ) * M ^ 2 / s) * Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2) := by
                  rw [← Real.exp_add]
                  apply Real.exp_le_exp.mpr
                  have hsum_nn : 0 ≤ ∑ k : Fin N, x k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
                  have h1 : -((∑ k : Fin N, (x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2) +
                      perpNormSq N (O.1 * blockSkew N y * O.1.transpose)) / (2 * r) ≤
                      (N : ℝ) * M ^ 2 / (2 * r) - (∑ k : Fin N, x k ^ 2) / (4 * r) := by
                    have hdiv := div_le_div_of_nonneg_right (neg_le_neg hquad) (by positivity : 0 ≤ 2 * r)
                    calc
                      _ ≤ -((1 / 2 : ℝ) * (∑ k : Fin N, x k ^ 2) - (N : ℝ) * M ^ 2) / (2 * r) := hdiv
                      _ = (N : ℝ) * M ^ 2 / (2 * r) - (∑ k : Fin N, x k ^ 2) / (4 * r) := by
                          field_simp [hr_pos.ne']; ring
                  have h2 : (N : ℝ) * M ^ 2 / (2 * r) ≤ (N : ℝ) * M ^ 2 / s :=
                    div_le_div_of_nonneg_left (by positivity) hs (by linarith)
                  have h3 : (1 / (6 * s)) * (∑ k : Fin N, x k ^ 2) ≤ (∑ k : Fin N, x k ^ 2) / (4 * r) := by
                    have hinv : 1 / (6 * s) ≤ (4 * r)⁻¹ := by
                      rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
                    rw [div_eq_mul_inv (∑ k : Fin N, x k ^ 2), mul_comm (1 / (6 * s))]
                    exact mul_le_mul_of_nonneg_left hinv hsum_nn
                  linarith
                calc
                  _ ≤ (2 * Real.pi * (s / 2)) ^ (-((dimSO N : ℝ) / 2)) *
                        (Real.exp ((N : ℝ) * M ^ 2 / s) * Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2)) :=
                      mul_le_mul hrpow_le hexp_le (Real.exp_nonneg _) (Real.rpow_pos_of_pos (by positivity) _).le
                  _ = K1 * Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2) := by simp [K1, mul_assoc]
              -- Bound |S/(2r^2) - d/(2r)| ≤ ((2 + 2NM^2 + P)/(2(s/2)^2) + d/s) * (1 + ∑ x_k^2)
              have hS_le : skewNormSq (blockSkew N x - O.1 * blockSkew N y * O.1.transpose) ≤
                  (2 + 2 * (N : ℝ) * M ^ 2 + P) * (1 + ∑ k : Fin N, x k ^ 2) := by
                rw [skewNormSq_blockSkew_sub N x (conj_blockSkew_transpose N y O)]
                have hsum : (∑ k : Fin N, (x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2) ≤
                    2 * (∑ k : Fin N, x k ^ 2) + 2 * (N : ℝ) * M ^ 2 := by
                  have h1 : (∑ k : Fin N, (x k - cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2) ≤
                      ∑ k : Fin N, (2 * x k ^ 2 + 2 * M ^ 2) := by
                    apply Finset.sum_le_sum; intro k _
                    have hck : (cartanProj N (O.1 * blockSkew N y * O.1.transpose) k) ^ 2 ≤ M ^ 2 := by
                      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM O k) 2
                    nlinarith [sq_nonneg (x k + cartanProj N (O.1 * blockSkew N y * O.1.transpose) k)]
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul] at h1
                  linarith
                have hsum_nn : 0 ≤ ∑ k : Fin N, x k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
                have hpO := hP O
                have hNM : 0 ≤ 2 * (N : ℝ) * M ^ 2 := by positivity
                nlinarith
              have hS_nn : 0 ≤ skewNormSq (blockSkew N x - O.1 * blockSkew N y * O.1.transpose) := by
                apply skewNormSq_nonneg
                rw [Matrix.transpose_sub, blockSkew_transpose, conj_blockSkew_transpose]; abel
              have hcoef_le : |skewNormSq (blockSkew N x - O.1 * blockSkew N y * O.1.transpose) / (2 * r ^ 2) -
                  (dimSO N : ℝ) / (2 * r)| ≤
                  ((2 + 2 * (N : ℝ) * M ^ 2 + P) / (2 * (s / 2) ^ 2) + (dimSO N : ℝ) / s) *
                    (1 + ∑ k : Fin N, x k ^ 2) := by
                have htri := abs_sub
                  (skewNormSq (blockSkew N x - O.1 * blockSkew N y * O.1.transpose) / (2 * r ^ 2))
                  ((dimSO N : ℝ) / (2 * r))
                have ha1 : |skewNormSq (blockSkew N x - O.1 * blockSkew N y * O.1.transpose) / (2 * r ^ 2)| =
                    skewNormSq (blockSkew N x - O.1 * blockSkew N y * O.1.transpose) / (2 * r ^ 2) :=
                  abs_of_nonneg (div_nonneg hS_nn (by positivity))
                have ha2 : |(dimSO N : ℝ) / (2 * r)| = (dimSO N : ℝ) / (2 * r) :=
                  abs_of_nonneg (div_nonneg (Nat.cast_nonneg (dimSO N)) (by positivity))
                rw [ha1, ha2] at htri
                have h1 : skewNormSq (blockSkew N x - O.1 * blockSkew N y * O.1.transpose) / (2 * r ^ 2) ≤
                    (2 + 2 * (N : ℝ) * M ^ 2 + P) / (2 * (s / 2) ^ 2) * (1 + ∑ k : Fin N, x k ^ 2) := by
                  rw [div_mul_eq_mul_div]
                  exact le_trans (div_le_div_of_nonneg_right hS_le (by positivity))
                    (div_le_div_of_nonneg_left (by
                      have : 0 ≤ ∑ k : Fin N, x k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
                      positivity) (by positivity) (by nlinarith))
                have h2 : (dimSO N : ℝ) / (2 * r) ≤ ((dimSO N : ℝ) / s) * (1 + ∑ k : Fin N, x k ^ 2) := by
                  have h1' : (dimSO N : ℝ) / (2 * r) ≤ (dimSO N : ℝ) / s :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs (by linarith)
                  have hS1 : 1 ≤ 1 + ∑ k : Fin N, x k ^ 2 := by
                    linarith [Finset.sum_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => sq_nonneg (x k)]
                  exact le_trans h1' (le_mul_of_one_le_right (by positivity) hS1)
                linarith
              have hmul := mul_le_mul hcoef_le hKr_le hKnn (by
                have : 0 ≤ ∑ k : Fin N, x k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
                positivity)
              linarith [show ((2 + 2 * (N : ℝ) * M ^ 2 + P) / (2 * (s / 2) ^ 2) + (dimSO N : ℝ) / s) *
                  (1 + ∑ k : Fin N, x k ^ 2) * (K1 * Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2)) =
                  Bdt * ((1 + ∑ k : Fin N, x k ^ 2) * Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2)) by
                simp only [Bdt]; ring]
            _ = Bdt * ((1 + ∑ k : Fin N, x k ^ 2) * Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2)) := by simp
        calc
          |weylDelta N x| * |∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
              (skewNormSq (blockSkew N x - O.1 * blockSkew N y * O.1.transpose) / (2 * r ^ 2) -
                (dimSO N : ℝ) / (2 * r)) *
              heatKernel N r (blockSkew N x) (O.1 * blockSkew N y * O.1.transpose) ∂(haarSO (2 * N + 1))|
            ≤ |weylDelta N x| * (Bdt * ((1 + ∑ k : Fin N, x k ^ 2) *
                Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2))) :=
              mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
          _ = Bdt * (|weylDelta N x| * (1 + ∑ k : Fin N, x k ^ 2) ^ 1 *
              Real.exp (-(1 / (6 * s)) * ∑ k : Fin N, x k ^ 2)) := by rw [pow_one]; ring
      · exact (integrable_weylDelta_poly_gauss N (1 / (6 * s)) (by positivity) 1).const_mul Bdt
      · refine Filter.Eventually.of_forall fun x r hr => ?_
        have hr_pos : 0 < r := by linarith [(hr_bounds r hr).1]
        have hd_u : HasDerivAt (fun u => heatU N y u x) (deriv (fun u => heatU N y u x) r) r := by
          unfold heatU heatSlice
          have h1 := (hasDerivAt_heatAvg_t N y r hr_pos (blockSkew N x)).const_mul (weylDelta N x)
          exact h1.deriv ▸ h1
        exact hd_u.ofReal_comp.const_mul _
    -- Substitute heatU_heat_equation and apply heatU_fourier_ibp
    have hI_val :
        (∫ x : Fin N → ℝ,
          Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) *
            Complex.ofReal (deriv (fun r => heatU N y r x) s)) =
        -((∑ k : Fin N, ξ k ^ 2 : ℝ) / 2 : ℂ) *
          ∫ x : Fin N → ℝ,
            Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) * (heatU N y s x : ℂ) := by
      have hsub : ∀ x : Fin N → ℝ,
          Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * x k : ℝ)) *
            Complex.ofReal (deriv (fun r => heatU N y r x) s) =
          ((1 / 2 : ℝ) : ℂ) * ∑ k : Fin N,
            Complex.exp (-Complex.I * (∑ i : Fin N, ξ i * x i : ℝ)) *
              Complex.ofReal (deriv (deriv (fun u => heatU N y s (Function.update x k u))) (x k)) := by
        intro x
        rw [heatU_heat_equation N y s hs x]
        push_cast
        rw [← mul_assoc, mul_comm (Complex.exp _) ((1 / 2 : ℂ)), mul_assoc,
          Finset.mul_sum (a := Complex.exp _)]
      simp_rw [hsub, integral_const_mul]
      -- Integrability of each k-th summand (follows from heatU_deriv_bounds)
      have hint_k : ∀ k : Fin N,
          Integrable (fun x : Fin N → ℝ =>
            Complex.exp (-Complex.I * (∑ i : Fin N, ξ i * x i : ℝ)) *
              Complex.ofReal (deriv (deriv (fun u => heatU N y s (Function.update x k u))) (x k))) := by
        intro k
        rcases heatU_deriv_bounds N y s hs with ⟨Cs, hCs0, _hCs0_bd, hCs⟩
        have hpe : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin N → ℝ,
            (1 + ∑ i : Fin N, x i ^ 2) ^ (N * N + 2) *
              Real.exp (-(1 / (8 * s)) * ∑ i : Fin N, x i ^ 2) ≤ K := by
          let m := N * N + 2
          let α := (1 / (8 * s) : ℝ)
          have hα : 0 < α := by positivity
          have hlim : Tendsto (fun u : ℝ => (1 + u) ^ m * Real.exp (-α * u)) atTop (nhds 0) := by
            have h1' : ∀ u : ℝ, (1 + u) ^ m * Real.exp (-α * u) =
                Real.exp α * ((1 + u) ^ m * Real.exp (-α * (1 + u))) := by
              intro u; rw [← mul_assoc, mul_comm (Real.exp α), mul_assoc, ← Real.exp_add]; congr 2; ring
            simp_rw [h1']
            have h0 : Tendsto (fun v : ℝ => v ^ m * Real.exp (-α * v)) atTop (nhds 0) := by
              have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (tendsto_id.const_mul_atTop hα)
              have heq : (fun v : ℝ => v ^ m * Real.exp (-α * v)) =
                  fun v => (α ^ m)⁻¹ * ((α * v) ^ m * Real.exp (-(α * v))) := by
                funext v; rw [mul_pow]; have hne : α ^ m ≠ 0 := pow_ne_zero m hα.ne'; field_simp [hne]
              rw [heq]; simpa using hl.const_mul (α ^ m)⁻¹
            simpa using (h0.comp (Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul
              (Real.exp α)
          rcases (Metric.tendsto_atTop.mp hlim 1 zero_lt_one) with ⟨R0, hR0⟩
          let R := max R0 0
          have hc : Continuous (fun u : ℝ => (1 + u) ^ m * Real.exp (-α * u)) := by fun_prop
          rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 R) hc.continuousOn with ⟨M0, hM0⟩
          refine ⟨max M0 1, le_trans zero_le_one (le_max_right _ _), fun x => ?_⟩
          set u := ∑ i : Fin N, x i ^ 2
          have hu0 : 0 ≤ u := Finset.sum_nonneg fun i _ => sq_nonneg _
          by_cases hle : u ≤ R
          · exact le_trans (le_trans (le_abs_self _) (hM0 u ⟨hu0, hle⟩)) (le_max_left M0 1)
          · have hbd := hR0 u (le_trans (le_max_left R0 0) (le_of_not_ge hle))
            rw [Real.dist_eq, sub_zero] at hbd
            exact le_trans (le_trans (le_abs_self _) hbd.le) (le_max_right M0 1)
        rcases hpe with ⟨K, hK0, hK⟩
        have hdom0 : Integrable (fun x : Fin N → ℝ =>
            (Cs * K) * ((∏ i : Fin N, |x i| ^ 0) * Real.exp (-(1 / (8 * s)) * ∑ i : Fin N, x i ^ 2))) :=
          (integrable_monomial_gauss N (1 / (8 * s)) (by positivity) (fun _ => 0)).const_mul (Cs * K)
        refine hdom0.mono' (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))))).mul
          (Complex.continuous_ofReal.comp (continuous_heatU_coord_deriv2 N y s hs k))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (-Complex.I * ((∑ i : Fin N, ξ i * x i : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [hre, Real.exp_zero, one_mul]
        simp only [pow_zero, Finset.prod_const_one, one_mul]
        have hexp : Real.exp (-(1 / (4 * s)) * ∑ i : Fin N, x i ^ 2) =
            Real.exp (-(1 / (8 * s)) * ∑ i : Fin N, x i ^ 2) *
              Real.exp (-(1 / (8 * s)) * ∑ i : Fin N, x i ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1' := (hCs x k).2
        rw [hexp] at h1'
        have h2' := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hK x) (Real.exp_nonneg (-(1 / (8 * s)) * ∑ i : Fin N, x i ^ 2))) hCs0
        linarith
      rw [integral_finsetSum _ (fun k _ => hint_k k)]
      simp_rw [heatU_fourier_ibp N ξ y s hs, ← Finset.sum_mul, Finset.sum_neg_distrib]
      push_cast; ring
    -- Combine product rule on exp(s ‖ξ‖^2 / 2) * I(s)
    have hexp_d : HasDerivAt (fun r : ℝ => Complex.exp ((r * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ)))
        (((∑ k : Fin N, ξ k ^ 2 : ℝ) / 2 : ℂ) *
          Complex.exp ((s * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ))) s := by
      have hlin : HasDerivAt (fun r : ℝ => ((r * (∑ k : Fin N, ξ k ^ 2) / 2 : ℝ) : ℂ))
          (((∑ k : Fin N, ξ k ^ 2 : ℝ) / 2 : ℂ)) s := by
        have h1 : HasDerivAt (fun r : ℝ => r * (∑ k : Fin N, ξ k ^ 2) / 2)
            ((∑ k : Fin N, ξ k ^ 2) / 2) s := by
          have := ((hasDerivAt_id s).mul_const (∑ k : Fin N, ξ k ^ 2)).div_const 2
          simpa using this
        simpa using h1.ofReal_comp
      simpa [mul_comm] using hlin.cexp
    rw [hI_val] at hI_d
    refine (hexp_d.mul hI_d).congr_deriv ?_
    ring
  -- Constant on (0, ∞) hence equals the t → +∞ limit
  have hconst : ∀ s : ℝ, 0 < s → heatFourier N ξ y s = heatFourier N ξ y t := by
    intro s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun u hu => (hderiv0 u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hderiv0 u hu).deriv) hs ht
  have hlim_const : Tendsto (heatFourier N ξ y) atTop (nhds (heatFourier N ξ y t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    exact (hconst s hs).symm
  exact tendsto_nhds_unique hlim_const (tendsto_heatFourier_atTop N ξ y)

private lemma blockSkew_sq_eq_diagonal (N : ℕ) (x : Fin N → ℝ) :
    blockSkew N x * blockSkew N x =
      Matrix.diagonal (fun p : Fin (2 * N + 1) =>
        if h : p.1 / 2 < N then -(x ⟨p.1 / 2, h⟩ ^ 2) else 0) := by
  ext p q
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hp : p.1 / 2 < N
  · by_cases hpe : p.1 = 2 * (p.1 / 2)
    · let i : Fin N := ⟨p.1 / 2, hp⟩
      let k0 : Fin (2 * N + 1) := ⟨2 * i.1 + 1, by omega⟩
      have hp_eq : p = ⟨2 * i.1, by omega⟩ := by ext; exact hpe
      rw [Finset.sum_eq_single k0]
      · have h1 : blockSkew N x p k0 = -x i := by
          rw [hp_eq]; exact (blockSkew_apply_pair N x i).1
        rw [h1]
        by_cases hpq : p = q
        · subst hpq
          have h2 : blockSkew N x k0 p = x i := by
            rw [hp_eq]; exact (blockSkew_apply_pair N x i).2
          rw [h2, ite_eq_left rfl, dite_eq_left hp]
          ring
        · rw [ite_eq_right hpq]
          have h2 : blockSkew N x k0 q = 0 := by
            apply blockSkew_apply_other
            rintro ⟨j, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
            · dsimp only [k0, i] at ha; omega
            · apply hpq; ext
              dsimp only [k0, i] at ha hb
              have hji : j.1 = p.1 / 2 := by omega
              omega
          rw [h2, mul_zero]
      · intro k _ hkne
        have h1 : blockSkew N x p k = 0 := by
          apply blockSkew_apply_other
          rintro ⟨j, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
          · apply hkne; ext; dsimp only [k0, i]; omega
          · omega
        rw [h1, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ k0) hnot
    · have hpo : p.1 = 2 * (p.1 / 2) + 1 := by omega
      let i : Fin N := ⟨p.1 / 2, hp⟩
      let k0 : Fin (2 * N + 1) := ⟨2 * i.1, by omega⟩
      have hp_eq : p = ⟨2 * i.1 + 1, by omega⟩ := by ext; exact hpo
      rw [Finset.sum_eq_single k0]
      · have h1 : blockSkew N x p k0 = x i := by
          rw [hp_eq]; exact (blockSkew_apply_pair N x i).2
        rw [h1]
        by_cases hpq : p = q
        · subst hpq
          have h2 : blockSkew N x k0 p = -x i := by
            rw [hp_eq]; exact (blockSkew_apply_pair N x i).1
          rw [h2, ite_eq_left rfl, dite_eq_left hp]
          ring
        · rw [ite_eq_right hpq]
          have h2 : blockSkew N x k0 q = 0 := by
            apply blockSkew_apply_other
            rintro ⟨j, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
            · apply hpq; ext
              dsimp only [k0, i] at ha hb
              have hji : j.1 = p.1 / 2 := by omega
              omega
            · dsimp only [k0, i] at ha; omega
          rw [h2, mul_zero]
      · intro k _ hkne
        have h1 : blockSkew N x p k = 0 := by
          apply blockSkew_apply_other
          rintro ⟨j, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
          · omega
          · apply hkne; ext; dsimp only [k0, i]; omega
        rw [h1, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ k0) hnot
  · have hzero : ∑ k : Fin (2 * N + 1), blockSkew N x p k * blockSkew N x k q = 0 := by
      apply Finset.sum_eq_zero; intro k _
      have h1 : blockSkew N x p k = 0 := by
        apply blockSkew_apply_other
        rintro ⟨j, ⟨ha, _⟩ | ⟨ha, _⟩⟩ <;> omega
      rw [h1, zero_mul]
    rw [hzero]
    split_ifs <;> rfl

private lemma charpoly_diagonal_eq {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.diagonal v).charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (v i)) := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  have hmat : Matrix.scalar (Fin d) Polynomial.X - Polynomial.C.mapMatrix (Matrix.diagonal v) =
      Matrix.diagonal (fun i : Fin d => Polynomial.X - Polynomial.C (v i)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hmat, Matrix.det_diagonal]

private lemma perpNormSq_conj_eq_zero (N : ℕ) (y : Fin N → ℝ)
    (hy_pos : ∀ i, 0 < y i) (hy_inj : Function.Injective y)
    (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ)
    (h0 : perpNormSq N (O.1 * blockSkew N y * O.1.transpose) = 0) :
    ∃ w : WeylBN N, cartanProj N (O.1 * blockSkew N y * O.1.transpose) = weylAct w y := by
  set A := O.1 * blockSkew N y * O.1.transpose
  set c := cartanProj N A
  have hA_skew : A.transpose = -A := conj_blockSkew_transpose N y O
  have hdiff_skew : (A - blockSkew N c).transpose = -(A - blockSkew N c) := by
    rw [Matrix.transpose_sub, hA_skew, blockSkew_transpose]; abel
  have hA_eq : A = blockSkew N c := sub_eq_zero.mp ((skewNormSq_eq_zero_iff hdiff_skew).mp h0)
  let dc : Fin (2 * N + 1) → ℝ := fun p => if h : p.1 / 2 < N then -(c ⟨p.1 / 2, h⟩ ^ 2) else 0
  let dy : Fin (2 * N + 1) → ℝ := fun p => if h : p.1 / 2 < N then -(y ⟨p.1 / 2, h⟩ ^ 2) else 0
  have hO_orth : O.1.transpose * O.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using O.2.1.1
  have hAA : A * A = O.1 * Matrix.diagonal dy * O.1.transpose := by
    calc
      A * A = (O.1 * blockSkew N y * O.1.transpose) * (O.1 * blockSkew N y * O.1.transpose) := rfl
      _ = O.1 * blockSkew N y * (O.1.transpose * O.1) * blockSkew N y * O.1.transpose := by
        simp only [Matrix.mul_assoc]
      _ = O.1 * (blockSkew N y * blockSkew N y) * O.1.transpose := by
        rw [hO_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = O.1 * Matrix.diagonal dy * O.1.transpose := by
        rw [blockSkew_sq_eq_diagonal]
  have hchar : (Matrix.diagonal dc).charpoly = (Matrix.diagonal dy).charpoly := by
    calc
      (Matrix.diagonal dc).charpoly = (blockSkew N c * blockSkew N c).charpoly := by
        rw [blockSkew_sq_eq_diagonal]
      _ = (A * A).charpoly := by rw [← hA_eq]
      _ = ((O.1 * Matrix.diagonal dy) * O.1.transpose).charpoly := by rw [hAA]
      _ = (O.1.transpose * (O.1 * Matrix.diagonal dy)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (Matrix.diagonal dy).charpoly := by rw [← Matrix.mul_assoc, hO_orth, Matrix.one_mul]
  rw [charpoly_diagonal_eq, charpoly_diagonal_eq] at hchar
  have hex : ∀ j : Fin N, ∃ i : Fin N, c i ^ 2 = y j ^ 2 := by
    intro j
    have hev := congrArg (Polynomial.eval (-(y j ^ 2))) hchar
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    have hrhs : (∏ p : Fin (2 * N + 1), (-(y j ^ 2) - dy p)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨2 * j.1, by omega⟩ : Fin (2 * N + 1))) ?_
      have hj1 : (2 * j.1) / 2 < N := by omega
      have hsub : (⟨(2 * j.1) / 2, hj1⟩ : Fin N) = j := by ext; dsimp only; omega
      simp only [dy, dite_eq_left hj1, hsub, sub_self]
    rw [hrhs] at hev
    rcases Finset.prod_eq_zero_iff.mp hev with ⟨p, _, hp0⟩
    by_cases hp : p.1 / 2 < N
    · refine ⟨⟨p.1 / 2, hp⟩, ?_⟩
      simp only [dc, dite_eq_left hp] at hp0
      linarith
    · exfalso
      simp only [dc, dite_eq_right hp, sub_zero, neg_eq_zero] at hp0
      exact (hy_pos j).ne' (sq_eq_zero_iff.mp hp0)
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h12
    have hsq : y j₁ ^ 2 = y j₂ ^ 2 := by rw [← hf j₁, h12, hf j₂]
    exact hy_inj ((sq_eq_sq₀ (hy_pos j₁).le (hy_pos j₂).le).mp hsq)
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let ε : Fin N → Bool := fun i => decide (c i < 0)
  refine ⟨(ε, σ), ?_⟩
  funext i
  have hsq : c i ^ 2 = y (σ⁻¹ i) ^ 2 := by
    have h1 := hf (σ⁻¹ i)
    have h2 : f (σ⁻¹ i) = i := Equiv.apply_symm_apply σ i
    rw [h2] at h1
    exact h1
  have hpos : 0 < y (σ⁻¹ i) := hy_pos (σ⁻¹ i)
  unfold weylAct
  simp only [ε]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos_c | hneg_c
  · split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> linarith
  · split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> linarith

private lemma weylAct_injective (N : ℕ) (y : Fin N → ℝ)
    (hy_pos : ∀ i, 0 < y i) (hy_inj : Function.Injective y) :
    Function.Injective (fun w : WeylBN N => weylAct w y) := by
  intro w₁ w₂ h
  have hperm : w₁.2 = w₂.2 := by
    have hinv : w₁.2⁻¹ = w₂.2⁻¹ := by
      ext i
      have hi := congrFun h i
      have habs := congrArg abs hi
      unfold weylAct at habs
      rw [abs_mul, abs_mul] at habs
      have hs1 : |(if w₁.1 i then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
      have hs2 : |(if w₂.1 i then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
      rw [hs1, hs2, one_mul, one_mul, abs_of_pos (hy_pos _), abs_of_pos (hy_pos _)] at habs
      exact congrArg Fin.val (hy_inj habs)
    exact inv_injective hinv
  have hsign : w₁.1 = w₂.1 := by
    funext i
    have hi := congrFun h i
    unfold weylAct at hi
    dsimp only at hi
    rw [hperm] at hi
    have hne : y (w₂.2⁻¹ i) ≠ 0 := (hy_pos _).ne'
    have h1 : (if w₁.1 i then (-1 : ℝ) else 1) = (if w₂.1 i then (-1 : ℝ) else 1) :=
      mul_right_cancel₀ hne hi
    cases h1b : w₁.1 i <;> cases h2b : w₂.1 i <;>
      simp only [h1b, h2b, ↓reduceIte, Bool.false_eq_true] at h1 <;>
      first | rfl | norm_num at h1
  exact Prod.ext hsign hperm

private lemma dist_weylAct {N : ℕ} (w : WeylBN N) (x z : Fin N → ℝ) :
    dist (weylAct w x) (weylAct w z) = dist x z := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    rw [Real.dist_eq]
    have h1 : weylAct w x i - weylAct w z i =
        (if w.1 i then (-1 : ℝ) else 1) * (x (w.2⁻¹ i) - z (w.2⁻¹ i)) := by
      unfold weylAct; ring
    rw [h1, abs_mul]
    have hs : |(if w.1 i then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rw [hs, one_mul, ← Real.dist_eq]
    exact dist_le_pi_dist x z (w.2⁻¹ i)
  · rw [dist_pi_le_iff dist_nonneg]
    intro j
    have h1 : weylAct w x (w.2 j) - weylAct w z (w.2 j) =
        (if w.1 (w.2 j) then (-1 : ℝ) else 1) * (x j - z j) := by
      unfold weylAct
      have hinv : w.2⁻¹ (w.2 j) = j := Equiv.symm_apply_apply w.2 j
      rw [hinv]
      ring
    have hs : |(if w.1 (w.2 j) then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    have heq : dist (x j) (z j) = dist (weylAct w x (w.2 j)) (weylAct w z (w.2 j)) := by
      rw [Real.dist_eq, Real.dist_eq, h1, abs_mul, hs, one_mul]
    rw [heq]
    exact dist_le_pi_dist (weylAct w x) (weylAct w z) (w.2 j)

private lemma weylDelta_ne_zero_of_pos_inj {N : ℕ} {x : Fin N → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_inj : Function.Injective x) :
    weylDelta N x ≠ 0 := by
  unfold weylDelta
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hx_pos i).ne') ?_
  refine vandermondeProd_ne_zero ?_
  intro i j hij
  exact hx_inj ((sq_eq_sq₀ (hx_pos i).le (hx_pos j).le).mp hij)

private lemma weylSum_eq_det_sin (N : ℕ) (ξ y : Fin N → ℝ) :
    (∑ w : WeylBN N, weylSignC w *
      Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * weylAct w y k : ℝ))) =
      (-2 * Complex.I) ^ N *
        Complex.ofReal (Matrix.det (Matrix.of fun i j : Fin N => Real.sin (ξ i * y j))) := by
  rw [Fintype.sum_prod_type_right]
  have hinner : ∀ σ : Equiv.Perm (Fin N),
      (∑ ε : Fin N → Bool, weylSignC (ε, σ) *
        Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * weylAct (ε, σ) y k : ℝ))) =
      (-2 * Complex.I) ^ N *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin N, (Real.sin (ξ k * y (σ⁻¹ k)) : ℂ)) := by
    intro σ
    have hterm : ∀ ε : Fin N → Bool,
        weylSignC (ε, σ) *
          Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * weylAct (ε, σ) y k : ℝ)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin N, ((if ε k then (-1 : ℂ) else 1) *
            Complex.exp (-Complex.I * ((if ε k then (-1 : ℂ) else 1) * (ξ k * y (σ⁻¹ k) : ℝ)))) := by
      intro ε
      unfold weylSignC weylAct
      have hexp : Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * ((if ε k then (-1 : ℝ) else 1) * y (σ⁻¹ k)) : ℝ)) =
          ∏ k : Fin N, Complex.exp (-Complex.I * ((if ε k then (-1 : ℂ) else 1) * (ξ k * y (σ⁻¹ k) : ℝ))) := by
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        cases ε k <;> simp
      rw [hexp, Finset.prod_mul_distrib]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hps : (∑ ε : Fin N → Bool, ∏ k : Fin N,
        ((if ε k then (-1 : ℂ) else 1) *
          Complex.exp (-Complex.I * ((if ε k then (-1 : ℂ) else 1) * (ξ k * y (σ⁻¹ k) : ℝ))))) =
        ∏ k : Fin N, ∑ b : Bool,
          ((if b then (-1 : ℂ) else 1) *
            Complex.exp (-Complex.I * ((if b then (-1 : ℂ) else 1) * (ξ k * y (σ⁻¹ k) : ℝ)))) :=
      (Fintype.prod_sum fun k (b : Bool) => (if b then (-1 : ℂ) else 1) *
        Complex.exp (-Complex.I * ((if b then (-1 : ℂ) else 1) * (ξ k * y (σ⁻¹ k) : ℝ)))).symm
    rw [hps]
    have hbool : ∀ k : Fin N,
        (∑ b : Bool, (if b then (-1 : ℂ) else 1) *
          Complex.exp (-Complex.I * ((if b then (-1 : ℂ) else 1) * (ξ k * y (σ⁻¹ k) : ℝ)))) =
        (-2 * Complex.I) * (Real.sin (ξ k * y (σ⁻¹ k)) : ℂ) := by
      intro k
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [Complex.ofReal_sin, Complex.sin]
      have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp
      field_simp [hne]
      rw [Complex.I_sq]
      ring
    simp_rw [hbool, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  have hcast : Complex.ofReal (Matrix.det (Matrix.of fun i j : Fin N => Real.sin (ξ i * y j))) =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ k : Fin N, (Real.sin (ξ (σ k) * y k) : ℂ) := by
    rw [Matrix.det_apply]
    push_cast
    apply Finset.sum_congr rfl; intro σ _
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hcast]
  apply Finset.sum_congr rfl; intro σ _
  congr 1
  exact (Equiv.prod_comp σ (fun k : Fin N => (Real.sin (ξ k * y (σ⁻¹ k)) : ℂ))).symm.trans
    (Finset.prod_congr rfl fun k _ => by
      have hinv : σ⁻¹ (σ k) = k := Equiv.symm_apply_apply σ k
      rw [hinv])

private lemma det_sin_eq_harishChandraH (N : ℕ) (ξ y : Fin N → ℝ)
    (hξ : ∀ i, 0 ≤ ξ i) (hy : ∀ j, 0 ≤ y j) :
    Matrix.det (Matrix.of fun i j : Fin N => Real.sin (ξ i * y j)) =
      weylDelta N ξ * weylDelta N y *
        (∏ l : Fin N, ((-1 : ℝ) ^ l.1 / (Nat.factorial (2 * l.1 + 1) : ℝ))) *
        harishChandraH N (fun i => ξ i ^ 2) (fun j => y j ^ 2) 1 := by
  have hmat : (Matrix.of fun i j : Fin N => Real.sin (ξ i * y j)) =
      Matrix.diagonal ξ *
        (Matrix.of fun i j : Fin N => sincJ0 (1 * Real.sqrt (ξ i ^ 2 * y j ^ 2))) *
        Matrix.diagonal y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, one_mul]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hξ i), Real.sqrt_sq (hy j)]
    unfold sincJ0
    by_cases h0 : ξ i * y j = 0
    · rw [ite_eq_left h0, h0, Real.sin_zero]; linarith
    · rw [ite_eq_right h0]
      have h1 : ξ i * (Real.sin (ξ i * y j) / (ξ i * y j)) * y j =
          (ξ i * y j) * Real.sin (ξ i * y j) / (ξ i * y j) := by ring
      rw [h1, mul_div_cancel_left₀ _ h0]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  rw [det_sincJ0_eq_cauchy_binet N (fun i => ξ i ^ 2) (fun j => y j ^ 2) 1
    (fun i => sq_nonneg _) (fun j => sq_nonneg _)]
  unfold weylDelta
  simp only [one_pow]
  ring

/-- `t → 0⁺` Laplace-type ratio limit for the orbital heat integral around the Weyl orbit of a
regular point `y`. -/
private lemma tendsto_heatFourier_ratio_zero (N : ℕ) (y : Fin N → ℝ)
    (hy_pos : ∀ i, 0 < y i) (hy_inj : Function.Injective y) :
    ∃ Z : ℝ → ℝ, (∀ t > 0, 0 < Z t) ∧
      ∀ ξ : Fin N → ℝ,
        Tendsto (fun t : ℝ =>
          ((Z t : ℂ))⁻¹ *
            ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
              Complex.exp (-(perpNormSq N (O.1 * blockSkew N y * O.1.transpose) / (2 * t) : ℝ) -
                Complex.I * (∑ k : Fin N, ξ k * cartanProj N (O.1 * blockSkew N y * O.1.transpose) k : ℝ)) *
              weylDeltaC N (fun k => (cartanProj N (O.1 * blockSkew N y * O.1.transpose) k : ℂ) -
                Complex.I * t * ξ k)
            ∂(haarSO (2 * N + 1)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (weylDeltaC N (fun k => (y k : ℂ)) *
            ∑ w : WeylBN N, weylSignC w *
              Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * weylAct w y k : ℝ)))) := by
  have _ : (haarSO (2 * N + 1)).IsHaarMeasure := by unfold haarSO; infer_instance
  let cO : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → Fin N → ℝ :=
    fun O => cartanProj N (O.1 * blockSkew N y * O.1.transpose)
  let pO : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℝ :=
    fun O => perpNormSq N (O.1 * blockSkew N y * O.1.transpose)
  have hcO_cont : Continuous cO := continuous_pi fun k => continuous_cartanProj_conj N y k
  have hpO_cont : Continuous pO := by
    have h1 : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
        O.1 * blockSkew N y * O.1.transpose - blockSkew N (cO O)) :=
      (continuous_conj_blockSkew N y).sub ((continuous_blockSkew N).comp hcO_cont)
    exact continuous_skewNormSq.comp h1
  have hpO_nn : ∀ O, 0 ≤ pO O := fun O => by
    apply skewNormSq_nonneg
    rw [Matrix.transpose_sub, conj_blockSkew_transpose, blockSkew_transpose]; abel
  have hcO_one : cO 1 = y := by
    simp only [cO, OneMemClass.coe_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      cartanProj_blockSkew]
  have hpO_one : pO 1 = 0 := by
    change perpNormSq N ((1 : Matrix _ _ ℝ) * blockSkew N y * (1 : Matrix _ _ ℝ).transpose) = 0
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, perpNormSq,
      cartanProj_blockSkew, sub_self, skewNormSq, skewInner, Matrix.trace_zero,
      mul_zero]
  have hcO_weyl : ∀ (w : WeylBN N) (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ),
      cO (weylMat N w * O) = weylAct w (cO O) := by
    intro w O
    have hmul : (weylMat N w * O).1 * blockSkew N y * (weylMat N w * O).1.transpose =
        (weylMat N w).1 * (O.1 * blockSkew N y * O.1.transpose) * (weylMat N w).1.transpose := by
      simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    change cartanProj N ((weylMat N w * O).1 * blockSkew N y * (weylMat N w * O).1.transpose) = _
    rw [hmul, weylMat_cartanProj N w (conj_blockSkew_transpose N y O)]
  have hpO_weyl : ∀ (w : WeylBN N) (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ),
      pO (weylMat N w * O) = pO O := by
    intro w O
    have hmul : (weylMat N w * O).1 * blockSkew N y * (weylMat N w * O).1.transpose =
        (weylMat N w).1 * (O.1 * blockSkew N y * O.1.transpose) * (weylMat N w).1.transpose := by
      simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    change perpNormSq N ((weylMat N w * O).1 * blockSkew N y * (weylMat N w * O).1.transpose) = _
    rw [hmul, weylMat_perpNormSq N w (conj_blockSkew_transpose N y O)]
  -- Choose separation radius δ₀ > 0 so balls around Weyl images of y are pairwise disjoint
  let S_ne : Finset (WeylBN N × WeylBN N) :=
    Finset.univ.filter (fun p : WeylBN N × WeylBN N => p.1 ≠ p.2)
  let δ₀ : ℝ :=
    (1 / 3 : ℝ) * (if h : S_ne.Nonempty then
      S_ne.inf' h (fun p => dist (weylAct p.1 y) (weylAct p.2 y)) else 1)
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    split_ifs with h
    · refine mul_pos (by norm_num) ?_
      rw [Finset.lt_inf'_iff]
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact dist_pos.mpr (fun heq => hne (weylAct_injective N y hy_pos hy_inj heq))
    · norm_num
  have hδ₀_sep : ∀ w₁ w₂ : WeylBN N, w₁ ≠ w₂ → 2 * δ₀ < dist (weylAct w₁ y) (weylAct w₂ y) := by
    intro w₁ w₂ hne
    have hmem : (w₁, w₂) ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hneS : S_ne.Nonempty := ⟨(w₁, w₂), hmem⟩
    have hle : S_ne.inf' hneS (fun p => dist (weylAct p.1 y) (weylAct p.2 y)) ≤
        dist (weylAct w₁ y) (weylAct w₂ y) := Finset.inf'_le _ hmem
    have hpos : 0 < S_ne.inf' hneS (fun p => dist (weylAct p.1 y) (weylAct p.2 y)) := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      exact dist_pos.mpr (fun heq => (Finset.mem_filter.mp hp).2 (weylAct_injective N y hy_pos hy_inj heq))
    dsimp only [δ₀]
    rw [dite_eq_left hneS]
    linarith
  let w_id : WeylBN N := (fun _ => false, 1)
  have hw_id_act : weylAct w_id y = y := by funext i; simp [weylAct, w_id]
  let V : WeylBN N → Set (Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) :=
    fun w => {O | dist (cO O) (weylAct w y) < δ₀}
  have hV_open : ∀ w, IsOpen (V w) := fun w =>
    isOpen_lt (hcO_cont.dist continuous_const) continuous_const
  have hV_meas : ∀ w, MeasurableSet (V w) := fun w => (hV_open w).measurableSet
  have hV_disj : Pairwise (fun w₁ w₂ => Disjoint (V w₁) (V w₂)) := by
    intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro O h1 h2
    change dist (cO O) (weylAct w₁ y) < δ₀ at h1
    change dist (cO O) (weylAct w₂ y) < δ₀ at h2
    have htri := dist_triangle (weylAct w₁ y) (cO O) (weylAct w₂ y)
    rw [dist_comm (weylAct w₁ y) (cO O)] at htri
    linarith [hδ₀_sep w₁ w₂ hne]
  have hV_pre : ∀ w : WeylBN N, (fun O => weylMat N w * O) ⁻¹' (V w) = V w_id := by
    intro w; ext O
    simp only [Set.mem_preimage, V, Set.mem_ofPred_eq, hcO_weyl, hw_id_act, dist_weylAct]
  have h1_mem_Vid : (1 : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) ∈ V w_id := by
    simp only [V, Set.mem_ofPred_eq, hcO_one, hw_id_act, dist_self, hδ₀_pos]
  let Z : ℝ → ℝ := fun t => ∫ O in V w_id, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1))
  -- Lower bound on Z t from any threshold η > 0
  have hZ_lower : ∀ η : ℝ, 0 < η → ∃ m : ℝ, 0 < m ∧
      ∀ t : ℝ, 0 < t → m * Real.exp (-η / (8 * t)) ≤ Z t := by
    intro η hη
    let W : Set (Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) :=
      V w_id ∩ {O | pO O < η / 4}
    have hW_open : IsOpen W := (hV_open w_id).inter (isOpen_lt hpO_cont continuous_const)
    have hW_ne : W.Nonempty := ⟨1, h1_mem_Vid, by simp only [Set.mem_ofPred_eq, hpO_one]; linarith⟩
    have hW_pos_enn : 0 < haarSO (2 * N + 1) W := hW_open.measure_pos (haarSO (2 * N + 1)) hW_ne
    have hW_fin : haarSO (2 * N + 1) W ≠ ⊤ := measure_ne_top _ _
    let m : ℝ := (haarSO (2 * N + 1) W).toReal
    have hm_pos : 0 < m := ENNReal.toReal_pos hW_pos_enn.ne' hW_fin
    refine ⟨m, hm_pos, fun t ht => ?_⟩
    have hint_V : IntegrableOn (fun O => Real.exp (-pO O / (2 * t))) (V w_id) (haarSO (2 * N + 1)) :=
      (Real.continuous_exp.comp ((hpO_cont.neg).div_const (2 * t))).continuousOn.integrableOn_compact
        isCompact_univ |>.mono_set (Set.subset_univ _)
    calc
      m * Real.exp (-η / (8 * t))
        = ∫ _O in W, Real.exp (-η / (8 * t)) ∂(haarSO (2 * N + 1)) := by
          rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ ∫ O in W, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (hint_V.mono_set Set.inter_subset_left) hW_open.measurableSet fun O hO => ?_
          apply Real.exp_le_exp.mpr
          have h1 : pO O < η / 4 := hO.2
          have h2 : -η / (8 * t) = -(η / 4) / (2 * t) := by ring
          rw [h2]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ Z t := setIntegral_mono_set hint_V
          (Filter.Eventually.of_forall fun O => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall Set.inter_subset_left)
  have hZ_pos : ∀ t > 0, 0 < Z t := fun t ht => by
    rcases hZ_lower 1 zero_lt_one with ⟨m, hm, hbd⟩
    exact lt_of_lt_of_le (mul_pos hm (Real.exp_pos _)) (hbd t ht)
  -- Universal exponential tail decay on any compact set where pO > 0
  have htail_zero : ∀ K : Set (Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ),
      IsCompact K → (∀ O ∈ K, 0 < pO O) →
      Tendsto (fun t : ℝ => (Z t)⁻¹ * ∫ O in K, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro K hK_comp hK_pos
    by_cases hKne : K.Nonempty
    · rcases hK_comp.exists_isMinOn hKne hpO_cont.continuousOn with ⟨O₀, hO₀_mem, hO₀_min⟩
      let η : ℝ := pO O₀
      have hη : 0 < η := hK_pos O₀ hO₀_mem
      rcases hZ_lower η hη with ⟨m, hm, hZ_bd⟩
      have hbound : ∀ t : ℝ, 0 < t →
          0 ≤ (Z t)⁻¹ * ∫ O in K, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) ∧
          (Z t)⁻¹ * ∫ O in K, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) ≤
            m⁻¹ * Real.exp (-(3 * η / 8) * t⁻¹) := by
        intro t ht
        have hint_K : IntegrableOn (fun O => Real.exp (-pO O / (2 * t))) K (haarSO (2 * N + 1)) :=
          (Real.continuous_exp.comp ((hpO_cont.neg).div_const (2 * t))).continuousOn.integrableOn_compact hK_comp
        have hnum_nn : 0 ≤ ∫ O in K, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) :=
          setIntegral_nonneg hK_comp.isClosed.measurableSet fun O _ => (Real.exp_pos _).le
        have hnum_le : ∫ O in K, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) ≤
            Real.exp (-η / (2 * t)) := by
          calc
            ∫ O in K, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1))
              ≤ ∫ _O in K, Real.exp (-η / (2 * t)) ∂(haarSO (2 * N + 1)) := by
                refine setIntegral_mono_on hint_K (integrableOn_const (by simp))
                  hK_comp.isClosed.measurableSet fun O hO => Real.exp_le_exp.mpr ?_
                exact div_le_div_of_nonneg_right (neg_le_neg (hO₀_min hO)) (by positivity)
            _ = (haarSO (2 * N + 1) K).toReal * Real.exp (-η / (2 * t)) := by
                rw [setIntegral_const, smul_eq_mul]; rfl
            _ ≤ 1 * Real.exp (-η / (2 * t)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                have hle : haarSO (2 * N + 1) K ≤ 1 := by
                  calc
                    haarSO (2 * N + 1) K ≤ haarSO (2 * N + 1) Set.univ :=
                      measure_mono (Set.subset_univ K)
                    _ = 1 := measure_univ
                exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
            _ = Real.exp (-η / (2 * t)) := one_mul _
        refine ⟨mul_nonneg (inv_nonneg.mpr (hZ_pos t ht).le) hnum_nn, ?_⟩
        have hZinv : (Z t)⁻¹ ≤ (m * Real.exp (-η / (8 * t)))⁻¹ :=
          inv_anti₀ (mul_pos hm (Real.exp_pos _)) (hZ_bd t ht)
        calc
          (Z t)⁻¹ * ∫ O in K, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1))
            ≤ (m * Real.exp (-η / (8 * t)))⁻¹ * Real.exp (-η / (2 * t)) :=
              mul_le_mul hZinv hnum_le hnum_nn (inv_nonneg.mpr (mul_pos hm (Real.exp_pos _)).le)
          _ = m⁻¹ * Real.exp (-(3 * η / 8) * t⁻¹) := by
              rw [mul_inv, mul_assoc, ← Real.exp_neg, ← Real.exp_add]
              congr 2; field_simp [ht.ne']; ring
      have htop : Tendsto (fun t : ℝ => m⁻¹ * Real.exp (-(3 * η / 8) * t⁻¹))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hinv : Tendsto (fun t : ℝ => t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
          tendsto_inv_nhdsGT_zero
        have hneg : Tendsto (fun t : ℝ => -(3 * η / 8) * t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
          have h1 := hinv.const_mul_atTop (show (0 : ℝ) < 3 * η / 8 by positivity)
          exact (Filter.tendsto_neg_atTop_atBot.comp h1).congr (fun t => by dsimp only [Function.comp_apply]; ring)
        simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul m⁻¹
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (eventually_nhdsWithin_of_forall fun t ht => (hbound t ht).1)
        (eventually_nhdsWithin_of_forall fun t ht => (hbound t ht).2)
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      simp only [Measure.restrict_empty, integral_zero_measure, mul_zero]
      exact tendsto_const_nhds
  refine ⟨Z, hZ_pos, fun ξ => ?_⟩
  let gW : WeylBN N → ℝ → (Fin N → ℝ) → ℂ := fun w t c =>
    Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * weylAct w c k : ℝ)) *
      weylDeltaC N (fun k => (weylAct w c k : ℂ) - Complex.I * t * ξ k)
  let F : ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → ℂ := fun t O =>
    Complex.exp (-(pO O / (2 * t) : ℝ) - Complex.I * (∑ k : Fin N, ξ k * cO O k : ℝ)) *
      weylDeltaC N (fun k => (cO O k : ℂ) - Complex.I * t * ξ k)
  have hF_split : ∀ t O, F t O = ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * gW w_id t (cO O) := by
    intro t O
    simp only [F, gW, weylAct, w_id, Bool.false_eq_true, ↓reduceIte, one_mul, inv_one,
      Equiv.Perm.coe_one, id_eq]
    rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hF_weyl : ∀ w t O,
      F t (weylMat N w * O) = ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * gW w t (cO O) := by
    intro w t O
    simp only [F, gW, hpO_weyl, hcO_weyl]
    rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hcont_gW : ∀ w : WeylBN N, Continuous (fun p : ℝ × (Fin N → ℝ) => gW w p.1 p.2) := by
    intro w
    have hw_cont : ∀ k : Fin N, Continuous (fun p : ℝ × (Fin N → ℝ) => weylAct w p.2 k) := fun k =>
      continuous_const.mul ((continuous_apply (w.2⁻¹ k)).comp continuous_snd)
    refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun k _ => continuous_const.mul (hw_cont k))))).mul ?_
    unfold weylDeltaC
    refine (continuous_finsetProd _ fun k _ =>
      (Complex.continuous_ofReal.comp (hw_cont k)).sub
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)).mul
      (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
        (((Complex.continuous_ofReal.comp (hw_cont j)).sub
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)).pow 2).sub
        (((Complex.continuous_ofReal.comp (hw_cont i)).sub
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)).pow 2))
  have hF_cont : ∀ t : ℝ, Continuous (F t) := fun t => by
    have heq : F t = fun O => ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * gW w_id t (cO O) :=
      funext (hF_split t)
    rw [heq]
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((hpO_cont.neg).div_const (2 * t)))).mul
      ((hcont_gW w_id).comp (continuous_const.prodMk hcO_cont))
  -- Uniform bound on ‖gW w t (cO O)‖ for t ∈ [0, 1] and all O ∈ SO(2N+1)
  have hgW_bound : ∀ w : WeylBN N, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        ‖gW w t (cO O)‖ ≤ C := by
    intro w
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ))) :=
      isCompact_Icc.prod isCompact_univ
    have hc : Continuous (fun p : ℝ × Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
        gW w p.1 (cO p.2)) := (hcont_gW w).comp (continuous_fst.prodMk (hcO_cont.comp continuous_snd))
    rcases hcomp.exists_bound_of_continuousOn hc.continuousOn with ⟨C, hC⟩
    exact ⟨max C 0, le_max_right _ _, fun t ht O => le_trans (hC (t, O) ⟨ht, Set.mem_univ O⟩) (le_max_left _ _)⟩
  -- Decompose SO(2N+1) = (⋃ w, V w) ∪ (⋃ w, V w)ᶜ
  let U_all : Set (Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) := ⋃ w : WeylBN N, V w
  have hU_open : IsOpen U_all := isOpen_iUnion hV_open
  have hKout_comp : IsCompact U_allᶜ := hU_open.isClosed_compl.isCompact
  have hKout_pos : ∀ O ∈ U_allᶜ, 0 < pO O := by
    intro O hO
    by_contra hle
    push Not at hle
    have h0 : pO O = 0 := le_antisymm hle (hpO_nn O)
    rcases perpNormSq_conj_eq_zero N y hy_pos hy_inj O h0 with ⟨w, hw⟩
    apply hO
    refine Set.mem_iUnion.mpr ⟨w, ?_⟩
    simp only [V, Set.mem_ofPred_eq, cO, hw, dist_self, hδ₀_pos]
  -- Step 1: outside tail → 0
  have hlim_out : Tendsto (fun t : ℝ =>
      ((Z t : ℂ))⁻¹ * ∫ O in U_allᶜ, F t O ∂(haarSO (2 * N + 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rcases hgW_bound w_id with ⟨C0, hC0, hC0_bd⟩
    refine squeeze_zero_norm' ?_ ((htail_zero U_allᶜ hKout_comp hKout_pos).const_mul C0 |>.trans (by simp))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hZ_pos t ht.1)]
    have h1 : ‖∫ O in U_allᶜ, F t O ∂(haarSO (2 * N + 1))‖ ≤
        ∫ O in U_allᶜ, C0 * Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ((hF_cont t).norm.continuousOn.integrableOn_compact hKout_comp)
        (((Real.continuous_exp.comp ((hpO_cont.neg).div_const (2 * t))).const_mul C0).continuousOn.integrableOn_compact hKout_comp)
        hKout_comp.isClosed.measurableSet fun O _ => ?_
      rw [hF_split, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC0_bd t ⟨ht.1.le, ht.2.le⟩ O) (Real.exp_pos _).le
    rw [integral_const_mul] at h1
    calc
      (Z t)⁻¹ * ‖∫ O in U_allᶜ, F t O ∂(haarSO (2 * N + 1))‖
        ≤ (Z t)⁻¹ * (C0 * ∫ O in U_allᶜ, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hZ_pos t ht.1).le)
      _ = C0 * ((Z t)⁻¹ * ∫ O in U_allᶜ, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1))) := by ring
  -- Step 2: each Weyl piece w converges to gW w 0 y = weylDeltaC N y * weylSignC w * exp(-i ⟨ξ, w·y⟩)
  have hlim_piece : ∀ w : WeylBN N,
      Tendsto (fun t : ℝ => ((Z t : ℂ))⁻¹ * ∫ O in V w, F t O ∂(haarSO (2 * N + 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (gW w 0 y)) := by
    intro w
    have hshift : ∀ t : ℝ,
        ∫ O in V w, F t O ∂(haarSO (2 * N + 1)) =
          ∫ O in V w_id, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * gW w t (cO O) ∂(haarSO (2 * N + 1)) := by
      intro t
      rw [← integral_indicator (hV_meas w)]
      rw [← integral_mul_left_eq_self (fun O => (V w).indicator (F t) O) (weylMat N w)]
      have hind : (fun O => (V w).indicator (F t) (weylMat N w * O)) =
          (V w_id).indicator (fun O => ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * gW w t (cO O)) := by
        funext O
        by_cases hO : O ∈ V w_id
        · have hmem : weylMat N w * O ∈ V w := by rw [← Set.mem_preimage, hV_pre w]; exact hO
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hO, hF_weyl]
        · have hnot : weylMat N w * O ∉ V w := by rw [← Set.mem_preimage, hV_pre w]; exact hO
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hO]
      rw [hind, integral_indicator (hV_meas w_id)]
    simp_rw [hshift]
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- Continuity of gW w at (0, y)
    have hcont_at : ContinuousAt (fun p : ℝ × (Fin N → ℝ) => gW w p.1 p.2) (0, y) :=
      (hcont_gW w).continuousAt
    rcases Metric.continuousAt_iff.mp hcont_at (ε / 2) (by linarith) with ⟨δ1, hδ1_pos, hδ1⟩
    let δ : ℝ := min (min δ1 δ₀) 1
    have hδ_pos : 0 < δ := lt_min (lt_min hδ1_pos hδ₀_pos) zero_lt_one
    have hδ_le1 : δ ≤ δ1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le0 : δ ≤ δ₀ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_le_one : δ ≤ 1 := min_le_right _ _
    let Aδ : Set (Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) :=
      V w_id ∩ {O | dist (cO O) y < δ}
    let Bδ : Set (Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) :=
      V w_id ∩ {O | δ ≤ dist (cO O) y}
    let Kδ : Set (Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) :=
      {O | dist (cO O) y ≤ δ₀ ∧ δ ≤ dist (cO O) y}
    have hAδ_meas : MeasurableSet Aδ :=
      (hV_meas w_id).inter (isOpen_lt (hcO_cont.dist continuous_const) continuous_const).measurableSet
    have hBδ_meas : MeasurableSet Bδ :=
      (hV_meas w_id).inter (isClosed_le continuous_const (hcO_cont.dist continuous_const)).measurableSet
    have hKδ_comp : IsCompact Kδ :=
      ((isClosed_le (hcO_cont.dist continuous_const) continuous_const).inter
        (isClosed_le continuous_const (hcO_cont.dist continuous_const))).isCompact
    have hKδ_pos : ∀ O ∈ Kδ, 0 < pO O := by
      intro O hO
      by_contra hle
      push Not at hle
      have h0 : pO O = 0 := le_antisymm hle (hpO_nn O)
      rcases perpNormSq_conj_eq_zero N y hy_pos hy_inj O h0 with ⟨w', hw'⟩
      rcases hO with ⟨hO1, hO2⟩
      by_cases hw'id : w' = w_id
      · subst hw'id
        have hdist0 : dist (cO O) y = 0 := by simp [cO, hw', hw_id_act]
        linarith
      · have hsep := hδ₀_sep w' w_id hw'id
        rw [hw_id_act] at hsep
        have heq : cO O = weylAct w' y := hw'
        rw [heq] at hO1
        linarith
    rcases hgW_bound w with ⟨Cw, hCw, hCw_bd⟩
    let M : ℝ := Cw + ‖gW w 0 y‖ + 1
    have hM_pos : 0 < M := by positivity
    have htail_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (Z t)⁻¹ * ∫ O in Kδ, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) < ε / (2 * M) := by
      have hlim := htail_zero Kδ hKδ_comp hKδ_pos
      have hball := Metric.tendsto_nhds.mp hlim (ε / (2 * M)) (by positivity)
      filter_upwards [hball] with t ht
      rw [Real.dist_eq, sub_zero] at ht
      exact lt_of_le_of_lt (le_abs_self _) ht
    filter_upwards [Ioo_mem_nhdsGT hδ_pos, htail_ev] with t ht htail
    have ht_pos : 0 < t := ht.1
    have ht_lt_δ : t < δ := ht.2
    have ht_le1 : t ≤ 1 := le_trans ht_lt_δ.le hδ_le_one
    have hZ_eq : ((Z t : ℂ))⁻¹ * ∫ O in V w_id, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * gW w 0 y
        ∂(haarSO (2 * N + 1)) = gW w 0 y := by
      rw [integral_mul_const, integral_complex_ofReal]
      change ((Z t : ℂ))⁻¹ * ((Z t : ℂ) * gW w 0 y) = gW w 0 y
      have hZne : (Z t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hZ_pos t ht_pos).ne'
      rw [← mul_assoc, inv_mul_cancel₀ hZne, one_mul]
    rw [dist_eq_norm]
    have hdiff_eq :
        ((Z t : ℂ))⁻¹ * (∫ O in V w_id, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * gW w t (cO O)
          ∂(haarSO (2 * N + 1))) - gW w 0 y =
        ((Z t : ℂ))⁻¹ * ∫ O in V w_id, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y)
          ∂(haarSO (2 * N + 1)) := by
      conv_lhs => rw [← hZ_eq]
      rw [← mul_sub]
      congr 1
      have hi1 : IntegrableOn (fun O => ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * gW w t (cO O))
          (V w_id) (haarSO (2 * N + 1)) :=
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((hpO_cont.neg).div_const (2 * t)))).mul
          ((hcont_gW w).comp (continuous_const.prodMk hcO_cont))).continuousOn.integrableOn_compact isCompact_univ |>.mono_set
          (Set.subset_univ _)
      have hi2 : IntegrableOn (fun O => ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * gW w 0 y)
          (V w_id) (haarSO (2 * N + 1)) :=
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((hpO_cont.neg).div_const (2 * t)))).mul
          continuous_const).continuousOn.integrableOn_compact isCompact_univ |>.mono_set (Set.subset_univ _)
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun (hV_meas w_id) fun O _ => ?_
      ring
    rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hZ_pos t ht_pos)]
    have hV_union : V w_id = Aδ ∪ Bδ := by
      ext O; simp only [Aδ, Bδ, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hO; rcases lt_or_ge (dist (cO O) y) δ with hlt | hge
        · exact Or.inl ⟨hO, hlt⟩
        · exact Or.inr ⟨hO, hge⟩
      · rintro (⟨hO, _⟩ | ⟨hO, _⟩) <;> exact hO
    have hAB_disj : Disjoint Aδ Bδ := by
      rw [Set.disjoint_left]; intro O hA hB
      have h1 : dist (cO O) y < δ := hA.2
      have h2 : δ ≤ dist (cO O) y := hB.2
      linarith
    have hdiff_int : IntegrableOn
        (fun O => ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y))
        (V w_id) (haarSO (2 * N + 1)) :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((hpO_cont.neg).div_const (2 * t)))).mul
        (((hcont_gW w).comp (continuous_const.prodMk hcO_cont)).sub continuous_const)).continuousOn.integrableOn_compact
        isCompact_univ |>.mono_set (Set.subset_univ _)
    rw [hV_union, setIntegral_union hAB_disj hBδ_meas (hdiff_int.mono_set Set.inter_subset_left)
      (hdiff_int.mono_set Set.inter_subset_left)]
    -- Bound on Aδ
    have hA_le : ‖∫ O in Aδ, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y)
        ∂(haarSO (2 * N + 1))‖ ≤ (ε / 2) * Z t := by
      have hint_exp : IntegrableOn (fun O => Real.exp (-pO O / (2 * t))) (V w_id) (haarSO (2 * N + 1)) :=
        (Real.continuous_exp.comp ((hpO_cont.neg).div_const (2 * t))).continuousOn.integrableOn_compact
          isCompact_univ |>.mono_set (Set.subset_univ _)
      calc
        ‖∫ O in Aδ, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y)
            ∂(haarSO (2 * N + 1))‖
          ≤ ∫ O in Aδ, ‖((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y)‖
              ∂(haarSO (2 * N + 1)) := norm_integral_le_integral_norm _
        _ ≤ ∫ O in Aδ, (ε / 2) * Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) := by
            refine setIntegral_mono_on (hdiff_int.mono_set Set.inter_subset_left).norm
              ((hint_exp.mono_set Set.inter_subset_left).const_mul (ε / 2)) hAδ_meas fun O hO => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hpd : dist (t, cO O) (0, y) < δ1 := by
              rw [Prod.dist_eq, max_lt_iff]
              refine ⟨?_, lt_of_lt_of_le hO.2 hδ_le1⟩
              rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
              exact lt_of_lt_of_le ht_lt_δ hδ_le1
            have hval := hδ1 hpd
            rw [dist_eq_norm] at hval
            exact hval.le
        _ = (ε / 2) * ∫ O in Aδ, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) :=
            integral_const_mul _ _
        _ ≤ (ε / 2) * Z t := mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hint_exp (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
              (Filter.Eventually.of_forall Set.inter_subset_left)) (by linarith)
    -- Bound on Bδ
    have hB_le : ‖∫ O in Bδ, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y)
        ∂(haarSO (2 * N + 1))‖ ≤ M * ∫ O in Kδ, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) := by
      have hint_K : IntegrableOn (fun O => Real.exp (-pO O / (2 * t))) Kδ (haarSO (2 * N + 1)) :=
        (Real.continuous_exp.comp ((hpO_cont.neg).div_const (2 * t))).continuousOn.integrableOn_compact hKδ_comp
      have hB_sub_K : Bδ ⊆ Kδ := by
        intro O hO
        have h1 : dist (cO O) y < δ₀ := by simpa [V, hw_id_act] using hO.1
        exact ⟨h1.le, hO.2⟩
      calc
        ‖∫ O in Bδ, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y)
            ∂(haarSO (2 * N + 1))‖
          ≤ ∫ O in Bδ, ‖((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y)‖
              ∂(haarSO (2 * N + 1)) := norm_integral_le_integral_norm _
        _ ≤ ∫ O in Bδ, M * Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) := by
            refine setIntegral_mono_on (hdiff_int.mono_set Set.inter_subset_left).norm
              ((hint_K.mono_set hB_sub_K).const_mul M) hBδ_meas fun O _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have h1 := norm_sub_le (gW w t (cO O)) (gW w 0 y)
            have h2 := hCw_bd t ⟨ht_pos.le, ht_le1⟩ O
            dsimp only [M]; linarith
        _ = M * ∫ O in Bδ, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) :=
            integral_const_mul _ _
        _ ≤ M * ∫ O in Kδ, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1)) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hint_K (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
                (Filter.Eventually.of_forall hB_sub_K)) hM_pos.le
    have htot := norm_add_le
      (∫ O in Aδ, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y) ∂(haarSO (2 * N + 1)))
      (∫ O in Bδ, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y) ∂(haarSO (2 * N + 1)))
    have h1 : (Z t)⁻¹ * ((ε / 2) * Z t) = ε / 2 := by
      have hne : Z t ≠ 0 := (hZ_pos t ht_pos).ne'
      field_simp [hne]
    have h2 : (Z t)⁻¹ * (M * ∫ O in Kδ, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1))) < ε / 2 := by
      have hlt' := mul_lt_mul_of_pos_left htail hM_pos
      have hrhs : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM_pos.ne']
      linarith
    have h3 : (Z t)⁻¹ * ‖(∫ O in Aδ, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y)
          ∂(haarSO (2 * N + 1))) +
        ∫ O in Bδ, ((Real.exp (-pO O / (2 * t)) : ℝ) : ℂ) * (gW w t (cO O) - gW w 0 y)
          ∂(haarSO (2 * N + 1))‖ ≤
        (Z t)⁻¹ * ((ε / 2) * Z t) +
          (Z t)⁻¹ * (M * ∫ O in Kδ, Real.exp (-pO O / (2 * t)) ∂(haarSO (2 * N + 1))) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (le_trans htot (add_le_add hA_le hB_le))
        (inv_nonneg.mpr (hZ_pos t ht_pos).le)
    linarith
  -- Step 3: combine U_allᶜ and all Weyl pieces V w
  have hsum_eq : ∀ t : ℝ,
      ((Z t : ℂ))⁻¹ * ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ, F t O ∂(haarSO (2 * N + 1)) =
        (((Z t : ℂ))⁻¹ * ∫ O in U_allᶜ, F t O ∂(haarSO (2 * N + 1))) +
          ∑ w : WeylBN N, ((Z t : ℂ))⁻¹ * ∫ O in V w, F t O ∂(haarSO (2 * N + 1)) := by
    intro t
    have hF_int : Integrable (F t) (haarSO (2 * N + 1)) :=
      (hF_cont t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : (∫ O, F t O ∂(haarSO (2 * N + 1))) =
        (∫ O in U_allᶜ, F t O ∂(haarSO (2 * N + 1))) +
        (∫ O in U_all, F t O ∂(haarSO (2 * N + 1))) := by
      rw [add_comm (∫ O in U_allᶜ, F t O ∂(haarSO (2 * N + 1)))]
      exact (integral_add_compl hU_open.measurableSet hF_int).symm
    have h2 : (∫ O in U_all, F t O ∂(haarSO (2 * N + 1))) =
        ∑ w : WeylBN N, ∫ O in V w, F t O ∂(haarSO (2 * N + 1)) := by
      have hU_eq : U_all = ⋃ w ∈ (Finset.univ : Finset (WeylBN N)), V w := by
        ext O; simp [U_all]
      rw [hU_eq]
      exact integral_biUnion_finset Finset.univ (fun w _ => hV_meas w)
        (fun w₁ _ w₂ _ hne => hV_disj hne) (fun w _ => hF_int.integrableOn)
    rw [h1, h2, mul_add, Finset.mul_sum]
  have htarget : (0 : ℂ) + ∑ w : WeylBN N, gW w 0 y =
      weylDeltaC N (fun k => (y k : ℂ)) *
        ∑ w : WeylBN N, weylSignC w *
          Complex.exp (-Complex.I * (∑ k : Fin N, ξ k * weylAct w y k : ℝ)) := by
    rw [zero_add, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    simp only [gW, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    have hact : (fun k : Fin N => (weylAct w y k : ℂ)) = weylActC w (fun k => (y k : ℂ)) := by
      funext k; unfold weylAct weylActC; cases w.1 k <;> simp
    rw [hact, weylDeltaC_weylAct]
    ring
  have hlim_all := hlim_out.add (tendsto_finsetSum Finset.univ fun w _ => hlim_piece w)
  rw [htarget] at hlim_all
  exact hlim_all.congr fun t => (hsum_eq t).symm

/-- Orbital integral equals `harishChandraH` for strictly positive injective arguments. -/
private lemma orbitalPhi_eq_harishChandraH_reg (N : ℕ) (ξ y : Fin N → ℝ)
    (hξ_pos : ∀ i, 0 < ξ i) (hξ_inj : Function.Injective ξ)
    (hy_pos : ∀ i, 0 < y i) (hy_inj : Function.Injective y) :
    orbitalPhi N ξ y =
      (harishChandraH N (fun i => ξ i ^ 2) (fun j => y j ^ 2) 1 : ℂ) := by
  rcases tendsto_heatFourier_ratio_zero N y hy_pos hy_inj with ⟨Z, hZ_pos, hlim_ratio⟩
  -- For every s > 0, cross-multiply heatFourier_eq_inf and heatFourier_eq_orbital at ξ and s • y
  let C_N : ℂ := ∏ l : Fin N, (((-1 : ℝ) ^ l.1 / (Nat.factorial (2 * l.1 + 1) : ℝ) : ℝ) : ℂ)
  have hC_N_ne : C_N ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
    rw [Complex.ofReal_ne_zero]
    refine div_ne_zero (pow_ne_zero l.1 (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hΔξ_ne : weylDeltaC N (fun k => (ξ k : ℂ)) ≠ 0 := by
    rw [weylDeltaC_ofReal, Complex.ofReal_ne_zero]
    exact weylDelta_ne_zero_of_pos_inj hξ_pos hξ_inj
  have hΔy_ne : weylDeltaC N (fun k => (y k : ℂ)) ≠ 0 := by
    rw [weylDeltaC_ofReal, Complex.ofReal_ne_zero]
    exact weylDelta_ne_zero_of_pos_inj hy_pos hy_inj
  have hrel : ∀ s : ℝ, 0 < s →
      orbitalPhi N ξ y * (harishChandraH N (fun i => (s * y i) ^ 2) (fun j => y j ^ 2) 1 : ℂ) =
      orbitalPhi N (fun i => s * y i) y *
        (harishChandraH N (fun i => ξ i ^ 2) (fun j => y j ^ 2) 1 : ℂ) := by
    intro s hs
    let η : Fin N → ℝ := fun i => s * y i
    have hη_pos : ∀ i, 0 < η i := fun i => mul_pos hs (hy_pos i)
    have hη_inj : Function.Injective η := fun i j hij => hy_inj (mul_left_cancel₀ hs.ne' hij)
    have hΔη_ne : weylDeltaC N (fun k => (η k : ℂ)) ≠ 0 := by
      rw [weylDeltaC_ofReal, Complex.ofReal_ne_zero]
      exact weylDelta_ne_zero_of_pos_inj hη_pos hη_inj
    let A : ℂ := ((2 * Real.pi : ℂ) ^ (N * N))⁻¹ * (-Complex.I) ^ (N * N)
    have hA_ne : A ≠ 0 := by
      refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ ?_)) (pow_ne_zero _ (by simp))
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    let I : (Fin N → ℝ) → ℝ → ℂ := fun ζ t =>
      ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
        Complex.exp (-(perpNormSq N (O.1 * blockSkew N y * O.1.transpose) / (2 * t) : ℝ) -
          Complex.I * (∑ k : Fin N, ζ k * cartanProj N (O.1 * blockSkew N y * O.1.transpose) k : ℝ)) *
        weylDeltaC N (fun k => (cartanProj N (O.1 * blockSkew N y * O.1.transpose) k : ℂ) -
          Complex.I * t * ζ k)
      ∂(haarSO (2 * N + 1))
    have hcross : ∀ t : ℝ, 0 < t →
        weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y * (((Z t : ℂ))⁻¹ * I η t) =
        weylDeltaC N (fun k => (η k : ℂ)) * orbitalPhi N η y * (((Z t : ℂ))⁻¹ * I ξ t) := by
      intro t ht
      have h1 := (heatFourier_eq_inf N ξ y t ht).symm.trans (heatFourier_eq_orbital N ξ y t ht)
      have h2 := (heatFourier_eq_inf N η y t ht).symm.trans (heatFourier_eq_orbital N η y t ht)
      let Bt : ℂ := ((2 * Real.pi * t : ℂ) ^ (N * N))⁻¹
      have hBt_ne : Bt ≠ 0 := by
        refine inv_ne_zero (pow_ne_zero _ ?_)
        have hpos : (0 : ℝ) < 2 * Real.pi * t := by positivity
        have : (2 * Real.pi * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) := by push_cast; rfl
        rw [this]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
      have h1' : A * (weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y) = Bt * I ξ t := by
        dsimp only [A, Bt, I]; linear_combination h1
      have h2' : A * (weylDeltaC N (fun k => (η k : ℂ)) * orbitalPhi N η y) = Bt * I η t := by
        dsimp only [A, Bt, I]; linear_combination h2
      have hprod : (A * Bt) * (weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y * I η t) =
          (A * Bt) * (weylDeltaC N (fun k => (η k : ℂ)) * orbitalPhi N η y * I ξ t) := by
        calc
          (A * Bt) * (weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y * I η t)
            = (A * (weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y)) * (Bt * I η t) := by ring
          _ = (Bt * I ξ t) * (A * (weylDeltaC N (fun k => (η k : ℂ)) * orbitalPhi N η y)) := by
              rw [h1', h2']
          _ = (A * Bt) * (weylDeltaC N (fun k => (η k : ℂ)) * orbitalPhi N η y * I ξ t) := by ring
      have hcancel := mul_left_cancel₀ (mul_ne_zero hA_ne hBt_ne) hprod
      calc
        weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y * (((Z t : ℂ))⁻¹ * I η t)
          = ((Z t : ℂ))⁻¹ * (weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y * I η t) := by ring
        _ = ((Z t : ℂ))⁻¹ * (weylDeltaC N (fun k => (η k : ℂ)) * orbitalPhi N η y * I ξ t) := by
            rw [hcancel]
        _ = weylDeltaC N (fun k => (η k : ℂ)) * orbitalPhi N η y * (((Z t : ℂ))⁻¹ * I ξ t) := by ring
    let S0 : (Fin N → ℝ) → ℂ := fun ζ =>
      weylDeltaC N (fun k => (y k : ℂ)) *
        ∑ w : WeylBN N, weylSignC w *
          Complex.exp (-Complex.I * (∑ k : Fin N, ζ k * weylAct w y k : ℝ))
    have hL : Tendsto (fun t => weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y * (((Z t : ℂ))⁻¹ * I η t))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y * S0 η)) :=
      (hlim_ratio η).const_mul _
    have hR : Tendsto (fun t => weylDeltaC N (fun k => (η k : ℂ)) * orbitalPhi N η y * (((Z t : ℂ))⁻¹ * I ξ t))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (weylDeltaC N (fun k => (η k : ℂ)) * orbitalPhi N η y * S0 ξ)) :=
      (hlim_ratio ξ).const_mul _
    have hR' : Tendsto (fun t => weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y * (((Z t : ℂ))⁻¹ * I η t))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (weylDeltaC N (fun k => (η k : ℂ)) * orbitalPhi N η y * S0 ξ)) :=
      hR.congr' (eventually_nhdsWithin_of_forall fun t ht => (hcross t ht).symm)
    have heq_lim : weylDeltaC N (fun k => (ξ k : ℂ)) * orbitalPhi N ξ y * S0 η =
        weylDeltaC N (fun k => (η k : ℂ)) * orbitalPhi N η y * S0 ξ :=
      tendsto_nhds_unique hL hR'
    have hS0_eq : ∀ ζ : Fin N → ℝ, (∀ i, 0 ≤ ζ i) →
        S0 ζ = weylDeltaC N (fun k => (y k : ℂ)) ^ 2 * (-2 * Complex.I) ^ N * C_N *
          weylDeltaC N (fun k => (ζ k : ℂ)) *
          (harishChandraH N (fun i => ζ i ^ 2) (fun j => y j ^ 2) 1 : ℂ) := by
      intro ζ hζ
      dsimp only [S0, C_N]
      rw [weylSum_eq_det_sin, det_sin_eq_harishChandraH N ζ y hζ (fun j => (hy_pos j).le)]
      rw [weylDeltaC_ofReal, weylDeltaC_ofReal]
      push_cast
      ring
    rw [hS0_eq η (fun i => (hη_pos i).le), hS0_eq ξ (fun i => (hξ_pos i).le)] at heq_lim
    let K : ℂ := weylDeltaC N (fun k => (ξ k : ℂ)) * weylDeltaC N (fun k => (η k : ℂ)) *
      weylDeltaC N (fun k => (y k : ℂ)) ^ 2 * (-2 * Complex.I) ^ N * C_N
    have hK_ne : K ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hΔξ_ne hΔη_ne) (pow_ne_zero 2 hΔy_ne)) ?_) hC_N_ne
      exact pow_ne_zero N (by simp)
    have hK_eq : K * (orbitalPhi N ξ y *
        (harishChandraH N (fun i => (s * y i) ^ 2) (fun j => y j ^ 2) 1 : ℂ)) =
        K * (orbitalPhi N (fun i => s * y i) y *
          (harishChandraH N (fun i => ξ i ^ 2) (fun j => y j ^ 2) 1 : ℂ)) := by
      dsimp only [K, η] at *
      linear_combination heq_lim
    exact mul_left_cancel₀ hK_ne hK_eq
  -- Take s → 0⁺ in hrel
  have hphi0 : orbitalPhi N (fun _ => 0) y = 1 := by
    unfold orbitalPhi
    have hB0 : blockSkew N (fun _ => (0 : ℝ)) = 0 := by
      ext p q; simp [blockSkew]
    simp [hB0, skewInner]
  have hH0 : harishChandraH N (fun _ => (0 : ℝ)) (fun j => y j ^ 2) 1 = 1 := by
    have h1 := harishChandraH_scale_X N (fun _ => (0 : ℝ)) (fun j => y j ^ 2) 0
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] at h1
    rw [← h1]
    exact harishChandraH_zero N _ _
  have hcont_L : Continuous (fun s : ℝ =>
      orbitalPhi N ξ y * (harishChandraH N (fun i => (s * y i) ^ 2) (fun j => y j ^ 2) 1 : ℂ)) := by
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    have harg : Continuous (fun s : ℝ =>
        ((fun i : Fin N => (s * y i) ^ 2), (fun j : Fin N => y j ^ 2), (1 : ℝ))) :=
      (continuous_pi fun i => (continuous_id.mul continuous_const).pow 2).prodMk
        (continuous_const.prodMk continuous_const)
    exact (harishChandraH_continuous N).comp harg
  have hcont_R : Continuous (fun s : ℝ =>
      orbitalPhi N (fun i => s * y i) y *
        (harishChandraH N (fun i => ξ i ^ 2) (fun j => y j ^ 2) 1 : ℂ)) :=
    (continuous_orbitalPhi_comp N (continuous_pi fun i => continuous_id.mul continuous_const)
      continuous_const).mul continuous_const
  have hlimL : Tendsto (fun s : ℝ =>
      orbitalPhi N ξ y * (harishChandraH N (fun i => (s * y i) ^ 2) (fun j => y j ^ 2) 1 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (orbitalPhi N ξ y * 1)) := by
    have h0 := (hcont_L.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [hH0] using h0
  have hlimR : Tendsto (fun s : ℝ =>
      orbitalPhi N (fun i => s * y i) y *
        (harishChandraH N (fun i => ξ i ^ 2) (fun j => y j ^ 2) 1 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 * (harishChandraH N (fun i => ξ i ^ 2) (fun j => y j ^ 2) 1 : ℂ))) := by
    have h0 := (hcont_R.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [hphi0] using h0
  have hlimR' := hlimR.congr' (eventually_nhdsWithin_of_forall fun s hs => (hrel s hs).symm)
  have hfin := tendsto_nhds_unique hlimL hlimR'
  simpa using hfin

/-- Extension to arbitrary nonnegative vectors `ξ, y : Fin N → ℝ` by small linear perturbation. -/
private lemma orbitalPhi_eq_harishChandraH_nonneg (N : ℕ) (ξ y : Fin N → ℝ)
    (hξ : ∀ i, 0 ≤ ξ i) (hy : ∀ j, 0 ≤ y j) :
    orbitalPhi N ξ y =
      (harishChandraH N (fun i => ξ i ^ 2) (fun j => y j ^ 2) 1 : ℂ) := by
  -- For all sufficiently small ε > 0, x_ε(i) = x(i) + (i+1)ε is strictly positive and injective
  have hex_reg : ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) →
      ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
        (∀ i, 0 < x i + ((i.1 : ℝ) + 1) * ε) ∧
        Function.Injective (fun i : Fin N => x i + ((i.1 : ℝ) + 1) * ε) := by
    intro x hx
    let S : Finset (Fin N × Fin N) :=
      Finset.univ.filter (fun p : Fin N × Fin N => x p.1 ≠ x p.2)
    let ε0 : ℝ := if h : S.Nonempty then
      (S.inf' h (fun p => |x p.1 - x p.2|)) / ((N : ℝ) + 1) else 1
    have hε0 : 0 < ε0 := by
      dsimp only [ε0]
      split_ifs with h
      · refine div_pos ?_ (by positivity)
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
      · norm_num
    refine ⟨ε0, hε0, fun ε hε hε_lt => ⟨fun i => by
        have h1 : (0 : ℝ) < ((i.1 : ℝ) + 1) * ε := by positivity
        linarith [hx i], ?_⟩⟩
    intro i j hij
    by_cases hxeq : x i = x j
    · have h1 : ((i.1 : ℝ) + 1) * ε = ((j.1 : ℝ) + 1) * ε := by linarith
      have h2 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith [mul_right_cancel₀ hε.ne' h1]
      exact Fin.ext (Nat.cast_injective h2)
    · exfalso
      have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxeq⟩
      have hSne : S.Nonempty := ⟨(i, j), hmem⟩
      have hle : S.inf' hSne (fun p => |x p.1 - x p.2|) ≤ |x i - x j| := Finset.inf'_le _ hmem
      have hε_bd : ε * ((N : ℝ) + 1) < |x i - x j| := by
        have h1 : ε < S.inf' hSne (fun p => |x p.1 - x p.2|) / ((N : ℝ) + 1) := by
          dsimp only [ε0] at hε_lt; rwa [dite_eq_left hSne] at hε_lt
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have h2 := (lt_div_iff₀ hNpos).mp h1
        linarith
      have hdiff : x i - x j = ((j.1 : ℝ) - (i.1 : ℝ)) * ε := by linarith
      have habs : |(j.1 : ℝ) - (i.1 : ℝ)| ≤ (N : ℝ) + 1 := by
        have hi : (i.1 : ℝ) < N := Nat.cast_lt.mpr i.2
        have hj : (j.1 : ℝ) < N := Nat.cast_lt.mpr j.2
        rw [abs_le]
        constructor <;> linarith
      have hmul : |x i - x j| ≤ ((N : ℝ) + 1) * ε := by
        rw [hdiff, abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_right habs hε.le
      linarith
  rcases hex_reg ξ hξ with ⟨ε1, hε1, hreg1⟩
  rcases hex_reg y hy with ⟨ε2, hε2, hreg2⟩
  let ε0 := min ε1 ε2
  have hε0 : 0 < ε0 := lt_min hε1 hε2
  let ξ_ε : ℝ → Fin N → ℝ := fun ε i => ξ i + ((i.1 : ℝ) + 1) * ε
  let y_ε : ℝ → Fin N → ℝ := fun ε j => y j + ((j.1 : ℝ) + 1) * ε
  have hcontL : Continuous (fun ε : ℝ => orbitalPhi N (ξ_ε ε) (y_ε ε)) :=
    continuous_orbitalPhi_comp N
      (continuous_pi fun i => continuous_const.add (continuous_const.mul continuous_id))
      (continuous_pi fun j => continuous_const.add (continuous_const.mul continuous_id))
  have hcontR : Continuous (fun ε : ℝ =>
      (harishChandraH N (fun i => (ξ_ε ε i) ^ 2) (fun j => (y_ε ε j) ^ 2) 1 : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    have harg : Continuous (fun ε : ℝ =>
        ((fun i : Fin N => (ξ_ε ε i) ^ 2), (fun j : Fin N => (y_ε ε j) ^ 2), (1 : ℝ))) :=
      (continuous_pi fun i => (continuous_const.add (continuous_const.mul continuous_id)).pow 2).prodMk
        ((continuous_pi fun j => (continuous_const.add (continuous_const.mul continuous_id)).pow 2).prodMk
          continuous_const)
    exact (harishChandraH_continuous N).comp harg
  have hlimL : Tendsto (fun ε : ℝ => orbitalPhi N (ξ_ε ε) (y_ε ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (orbitalPhi N ξ y)) := by
    have h0 := (hcontL.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [ξ_ε, y_ε] using h0
  have hlimR : Tendsto (fun ε : ℝ =>
      (harishChandraH N (fun i => (ξ_ε ε i) ^ 2) (fun j => (y_ε ε j) ^ 2) 1 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (harishChandraH N (fun i => ξ i ^ 2) (fun j => y j ^ 2) 1 : ℂ)) := by
    have h0 := (hcontR.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [ξ_ε, y_ε] using h0
  have hlimR' : Tendsto (fun ε : ℝ => orbitalPhi N (ξ_ε ε) (y_ε ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (harishChandraH N (fun i => ξ i ^ 2) (fun j => y j ^ 2) 1 : ℂ)) := by
    refine hlimR.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
    have h1 := hreg1 ε hε.1 (lt_of_lt_of_le hε.2 (min_le_left _ _))
    have h2 := hreg2 ε hε.1 (lt_of_lt_of_le hε.2 (min_le_right _ _))
    exact (orbitalPhi_eq_harishChandraH_reg N (ξ_ε ε) (y_ε ε) h1.1 h1.2 h2.1 h2.2).symm
  exact tendsto_nhds_unique hlimL hlimR'

/-- Part (2) of Lemma 1: global `SO(2N+1)` Harish-Chandra orbital integral identity for all
`X, Y ≥ 0` and all `t ∈ ℝ`. -/
lemma part2_orbital_integral (N : ℕ) (X Y : Fin N → ℝ) (t : ℝ)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ j, 0 ≤ Y j) :
    ∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      Complex.exp (Complex.I * (t : ℂ) *
        (skewInner (O.1 * blockSkew N (fun i => Real.sqrt (X i)) * O.1.transpose)
          (blockSkew N (fun j => Real.sqrt (Y j))) : ℂ)) ∂(haarSO (2 * N + 1)) =
      (harishChandraH N X Y t : ℂ) := by
  have hrew : (∫ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      Complex.exp (Complex.I * (t : ℂ) *
        (skewInner (O.1 * blockSkew N (fun i => Real.sqrt (X i)) * O.1.transpose)
          (blockSkew N (fun j => Real.sqrt (Y j))) : ℂ)) ∂(haarSO (2 * N + 1))) =
      orbitalPhi N (fun i => t * Real.sqrt (X i)) (fun j => Real.sqrt (Y j)) := by
    unfold orbitalPhi
    congr 1; funext O; congr 1
    rw [blockSkew_smul, Matrix.mul_smul, Matrix.smul_mul, skewInner_smul_left]
    push_cast; ring
  rw [hrew]
  by_cases ht : 0 ≤ t
  · rw [orbitalPhi_eq_harishChandraH_nonneg N _ _
      (fun i => mul_nonneg ht (Real.sqrt_nonneg _)) (fun j => Real.sqrt_nonneg _)]
    congr 1
    have hX' : (fun i : Fin N => (t * Real.sqrt (X i)) ^ 2) = fun i => t ^ 2 * X i := by
      funext i; rw [mul_pow, Real.sq_sqrt (hX i)]
    have hY' : (fun j : Fin N => (Real.sqrt (Y j)) ^ 2) = Y := by
      funext j; exact Real.sq_sqrt (hY j)
    rw [hX', hY', ← harishChandraH_scale_X]
  · have hnt : 0 ≤ -t := by linarith
    have hneg : (fun i : Fin N => t * Real.sqrt (X i)) = -(fun i : Fin N => (-t) * Real.sqrt (X i)) := by
      funext i; simp
    rw [hneg, orbitalPhi_neg_left, orbitalPhi_eq_harishChandraH_nonneg N _ _
      (fun i => mul_nonneg hnt (Real.sqrt_nonneg _)) (fun j => Real.sqrt_nonneg _)]
    congr 1
    have hX' : (fun i : Fin N => ((-t) * Real.sqrt (X i)) ^ 2) = fun i => (-t) ^ 2 * X i := by
      funext i; rw [mul_pow, Real.sq_sqrt (hX i)]
    have hY' : (fun j : Fin N => (Real.sqrt (Y j)) ^ 2) = Y := by
      funext j; exact Real.sq_sqrt (hY j)
    rw [hX', hY', ← harishChandraH_scale_X, harishChandraH_neg_t]

end Part2DOrbitalIntegral


end DarkMatterRotation
