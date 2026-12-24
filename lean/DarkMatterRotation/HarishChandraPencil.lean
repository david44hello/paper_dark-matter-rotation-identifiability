/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DarkMatterRotation.HarishChandraOrbital

@[expose] public section

namespace DarkMatterRotation

open scoped InnerProductSpace BigOperators
open MeasureTheory Filter Topology

/-!
# Lemma 1: orbital functions as characteristic functions on `ℝ³`

Proves `lem1_harish_chandra_quaternionic_pencil`, with the support bound of Eq. (12).
-/

section Part3QuaternionicPencil

attribute [local instance] haarSO_isProbabilityMeasure haarSO_isMulLeftInvariant

/-- Skew-symmetric `3×3` cross-product matrix `u ↦ k × u`. -/
private def crossMat (k : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![0, -(k 2), k 1],
    ![k 2, 0, -(k 0)],
    ![-(k 1), k 0, 0]]

private lemma crossMat_transpose (k : Vec3) : (crossMat k).transpose = -(crossMat k) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMat]

private lemma crossMat_add (k₁ k₂ : Vec3) : crossMat (k₁ + k₂) = crossMat k₁ + crossMat k₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMat] <;> ring

private lemma crossMat_smul (c : ℝ) (k : Vec3) : crossMat (c • k) = c • crossMat k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMat]

/-- For `R ∈ SO(3)`, `R.adjugate = Rᵀ`. -/
private lemma adjugate_eq_transpose_of_SO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1.adjugate = R.1.transpose := by
  have hdet : R.1.det = 1 := R.2.2
  have hmul : R.1 * R.1.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  have horth : R.1.transpose * R.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using R.2.1.1
  calc
    R.1.adjugate = (R.1.transpose * R.1) * R.1.adjugate := by rw [horth, Matrix.one_mul]
    _ = R.1.transpose * (R.1 * R.1.adjugate) := by rw [Matrix.mul_assoc]
    _ = R.1.transpose := by rw [hmul, Matrix.mul_one]

/-- `SO(3)`-equivariance of the `3×3` cross-product matrix: `R [k]_× Rᵀ = [R k]_×`. -/
private lemma crossMat_conj_SO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : Vec3) :
    R.1 * crossMat k * R.1.transpose = crossMat (WithLp.toLp 2 (R.1.mulVec k.ofLp)) := by
  have hadj := adjugate_eq_transpose_of_SO3 R
  have hcof : ∀ a b : Fin 3, R.1.adjugate a b = R.1 b a := fun a b => by
    have := congrFun (congrFun hadj a) b
    simpa [Matrix.transpose_apply] using this
  have h20 : R.1 2 0 = R.1 0 1 * R.1 1 2 - R.1 0 2 * R.1 1 1 := by
    have h := hcof 0 2
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Pi.single_apply, Fin.isValue] at h
    norm_num at h; linarith
  have h21 : R.1 2 1 = -(R.1 0 0 * R.1 1 2 - R.1 0 2 * R.1 1 0) := by
    have h := hcof 1 2
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Pi.single_apply, Fin.isValue] at h
    norm_num at h; linarith
  have h22 : R.1 2 2 = R.1 0 0 * R.1 1 1 - R.1 0 1 * R.1 1 0 := by
    have h := hcof 2 2
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Pi.single_apply, Fin.isValue] at h
    norm_num at h; linarith
  have h10 : R.1 1 0 = -(R.1 0 1 * R.1 2 2 - R.1 0 2 * R.1 2 1) := by
    have h := hcof 0 1
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Pi.single_apply, Fin.isValue] at h
    norm_num at h; linarith
  have h11 : R.1 1 1 = R.1 0 0 * R.1 2 2 - R.1 0 2 * R.1 2 0 := by
    have h := hcof 1 1
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Pi.single_apply, Fin.isValue] at h
    norm_num at h; linarith
  have h12 : R.1 1 2 = -(R.1 0 0 * R.1 2 1 - R.1 0 1 * R.1 2 0) := by
    have h := hcof 2 1
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Pi.single_apply, Fin.isValue] at h
    norm_num at h; linarith
  have h00 : R.1 0 0 = R.1 1 1 * R.1 2 2 - R.1 1 2 * R.1 2 1 := by
    have h := hcof 0 0
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Pi.single_apply, Fin.isValue] at h
    norm_num at h; linarith
  have h01 : R.1 0 1 = -(R.1 1 0 * R.1 2 2 - R.1 1 2 * R.1 2 0) := by
    have h := hcof 1 0
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Pi.single_apply, Fin.isValue] at h
    norm_num at h; linarith
  have h02 : R.1 0 2 = R.1 1 0 * R.1 2 1 - R.1 1 1 * R.1 2 0 := by
    have h := hcof 2 0
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Pi.single_apply, Fin.isValue] at h
    norm_num at h; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, crossMat, Matrix.mulVec, dotProduct]
  · ring
  · linear_combination (k 0) * h20 + (k 1) * h21 + (k 2) * h22
  · linear_combination -(k 0) * h10 - (k 1) * h11 - (k 2) * h12
  · linear_combination -(k 0) * h20 - (k 1) * h21 - (k 2) * h22
  · ring
  · linear_combination (k 0) * h00 + (k 1) * h01 + (k 2) * h02
  · linear_combination (k 0) * h10 + (k 1) * h11 + (k 2) * h12
  · linear_combination -(k 0) * h00 - (k 1) * h01 - (k 2) * h02
  · ring

/-- Skew-symmetric `4×4` pure-imaginary quaternion left-multiplication matrix. -/
private def quatMat (k : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![0, -(k 0), -(k 1), -(k 2)],
    ![k 0, 0, -(k 2), k 1],
    ![k 1, k 2, 0, -(k 0)],
    ![k 2, -(k 1), k 0, 0]]

private lemma quatMat_transpose (k : Vec3) : (quatMat k).transpose = -(quatMat k) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMat]

private lemma quatMat_add (k₁ k₂ : Vec3) : quatMat (k₁ + k₂) = quatMat k₁ + quatMat k₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMat] <;> ring

private lemma quatMat_smul (c : ℝ) (k : Vec3) : quatMat (c • k) = c • quatMat k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMat]

/-- Embedding `1 ⊕ R : SO(3) → SO(4)`. -/
private def lift4Mat (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![1, 0, 0, 0],
    ![0, R 0 0, R 0 1, R 0 2],
    ![0, R 1 0, R 1 1, R 1 2],
    ![0, R 2 0, R 2 1, R 2 2]]

private lemma lift4Mat_transpose (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (lift4Mat R).transpose = lift4Mat R.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lift4Mat]

private lemma lift4Mat_mul (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    lift4Mat R₁ * lift4Mat R₂ = lift4Mat (R₁ * R₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lift4Mat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]

private lemma lift4Mat_one : lift4Mat (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lift4Mat]

private lemma lift4Mat_det (R : Matrix (Fin 3) (Fin 3) ℝ) : (lift4Mat R).det = R.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hsub : (lift4Mat R).submatrix Fin.succ (Fin.succAbove 0) = R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lift4Mat]
  rw [hsub]
  simp [lift4Mat]

private lemma quatMat_conj_SO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : Vec3) :
    lift4Mat R.1 * quatMat k * (lift4Mat R.1).transpose =
      quatMat (WithLp.toLp 2 (R.1.mulVec k.ofLp)) := by
  have hcross := crossMat_conj_SO3 R k
  have hce : ∀ a b : Fin 3,
      (R.1 * crossMat k * R.1.transpose) a b =
        crossMat (WithLp.toLp 2 (R.1.mulVec k.ofLp)) a b :=
    fun a b => congrFun (congrFun hcross a) b
  ext i j
  fin_cases i <;> fin_cases j
  · simp [lift4Mat, quatMat, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [lift4Mat, quatMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · simp [lift4Mat, quatMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · simp [lift4Mat, quatMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · simp [lift4Mat, quatMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · simpa [lift4Mat, quatMat, crossMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      using hce 0 0
  · simpa [lift4Mat, quatMat, crossMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      using hce 0 1
  · simpa [lift4Mat, quatMat, crossMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      using hce 0 2
  · simp [lift4Mat, quatMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · simpa [lift4Mat, quatMat, crossMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      using hce 1 0
  · simpa [lift4Mat, quatMat, crossMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      using hce 1 1
  · simpa [lift4Mat, quatMat, crossMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      using hce 1 2
  · simp [lift4Mat, quatMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · simpa [lift4Mat, quatMat, crossMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      using hce 2 0
  · simpa [lift4Mat, quatMat, crossMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      using hce 2 1
  · simpa [lift4Mat, quatMat, crossMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      using hce 2 2

/-- Cyclic permutation matrix in `SO(3)` conjugating `crossMat (c, 0, 0)` to `blockSkew 1 (fun _ => c)`. -/
private def cyc3Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

private lemma cyc3Mat_mul_transpose : cyc3Mat * cyc3Mat.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyc3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma cyc3Mat_det : cyc3Mat.det = 1 := by
  simp [cyc3Mat, Matrix.det_fin_three]

/-- Every vector `k : Vec3` is rotated from `(‖k‖, 0, 0)` by some `R ∈ SO(3)`. -/
private lemma exists_SO3_mulVec_e0 (k : Vec3) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      WithLp.toLp 2 (R.1.mulVec (WithLp.toLp 2 ![‖k‖, 0, 0]).ofLp) = k := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
    let u0 : ℝ := k 0 / ‖k‖
    let u1 : ℝ := k 1 / ‖k‖
    let u2 : ℝ := k 2 / ‖k‖
    have hnorm_sq : (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 = ‖k‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq k
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
      linarith
    have hu_sq : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1 := by
      dsimp only [u0, u1, u2]
      have hne : ‖k‖ ≠ 0 := hkn.ne'
      field_simp [hne]
      linarith
    by_cases hs0 : u1 ^ 2 + u2 ^ 2 = 0
    · have hu1 : u1 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
      have hu2 : u2 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
      have hk1 : k 1 = 0 := (div_eq_zero_iff.mp hu1).resolve_right hkn.ne'
      have hk2 : k 2 = 0 := (div_eq_zero_iff.mp hu2).resolve_right hkn.ne'
      have hu0_sq : u0 ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hu0_sq with hu0_pos | hu0_neg
      · refine ⟨1, ?_⟩
        ext i; fin_cases i
        · simp only [OneMemClass.coe_one, Matrix.one_mulVec]
          have : k 0 = ‖k‖ := (div_eq_one_iff_eq hkn.ne').mp hu0_pos
          exact this.symm
        · simp [hk1]
        · simp [hk2]
      · let R0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -1, 1]
        have hR0 : R0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
          rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
          refine ⟨?_, ?_⟩
          · ext i j; fin_cases i <;> fin_cases j <;> simp [R0]
          · simp [R0, Matrix.det_diagonal, Fin.prod_univ_three]
        refine ⟨⟨R0, hR0⟩, ?_⟩
        ext i; fin_cases i
        · simp [R0, Matrix.mulVec_diagonal]
          have h := (div_eq_iff hkn.ne').mp hu0_neg
          linarith
        · simp [R0, Matrix.mulVec_diagonal, hk1]
        · simp [R0, Matrix.mulVec_diagonal, hk2]
    · have hs_pos_sq : 0 < u1 ^ 2 + u2 ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hs0)
      let s : ℝ := Real.sqrt (u1 ^ 2 + u2 ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_pos_sq
      have hs_sq : s ^ 2 = u1 ^ 2 + u2 ^ 2 := Real.sq_sqrt hs_pos_sq.le
      let Rmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
        ![u0, 0, s],
        ![u1, -u2 / s, -u0 * u1 / s],
        ![u2, u1 / s, -u0 * u2 / s]]
      have hR_orth : Rmat * Rmat.transpose = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, Rmat]
        · linarith
        · field_simp [hs_pos.ne']; ring
        · field_simp [hs_pos.ne']; ring
        · field_simp [hs_pos.ne']; ring
        · field_simp [hs_pos.ne']; nlinarith
        · field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination u1 * u2 * hu_sq
        · field_simp [hs_pos.ne']; ring
        · field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination u2 * u1 * hu_sq
        · field_simp [hs_pos.ne']; nlinarith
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
      · dsimp only [u0]; field_simp [hkn.ne']
      · dsimp only [u1]; field_simp [hkn.ne']
      · dsimp only [u2]; field_simp [hkn.ne']

/-- Block-diagonal matrix with `K` copies of `A : Mat 4` and a tail block `B : Mat r`. -/
private def blockDiag4 {d : ℕ} (K r : ℕ) (hd : d = 4 * K + r)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    if hi : i.1 < 4 * K then
      if hj : j.1 < 4 * K then
        if i.1 / 4 = j.1 / 4 then A ⟨i.1 % 4, by omega⟩ ⟨j.1 % 4, by omega⟩ else 0
      else 0
    else
      if hj : j.1 < 4 * K then 0
      else B ⟨i.1 - 4 * K, by omega⟩ ⟨j.1 - 4 * K, by omega⟩

private lemma blockDiag4_transpose {d : ℕ} (K r : ℕ) (hd : d = 4 * K + r)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin r) (Fin r) ℝ) :
    (blockDiag4 K r hd A B).transpose = blockDiag4 K r hd A.transpose B.transpose := by
  ext i j
  simp only [Matrix.transpose_apply, blockDiag4, Matrix.of_apply]
  by_cases hi : i.1 < 4 * K <;> by_cases hj : j.1 < 4 * K
  · simp only [hi, hj, ↓reduceDIte]
    by_cases hq : i.1 / 4 = j.1 / 4
    · rw [ite_eq_left hq.symm, ite_eq_left hq]
    · rw [ite_eq_right (Ne.symm hq), ite_eq_right hq]
  · simp only [hi, hj, ↓reduceDIte]
  · simp only [hi, hj, ↓reduceDIte]
  · simp only [hi, hj, ↓reduceDIte]

private lemma blockDiag4_one {d : ℕ} (K r : ℕ) (hd : d = 4 * K + r) :
    blockDiag4 K r hd (1 : Matrix (Fin 4) (Fin 4) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  ext i j
  simp only [blockDiag4, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i.1 < 4 * K <;> by_cases hj : j.1 < 4 * K
  · simp only [hi, hj, ↓reduceDIte]
    by_cases hq : i.1 / 4 = j.1 / 4
    · simp only [hq, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
      · have hmod : (⟨i.1 % 4, by omega⟩ : Fin 4) ≠ ⟨j.1 % 4, by omega⟩ := by
          intro h; apply hij; ext
          have hm : i.1 % 4 = j.1 % 4 := congrArg Fin.val h
          omega
        simp only [hij, hmod, ↓reduceIte]
    · simp only [hq, ↓reduceIte]
      have hij : i ≠ j := fun h => hq (by rw [h])
      simp [hij]
  · simp only [hi, hj, ↓reduceDIte]
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [hij]
  · simp only [hi, hj, ↓reduceDIte]
    have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [hij]
  · simp only [hi, hj, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hsub : (⟨i.1 - 4 * K, by omega⟩ : Fin r) ≠ ⟨j.1 - 4 * K, by omega⟩ := by
        intro h; apply hij; ext
        have hm : i.1 - 4 * K = j.1 - 4 * K := congrArg Fin.val h
        omega
      simp [hij, hsub]

private lemma blockDiag4_add {d : ℕ} (K r : ℕ) (hd : d = 4 * K + r)
    (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℝ) (B₁ B₂ : Matrix (Fin r) (Fin r) ℝ) :
    blockDiag4 K r hd (A₁ + A₂) (B₁ + B₂) = blockDiag4 K r hd A₁ B₁ + blockDiag4 K r hd A₂ B₂ := by
  ext i j
  simp only [blockDiag4, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> ring

private lemma blockDiag4_smul {d : ℕ} (K r : ℕ) (hd : d = 4 * K + r) (c : ℝ)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin r) (Fin r) ℝ) :
    blockDiag4 K r hd (c • A) (c • B) = c • blockDiag4 K r hd A B := by
  ext i j
  simp only [blockDiag4, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma blockDiag4_mul {d : ℕ} (K r : ℕ) (hd : d = 4 * K + r)
    (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℝ) (B₁ B₂ : Matrix (Fin r) (Fin r) ℝ) :
    blockDiag4 K r hd A₁ B₁ * blockDiag4 K r hd A₂ B₂ =
      blockDiag4 K r hd (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.1 < 4 * K
  · have hblk : ∀ k : Fin d,
        blockDiag4 K r hd A₁ B₁ i k * blockDiag4 K r hd A₂ B₂ k j =
          if hk : k.1 < 4 * K ∧ i.1 / 4 = k.1 / 4 then
            A₁ ⟨i.1 % 4, by omega⟩ ⟨k.1 % 4, by omega⟩ *
              blockDiag4 K r hd A₂ B₂ k j
          else 0 := by
      intro k
      by_cases hk : k.1 < 4 * K ∧ i.1 / 4 = k.1 / 4
      · rw [dite_eq_left hk]
        simp only [blockDiag4, Matrix.of_apply, hi, hk.1, hk.2, ↓reduceDIte, ↓reduceIte]
      · rw [dite_eq_right hk]
        simp only [blockDiag4, Matrix.of_apply, hi, ↓reduceDIte]
        by_cases hk1 : k.1 < 4 * K
        · have hk2 : i.1 / 4 ≠ k.1 / 4 := fun h => hk ⟨hk1, h⟩
          simp [hk1, hk2]
        · simp [hk1]
    simp_rw [hblk]
    let S : Finset (Fin d) := Finset.univ.filter (fun k : Fin d => k.1 < 4 * K ∧ i.1 / 4 = k.1 / 4)
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _)]
    · by_cases hj : j.1 < 4 * K
      · by_cases hq : i.1 / 4 = j.1 / 4
        · simp only [blockDiag4, Matrix.of_apply, hi, hj, hq, ↓reduceDIte, ↓reduceIte, Matrix.mul_apply]
          refine Finset.sum_bij (fun k _ => (⟨k.1 % 4, by omega⟩ : Fin 4)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ hk₁ k₂ hk₂ heq
            have h1 := (Finset.mem_filter.mp hk₁).2.2
            have h2 := (Finset.mem_filter.mp hk₂).2.2
            have hm : k₁.1 % 4 = k₂.1 % 4 := congrArg Fin.val heq
            ext; omega
          · intro m _
            refine ⟨⟨4 * (i.1 / 4) + m.1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
            ext; dsimp only; omega
          · intro k hk
            have hc : k.1 < 4 * K ∧ i.1 / 4 = k.1 / 4 := (Finset.mem_filter.mp hk).2
            have hkj : k.1 / 4 = j.1 / 4 := hc.2.symm.trans hq
            have hc' : k.1 < 4 * K ∧ j.1 / 4 = k.1 / 4 := ⟨hc.1, hkj.symm⟩
            rw [dite_eq_left hc']
            simp only [hc.1, hkj, ↓reduceDIte, ↓reduceIte]
        · simp only [blockDiag4, Matrix.of_apply, hi, hj, hq, ↓reduceDIte, ↓reduceIte]
          apply Finset.sum_eq_zero; intro k hk
          have hc : k.1 < 4 * K ∧ i.1 / 4 = k.1 / 4 := (Finset.mem_filter.mp hk).2
          have hkj : k.1 / 4 ≠ j.1 / 4 := fun h => hq (hc.2.trans h)
          rw [dite_eq_left hc]
          simp only [hc.1, hkj, ↓reduceDIte, ↓reduceIte, mul_zero]
      · simp only [blockDiag4, Matrix.of_apply, hi, hj, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro k hk
        have hc : k.1 < 4 * K ∧ i.1 / 4 = k.1 / 4 := (Finset.mem_filter.mp hk).2
        rw [dite_eq_left hc]
        simp only [hc.1, ↓reduceDIte, mul_zero]
    · intro k _ hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [dite_eq_right hk]
  · have htail : ∀ k : Fin d,
        blockDiag4 K r hd A₁ B₁ i k * blockDiag4 K r hd A₂ B₂ k j =
          if hk : ¬(k.1 < 4 * K) then
            B₁ ⟨i.1 - 4 * K, by omega⟩ ⟨k.1 - 4 * K, by omega⟩ *
              blockDiag4 K r hd A₂ B₂ k j
          else 0 := by
      intro k
      by_cases hk : k.1 < 4 * K
      · simp [blockDiag4, hi, hk]
      · simp [blockDiag4, hi, hk]
    simp_rw [htail]
    let S : Finset (Fin d) := Finset.univ.filter (fun k : Fin d => ¬(k.1 < 4 * K))
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _)]
    · by_cases hj : j.1 < 4 * K
      · simp only [blockDiag4, Matrix.of_apply, hi, hj, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro k hk
        have hc : ¬(k.1 < 4 * K) := (Finset.mem_filter.mp hk).2
        rw [dite_eq_left hc]
        simp only [hc, ↓reduceDIte, mul_zero]
      · simp only [blockDiag4, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.mul_apply]
        refine Finset.sum_bij (fun k hk =>
            (⟨k.1 - 4 * K, by have : ¬(k.1 < 4 * K) := (Finset.mem_filter.mp hk).2; omega⟩ : Fin r)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 : ¬(k₁.1 < 4 * K) := (Finset.mem_filter.mp hk₁).2
          have h2 : ¬(k₂.1 < 4 * K) := (Finset.mem_filter.mp hk₂).2
          have hm : k₁.1 - 4 * K = k₂.1 - 4 * K := congrArg Fin.val heq
          ext; omega
        · intro m _
          refine ⟨⟨4 * K + m.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          ext; dsimp only; omega
        · intro k hk
          have hc : ¬(k.1 < 4 * K) := (Finset.mem_filter.mp hk).2
          rw [dite_eq_left hc]
          simp only [hc, ↓reduceDIte]
    · intro k _ hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [dite_eq_right hk]

private lemma blockDiag4_det (K r : ℕ)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin r) (Fin r) ℝ) :
    (blockDiag4 K r rfl A B).det = A.det ^ K * B.det := by
  induction K with
  | zero =>
    let e : Fin (4 * 0 + r) ≃ Fin r := finCongr (by omega)
    have hrew : blockDiag4 0 r rfl A B = Matrix.reindex e.symm e.symm B := by
      ext i j
      simp [blockDiag4, Matrix.reindex_apply, Matrix.submatrix_apply, e]
      rfl
    rw [hrew, Matrix.det_reindex_self, pow_zero, one_mul]
  | succ K ih =>
    let e : Fin (4 * (K + 1) + r) ≃ Fin 4 ⊕ Fin (4 * K + r) :=
      { toFun := fun i =>
          if h : i.1 < 4 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 4, by omega⟩
        invFun := fun s => match s with
          | Sum.inl a => ⟨a.1, by omega⟩
          | Sum.inr b => ⟨b.1 + 4, by omega⟩
        left_inv := fun i => by
          by_cases h : i.1 < 4
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]; ext; dsimp only; omega
        right_inv := fun s => by
          cases s with
          | inl a =>
            have ha : a.1 < 4 := a.2
            simp only [ha, ↓reduceDIte]
          | inr b =>
            have hb : ¬(b.1 + 4 < 4) := by omega
            simp only [hb, ↓reduceDIte, Sum.inr.injEq]
            ext; dsimp only; omega }
    have hblk : Matrix.reindex e e (blockDiag4 (K + 1) r rfl A B) =
        Matrix.fromBlocks A 0 0 (blockDiag4 K r rfl A B) := by
      ext s₁ s₂
      cases s₁ with
      | inl a =>
        cases s₂ with
        | inl b =>
          have ha : a.1 < 4 * (K + 1) := by omega
          have hb : b.1 < 4 * (K + 1) := by omega
          have hq : a.1 / 4 = b.1 / 4 := by omega
          have hma : (⟨a.1 % 4, by omega⟩ : Fin 4) = a := by ext; dsimp only; omega
          have hmb : (⟨b.1 % 4, by omega⟩ : Fin 4) = b := by ext; dsimp only; omega
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
            blockDiag4, e, ha, hb, hq, hma, hmb]
        | inr b =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, blockDiag4, Matrix.of_apply, e, Equiv.coe_fn_symm_mk]
          have ha : a.1 < 4 * (K + 1) := by omega
          by_cases hb : b.1 + 4 < 4 * (K + 1)
          · have hq : a.1 / 4 ≠ b.1 / 4 + 1 := by omega
            simp [ha, hb, hq]
          · simp [ha, hb]
      | inr a =>
        cases s₂ with
        | inl b =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply, blockDiag4, Matrix.of_apply, e, Equiv.coe_fn_symm_mk]
          have hb : b.1 < 4 * (K + 1) := by omega
          by_cases ha : a.1 + 4 < 4 * (K + 1)
          · have hq : a.1 / 4 + 1 ≠ b.1 / 4 := by omega
            simp [ha, hb, hq]
          · simp [ha, hb]
        | inr b =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
            blockDiag4, Matrix.of_apply, e, Equiv.coe_fn_symm_mk]
          by_cases ha : a.1 < 4 * K <;> by_cases hb : b.1 < 4 * K
          · have ha' : a.1 + 4 < 4 * (K + 1) := by omega
            have hb' : b.1 + 4 < 4 * (K + 1) := by omega
            have hq : ((a.1 + 4) / 4 = (b.1 + 4) / 4) ↔ (a.1 / 4 = b.1 / 4) := by omega
            have hma : (⟨(a.1 + 4) % 4, by omega⟩ : Fin 4) = ⟨a.1 % 4, by omega⟩ := by
              ext; dsimp only; omega
            have hmb : (⟨(b.1 + 4) % 4, by omega⟩ : Fin 4) = ⟨b.1 % 4, by omega⟩ := by
              ext; dsimp only; omega
            simp only [ha, hb, ha', hb', hq, hma, hmb, ↓reduceDIte]
          · have ha' : a.1 + 4 < 4 * (K + 1) := by omega
            have hb' : ¬(b.1 + 4 < 4 * (K + 1)) := by omega
            simp [ha, hb, ha', hb']
          · have ha' : ¬(a.1 + 4 < 4 * (K + 1)) := by omega
            have hb' : b.1 + 4 < 4 * (K + 1) := by omega
            simp [ha, hb, ha', hb']
          · have ha' : ¬(a.1 + 4 < 4 * (K + 1)) := by omega
            have hb' : ¬(b.1 + 4 < 4 * (K + 1)) := by omega
            have hsa : (⟨a.1 + 4 - 4 * (K + 1), by omega⟩ : Fin r) = ⟨a.1 - 4 * K, by omega⟩ := by
              ext; dsimp only; omega
            have hsb : (⟨b.1 + 4 - 4 * (K + 1), by omega⟩ : Fin r) = ⟨b.1 - 4 * K, by omega⟩ := by
              ext; dsimp only; omega
            simp [ha, hb, ha', hb', hsa, hsb]
    have hdet1 : (blockDiag4 (K + 1) r rfl A B).det =
        (Matrix.reindex e e (blockDiag4 (K + 1) r rfl A B)).det :=
      (Matrix.det_reindex_self e _).symm
    rw [hdet1, hblk, Matrix.det_fromBlocks_zero₁₂, ih]
    ring

private lemma blockDiag4_det_eq {d : ℕ} (K r : ℕ) (hd : d = 4 * K + r)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin r) (Fin r) ℝ) :
    (blockDiag4 K r hd A B).det = A.det ^ K * B.det := by
  subst hd
  exact blockDiag4_det K r A B

/-- Elementary AM-GM support bound: `|⟨P B_x Pᵀ, B_y⟩| ≤ Rmax ∑_i |x_i|` whenever `|y_j| ≤ Rmax`. -/
private lemma abs_skewInner_conj_blockSkew_le (N : ℕ) (x y : Fin N → ℝ) (Rmax : ℝ)
    (hRmax : 0 ≤ Rmax) (hy : ∀ j, |y j| ≤ Rmax)
    (P : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ) :
    |skewInner (P.1 * blockSkew N x * P.1.transpose) (blockSkew N y)| ≤
      Rmax * ∑ i : Fin N, |x i| := by
  rw [skewInner_symm, skewInner_blockSkew N y (conj_blockSkew_transpose N x P)]
  -- Expand cartanProj N (P B_x Pᵀ) j = ∑_i x_i (P_{2j+1,2i+1} P_{2j,2i} - P_{2j+1,2i} P_{2j,2i+1})
  have hproj : ∀ j : Fin N,
      cartanProj N (P.1 * blockSkew N x * P.1.transpose) j =
        ∑ i : Fin N, x i *
          (P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ *
              P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1, by omega⟩ -
            P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩ *
              P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩) := by
    intro j
    unfold cartanProj
    set r1 : Fin (2 * N + 1) := ⟨2 * j.1 + 1, by omega⟩
    set r0 : Fin (2 * N + 1) := ⟨2 * j.1, by omega⟩
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ p : Fin (2 * N + 1),
        (∑ q : Fin (2 * N + 1), P.1 r1 p * blockSkew N x p q * P.1 r0 q) =
          if h : p.1 / 2 < N then
            if p.1 = 2 * (p.1 / 2) then
              -(x ⟨p.1 / 2, h⟩) * (P.1 r1 ⟨2 * (p.1 / 2), by omega⟩ * P.1 r0 ⟨2 * (p.1 / 2) + 1, by omega⟩)
            else
              x ⟨p.1 / 2, h⟩ * (P.1 r1 ⟨2 * (p.1 / 2) + 1, by omega⟩ * P.1 r0 ⟨2 * (p.1 / 2), by omega⟩)
          else 0 := by
      intro p
      by_cases hp : p.1 / 2 < N
      · rw [dite_eq_left hp]
        let i : Fin N := ⟨p.1 / 2, hp⟩
        by_cases hpe : p.1 = 2 * (p.1 / 2)
        · rw [ite_eq_left hpe]
          let q0 : Fin (2 * N + 1) := ⟨2 * i.1 + 1, by omega⟩
          have hp_eq : p = ⟨2 * i.1, by omega⟩ := by ext; exact hpe
          rw [Finset.sum_eq_single q0]
          · have hb : blockSkew N x p q0 = -x i := by
              rw [hp_eq]; exact (blockSkew_apply_pair N x i).1
            have hP1 : P.1 r1 p = P.1 r1 ⟨2 * (p.1 / 2), by omega⟩ := congrArg (P.1 r1) hp_eq
            rw [hb, hP1]; ring
          · intro q _ hq
            have h0 : blockSkew N x p q = 0 := by
              apply blockSkew_apply_other
              rintro ⟨m, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
              · apply hq; ext; dsimp only [q0, i]; omega
              · omega
            rw [h0, mul_zero, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ q0) hnot
        · rw [ite_eq_right hpe]
          let q0 : Fin (2 * N + 1) := ⟨2 * i.1, by omega⟩
          have hp_eq : p = ⟨2 * i.1 + 1, by omega⟩ := by ext; dsimp only [i]; omega
          rw [Finset.sum_eq_single q0]
          · have hb : blockSkew N x p q0 = x i := by
              rw [hp_eq]; exact (blockSkew_apply_pair N x i).2
            have hP1 : P.1 r1 p = P.1 r1 ⟨2 * (p.1 / 2) + 1, by omega⟩ := congrArg (P.1 r1) hp_eq
            rw [hb, hP1]; ring
          · intro q _ hq
            have h0 : blockSkew N x p q = 0 := by
              apply blockSkew_apply_other
              rintro ⟨m, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
              · omega
              · apply hq; ext; dsimp only [q0, i]; omega
            rw [h0, mul_zero, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ q0) hnot
      · rw [dite_eq_right hp]
        apply Finset.sum_eq_zero; intro q _
        have h0 : blockSkew N x p q = 0 := by
          apply blockSkew_apply_other
          rintro ⟨m, ⟨ha, _⟩ | ⟨ha, _⟩⟩ <;> omega
        rw [h0, mul_zero, zero_mul]
    simp_rw [hinner]
    let f : ℕ → ℝ := fun p =>
      if h : p / 2 < N then
        if p = 2 * (p / 2) then
          -(x ⟨p / 2, h⟩) * (P.1 r1 ⟨2 * (p / 2), by omega⟩ * P.1 r0 ⟨2 * (p / 2) + 1, by omega⟩)
        else
          x ⟨p / 2, h⟩ * (P.1 r1 ⟨2 * (p / 2) + 1, by omega⟩ * P.1 r0 ⟨2 * (p / 2), by omega⟩)
      else 0
    have hsum_range : (∑ p : Fin (2 * N + 1), f p.1) =
        ∑ i : Fin N, (f (2 * i.1) + f (2 * i.1 + 1)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : f (Fin.last (2 * N)).1 = 0 := by
        simp [f]
      rw [hlast, add_zero]
      have h2N : ∀ m : ℕ, m ≤ N → (∑ p ∈ Finset.range (2 * m), f p) =
          ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
          ring
      have hL : (∑ p : Fin (2 * N), f p.castSucc.1) = ∑ p ∈ Finset.range (2 * N), f p :=
        Fin.sum_univ_eq_sum_range f (2 * N)
      have hR : (∑ i : Fin N, (f (2 * i.1) + f (2 * i.1 + 1))) =
          ∑ i ∈ Finset.range N, (f (2 * i) + f (2 * i + 1)) :=
        Fin.sum_univ_eq_sum_range (fun i => f (2 * i) + f (2 * i + 1)) N
      rw [hL, hR, h2N N le_rfl]
    change (∑ p : Fin (2 * N + 1), f p.1) = _
    rw [hsum_range]
    apply Finset.sum_congr rfl; intro i _
    have hi2 := i.2
    have h1 : (2 * i.1) / 2 < N := by omega
    have h2 : 2 * i.1 = 2 * ((2 * i.1) / 2) := by omega
    have h3 : (2 * i.1 + 1) / 2 < N := by omega
    have h4 : ¬(2 * i.1 + 1 = 2 * ((2 * i.1 + 1) / 2)) := by omega
    have hs1 : (⟨(2 * i.1) / 2, h1⟩ : Fin N) = i := by ext; dsimp only; omega
    have hs2 : (⟨(2 * i.1 + 1) / 2, h3⟩ : Fin N) = i := by ext; dsimp only; omega
    have hidx1 : (⟨2 * ((2 * i.1) / 2), by omega⟩ : Fin (2 * N + 1)) = ⟨2 * i.1, by omega⟩ := by
      ext; dsimp only; omega
    have hidx2 : (⟨2 * ((2 * i.1) / 2) + 1, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * i.1 + 1, by omega⟩ := by
      ext; dsimp only; omega
    have hidx3 : (⟨2 * ((2 * i.1 + 1) / 2), by omega⟩ : Fin (2 * N + 1)) = ⟨2 * i.1, by omega⟩ := by
      ext; dsimp only; omega
    have hidx4 : (⟨2 * ((2 * i.1 + 1) / 2) + 1, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * i.1 + 1, by omega⟩ := by
      ext; dsimp only; omega
    simp only [f]
    rw [dite_eq_left h1, ite_eq_left h2, dite_eq_left h3, ite_eq_right h4, hs1, hs2,
      hidx1, hidx2, hidx3, hidx4]
    ring
  simp_rw [hproj, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol_norm : ∀ c : Fin (2 * N + 1), ∑ p : Fin (2 * N + 1), (P.1 p c) ^ 2 = 1 := by
    intro c
    have horth : P.1.transpose * P.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using P.2.1.1
    have h := congrFun (congrFun horth c) c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    simpa [sq] using h
  have hcol_pairs : ∀ c : Fin (2 * N + 1),
      ∑ j : Fin N, ((P.1 ⟨2 * j.1, by omega⟩ c) ^ 2 + (P.1 ⟨2 * j.1 + 1, by omega⟩ c) ^ 2) ≤ 1 := by
    intro c
    let g : ℕ → ℝ := fun p => if hp : p < 2 * N + 1 then (P.1 ⟨p, hp⟩ c) ^ 2 else 0
    have h2N : ∀ m : ℕ, m ≤ N →
        (∑ j ∈ Finset.range m, (g (2 * j) + g (2 * j + 1))) = ∑ p ∈ Finset.range (2 * m), g p := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
        ring
    have hL : (∑ j : Fin N, ((P.1 ⟨2 * j.1, by omega⟩ c) ^ 2 + (P.1 ⟨2 * j.1 + 1, by omega⟩ c) ^ 2)) =
        ∑ j ∈ Finset.range N, (g (2 * j) + g (2 * j + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => g (2 * j) + g (2 * j + 1)) N]
      apply Finset.sum_congr rfl; intro j _
      have hj2 := j.2
      simp only [g, show 2 * j.1 < 2 * N + 1 by omega, show 2 * j.1 + 1 < 2 * N + 1 by omega, ↓reduceDIte]
    have hR : (∑ p : Fin (2 * N + 1), (P.1 p c) ^ 2) =
        (∑ p ∈ Finset.range (2 * N), g p) + (P.1 (Fin.last (2 * N)) c) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range g (2 * N)]
      apply Finset.sum_congr rfl; intro p _
      simp only [g, show p.1 < 2 * N + 1 by omega, ↓reduceDIte]; rfl
    rw [hL, h2N N le_rfl]
    linarith [hcol_norm c, sq_nonneg (P.1 (Fin.last (2 * N)) c)]
  calc
    |∑ i : Fin N, ∑ j : Fin N, y j * (x i *
        (P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ * P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1, by omega⟩ -
         P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩ * P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩))|
      ≤ ∑ i : Fin N, |∑ j : Fin N, y j * (x i *
          (P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ * P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1, by omega⟩ -
           P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩ * P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, (Rmax * |x i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hfac : (∑ j : Fin N, y j * (x i *
            (P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ * P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1, by omega⟩ -
             P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩ * P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩))) =
            x i * ∑ j : Fin N, y j *
              (P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ * P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1, by omega⟩ -
               P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩ * P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hfac, abs_mul, mul_comm Rmax |x i|]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hsum_le : |∑ j : Fin N, y j *
            (P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ * P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1, by omega⟩ -
             P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩ * P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩)| ≤
            (Rmax / 2) *
              ((∑ j : Fin N, ((P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1, by omega⟩) ^ 2 +
                  (P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩) ^ 2)) +
               (∑ j : Fin N, ((P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩) ^ 2 +
                  (P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩) ^ 2))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          have hab : ∀ a b c d : ℝ, |a * b - c * d| ≤ (b ^ 2 + c ^ 2 + (d ^ 2 + a ^ 2)) / 2 := by
            intro a b c d
            have h1 : |a * b - c * d| ≤ |a * b| + |c * d| := abs_sub _ _
            have h2 : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
              rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
            have h3 : |c * d| ≤ (c ^ 2 + d ^ 2) / 2 := by
              rw [abs_mul]; nlinarith [sq_nonneg (|c| - |d|), sq_abs c, sq_abs d]
            linarith
          have hterm := hab
            (P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩)
            (P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1, by omega⟩)
            (P.1 ⟨2 * j.1 + 1, by omega⟩ ⟨2 * i.1, by omega⟩)
            (P.1 ⟨2 * j.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩)
          have hmul := mul_le_mul (hy j) hterm (abs_nonneg _) hRmax
          linarith
        have hc1 := hcol_pairs ⟨2 * i.1, by omega⟩
        have hc2 := hcol_pairs ⟨2 * i.1 + 1, by omega⟩
        nlinarith

/-- Shared helper turning any `SO(3)`-equivariant skew pencil into a compactly supported,
rotationally invariant 3D probability measure with characteristic function `H_N(X, Y; ‖k‖)`. -/
private lemma pencil_measure_of_equivariant (N : ℕ) (X Y : Fin N → ℝ) (Rmax : ℝ)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ j, 0 ≤ Y j) (hRmax : 0 ≤ Rmax) (hY_le : ∀ j, Real.sqrt (Y j) ≤ Rmax)
    (D : Vec3 → Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ)
    (hD_add : ∀ k₁ k₂, D (k₁ + k₂) = D k₁ + D k₂)
    (hD_smul : ∀ (c : ℝ) (k : Vec3), D (c • k) = c • D k)
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ)
    (hQ_conj : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : Vec3),
      (Q R).1 * D k * (Q R).1.transpose = D (WithLp.toLp 2 (R.1.mulVec k.ofLp)))
    (hD_e0 : ∃ P0 : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      P0.1 * D (WithLp.toLp 2 ![1, 0, 0]) * P0.1.transpose =
        blockSkew N (fun j => Real.sqrt (Y j))) :
    ∃ μ : Measure Vec3,
      IsProbabilityMeasure μ ∧
      (∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        μ.map (fun z : Vec3 => WithLp.toLp 2 (R.1.mulVec z.ofLp)) = μ) ∧
      μ (Metric.closedBall (0 : Vec3) (Rmax * ∑ i, Real.sqrt (X i)))ᶜ = 0 ∧
      ∀ k : Vec3,
        ∫ z, Complex.exp (Complex.I * (inner ℝ k z : ℂ)) ∂μ =
          (harishChandraH N X Y ‖k‖ : ℂ) := by
  let e : Fin 3 → Vec3 := fun m => WithLp.toLp 2 (Pi.single m (1 : ℝ))
  let B : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ := blockSkew N (fun i => Real.sqrt (X i))
  let Z : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ → Vec3 := fun O =>
    WithLp.toLp 2 fun m : Fin 3 => skewInner (O.1 * B * O.1.transpose) (D (e m))
  have hZ_cont : Continuous Z := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun m => ?_)
    have hmul : Continuous (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
        (O.1 * B * O.1.transpose) * D (e m)) :=
      (continuous_conj_blockSkew N (fun i => Real.sqrt (X i))).matrix_mul continuous_const
    unfold skewInner
    exact continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_matrix_apply hmul p p)
  have hZ_meas : Measurable Z := hZ_cont.measurable
  -- Inner product ⟨k, Z O⟩ = skewInner (O B Oᵀ) (D k)
  have hinner_Z : ∀ (k : Vec3) (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ),
      inner ℝ k (Z O) = skewInner (O.1 * B * O.1.transpose) (D k) := by
    intro k O
    have hk_decomp : k = (k 0) • e 0 + (k 1) • e 1 + (k 2) • e 2 := by
      ext m; fin_cases m <;> simp [e]
    have hDk : D k = (k 0) • D (e 0) + (k 1) • D (e 1) + (k 2) • D (e 2) := by
      conv_lhs => rw [hk_decomp]
      rw [hD_add, hD_add, hD_smul, hD_smul, hD_smul]
    rw [hDk, skewInner_symm, skewInner_add_left, skewInner_add_left,
      skewInner_smul_left, skewInner_smul_left, skewInner_smul_left,
      skewInner_symm (D (e 0)), skewInner_symm (D (e 1)), skewInner_symm (D (e 2))]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Z, RCLike.inner_apply, conj_trivial]
    ring
  -- For every k, D k is SO(2N+1)-conjugate to ‖k‖ • blockSkew N (√Y)
  rcases hD_e0 with ⟨P0, hP0⟩
  have hD_conj_k : ∀ k : Vec3, ∃ S : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      S.1 * D k * S.1.transpose = blockSkew N (fun j => ‖k‖ * Real.sqrt (Y j)) := by
    intro k
    rcases exists_SO3_mulVec_e0 k with ⟨R, hR⟩
    have hke : WithLp.toLp 2 ![‖k‖, 0, 0] = ‖k‖ • (WithLp.toLp 2 ![1, 0, 0] : Vec3) := by
      ext i; fin_cases i <;> simp
    have hDR : (Q R).1 * D (WithLp.toLp 2 ![‖k‖, 0, 0]) * (Q R).1.transpose = D k := by
      rw [hQ_conj R, hR]
    refine ⟨P0 * (Q R)⁻¹, ?_⟩
    have hQinv : (Q R)⁻¹.1 = (Q R).1.transpose := rfl
    have hQQ : (Q R).1.transpose * (Q R).1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Q R).2.1.1
    have hstep1 : (Q R)⁻¹.1 * D k * (Q R)⁻¹.1.transpose = D (WithLp.toLp 2 ![‖k‖, 0, 0]) := by
      rw [← hDR, hQinv, Matrix.transpose_transpose]
      calc
        (Q R).1.transpose * ((Q R).1 * D (WithLp.toLp 2 ![‖k‖, 0, 0]) * (Q R).1.transpose) * (Q R).1
          = ((Q R).1.transpose * (Q R).1) * D (WithLp.toLp 2 ![‖k‖, 0, 0]) * ((Q R).1.transpose * (Q R).1) := by
            simp only [Matrix.mul_assoc]
        _ = D (WithLp.toLp 2 ![‖k‖, 0, 0]) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
    calc
      (P0 * (Q R)⁻¹).1 * D k * (P0 * (Q R)⁻¹).1.transpose
        = P0.1 * ((Q R)⁻¹.1 * D k * (Q R)⁻¹.1.transpose) * P0.1.transpose := by
          simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P0.1 * D (WithLp.toLp 2 ![‖k‖, 0, 0]) * P0.1.transpose := by rw [hstep1]
      _ = ‖k‖ • (P0.1 * D (WithLp.toLp 2 ![1, 0, 0]) * P0.1.transpose) := by
          rw [hke, hD_smul, Matrix.mul_smul, Matrix.smul_mul]
      _ = blockSkew N (fun j => ‖k‖ * Real.sqrt (Y j)) := by
          rw [hP0, ← blockSkew_smul]
  -- SO(3)-equivariance of Z: R (Z O) = Z (Q R * O)
  have hZ_equiv : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ),
      WithLp.toLp 2 (R.1.mulVec (Z O).ofLp) = Z (Q R * O) := by
    intro R O
    apply ext_inner_left ℝ
    intro k
    have hadj : inner ℝ k (WithLp.toLp 2 (R.1.mulVec (Z O).ofLp)) =
        inner ℝ (WithLp.toLp 2 (R.1.transpose.mulVec k.ofLp)) (Z O) := by
      simp only [PiLp.inner_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
      ring
    rw [hadj, hinner_Z, hinner_Z]
    have hDR : D (WithLp.toLp 2 (R.1.transpose.mulVec k.ofLp)) =
        (Q R).1.transpose * D k * (Q R).1 := by
      have h1 := hQ_conj R (WithLp.toLp 2 (R.1.transpose.mulVec k.ofLp))
      have hRR : R.1 * R.1.transpose = 1 := R.2.1.2
      have hmulv : WithLp.toLp 2 (R.1.mulVec (WithLp.toLp 2 (R.1.transpose.mulVec k.ofLp)).ofLp) = k := by
        ext i
        simp only [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
      rw [hmulv] at h1
      have hQQ : (Q R).1.transpose * (Q R).1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Q R).2.1.1
      calc
        D (WithLp.toLp 2 (R.1.transpose.mulVec k.ofLp))
          = ((Q R).1.transpose * (Q R).1) * D (WithLp.toLp 2 (R.1.transpose.mulVec k.ofLp)) *
              ((Q R).1.transpose * (Q R).1) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
        _ = (Q R).1.transpose * ((Q R).1 * D (WithLp.toLp 2 (R.1.transpose.mulVec k.ofLp)) *
              (Q R).1.transpose) * (Q R).1 := by simp only [Matrix.mul_assoc]
        _ = (Q R).1.transpose * D k * (Q R).1 := by rw [h1]
    rw [hDR]
    have hconj := skewInner_conj (Q R) (O.1 * B * O.1.transpose) ((Q R).1.transpose * D k * (Q R).1)
    have hQQ1 : (Q R).1 * (Q R).1.transpose = 1 := (Q R).2.1.2
    have hDsim : (Q R).1 * ((Q R).1.transpose * D k * (Q R).1) * (Q R).1.transpose = D k := by
      calc
        (Q R).1 * ((Q R).1.transpose * D k * (Q R).1) * (Q R).1.transpose
          = ((Q R).1 * (Q R).1.transpose) * D k * ((Q R).1 * (Q R).1.transpose) := by
            simp only [Matrix.mul_assoc]
        _ = D k := by rw [hQQ1, Matrix.one_mul, Matrix.mul_one]
    rw [← hconj, hDsim]
    congr 1
    simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  -- Pointwise norm bound ‖Z O‖ ≤ Rmax * ∑ √X_i
  have hZ_bound : ∀ O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ,
      ‖Z O‖ ≤ Rmax * ∑ i : Fin N, Real.sqrt (X i) := by
    intro O
    by_cases h0 : Z O = 0
    · rw [h0, norm_zero]
      exact mul_nonneg hRmax (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
    · have hpos : 0 < ‖Z O‖ := norm_pos_iff.mpr h0
      let u : Vec3 := (‖Z O‖)⁻¹ • Z O
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hinner_u : inner ℝ u (Z O) = ‖Z O‖ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul]
      rcases hD_conj_k u with ⟨S, hS⟩
      rw [hu_norm] at hS
      have hS' : S.1 * D u * S.1.transpose = blockSkew N (fun j => Real.sqrt (Y j)) := by
        simpa using hS
      have heq : ‖Z O‖ = skewInner ((S * O).1 * B * (S * O).1.transpose)
          (blockSkew N (fun j => Real.sqrt (Y j))) := by
        rw [← hinner_u, hinner_Z u O, ← skewInner_conj S, hS']
        congr 1
        simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      have hle := abs_skewInner_conj_blockSkew_le N (fun i => Real.sqrt (X i))
        (fun j => Real.sqrt (Y j)) Rmax hRmax
        (fun j => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hY_le j) (S * O)
      have habs_x : (∑ i : Fin N, |Real.sqrt (X i)|) = ∑ i : Fin N, Real.sqrt (X i) :=
        Finset.sum_congr rfl fun i _ => abs_of_nonneg (Real.sqrt_nonneg _)
      rw [habs_x] at hle
      exact (le_abs_self _).trans (heq ▸ hle)
  -- Pushforward measure μ := (haarSO (2*N+1)).map Z
  let μ : Measure Vec3 := (haarSO (2 * N + 1)).map Z
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hZ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨μ, hμ_prob, ?_, ?_, ?_⟩
  · -- SO(3)-invariance
    intro R
    let fR : Vec3 → Vec3 := fun z => WithLp.toLp 2 (R.1.mulVec z.ofLp)
    have hfR_eq : fR = fun z => (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i => ∑ j : Fin 3, R.1 i j * (EuclideanSpace.equiv (Fin 3) ℝ z) j) := by
      funext z; rfl
    have hfR_cont : Continuous fR := by
      rw [hfR_eq]
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        (continuous_pi fun i => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous))
    have hcomp : fR ∘ Z = Z ∘ (fun O => Q R * O) := funext fun O => hZ_equiv R O
    calc
      μ.map fR = (haarSO (2 * N + 1)).map (fR ∘ Z) :=
        Measure.map_map hfR_cont.measurable hZ_meas
      _ = (haarSO (2 * N + 1)).map (Z ∘ (fun O => Q R * O)) := by rw [hcomp]
      _ = ((haarSO (2 * N + 1)).map (fun O => Q R * O)).map Z :=
        (Measure.map_map hZ_meas (continuous_const.mul continuous_id).measurable).symm
      _ = μ := by rw [map_mul_left_eq_self (haarSO (2 * N + 1)) (Q R)]
  · -- Compact support inside closedBall 0 (Rmax * ∑ √X_i)
    rw [Measure.map_apply hZ_meas Metric.isClosed_closedBall.measurableSet.compl]
    have hempty : Z ⁻¹' (Metric.closedBall (0 : Vec3) (Rmax * ∑ i, Real.sqrt (X i)))ᶜ = ∅ := by
      ext O
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
        Set.mem_empty_iff_false, iff_false, not_not]
      exact hZ_bound O
    rw [hempty, measure_empty]
  · -- Characteristic function = harishChandraH N X Y ‖k‖
    intro k
    have hint_cont : Continuous (fun z : Vec3 => Complex.exp (Complex.I * (inner ℝ k z : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    rw [integral_map hZ_meas.aemeasurable hint_cont.aestronglyMeasurable]
    simp_rw [hinner_Z k]
    rcases hD_conj_k k with ⟨S, hS⟩
    have hrew : (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
        Complex.exp (Complex.I * (skewInner (O.1 * B * O.1.transpose) (D k) : ℂ))) =
        fun O => Complex.exp (Complex.I * (‖k‖ : ℂ) *
          (skewInner ((S * O).1 * B * (S * O).1.transpose)
            (blockSkew N (fun j => Real.sqrt (Y j))) : ℂ)) := by
      funext O
      rw [← skewInner_conj S (O.1 * B * O.1.transpose) (D k), hS, blockSkew_smul,
        skewInner_symm, skewInner_smul_left, skewInner_symm]
      have hmul : (S * O).1 * B * (S * O).1.transpose =
          S.1 * (O.1 * B * O.1.transpose) * S.1.transpose := by
        simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hmul]; congr 1; push_cast; ring
    rw [hrew, integral_mul_left_eq_self (fun O : Matrix.specialOrthogonalGroup (Fin (2 * N + 1)) ℝ =>
      Complex.exp (Complex.I * (‖k‖ : ℂ) *
        (skewInner (O.1 * B * O.1.transpose)
          (blockSkew N (fun j => Real.sqrt (Y j))) : ℂ))) S]
    exact part2_orbital_integral N X Y ‖k‖ hX hY

private lemma quatMat_e0_apply (a b : Fin 4) :
    quatMat (WithLp.toLp 2 ![1, 0, 0]) a b =
      if (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 2 ∧ b.1 = 3) then -1
      else if (a.1 = 1 ∧ b.1 = 0) ∨ (a.1 = 3 ∧ b.1 = 2) then 1
      else 0 := by
  fin_cases a <;> fin_cases b <;> simp [quatMat]

private lemma cyc3_crossMat_e0_apply (a b : Fin 3) :
    (Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] : Matrix (Fin 3) (Fin 3) ℝ) a b =
      if a.1 = 0 ∧ b.1 = 1 then -1
      else if a.1 = 1 ∧ b.1 = 0 then 1
      else 0 := by
  fin_cases a <;> fin_cases b <;> simp

/-- Section 4.1 and Lemma 1, orbital integral on `SO(2N+1)`, for nonnegative entries of `X` and `Y`.
(1) `H_N(X, Y; 0) = 1`, and for distinct entries and `t ≠ 0` the series `H_N` is the determinant
quotient of Eq. (10).
(2) `H_N(X, Y; t)` is the Haar integral of Eq. (11).
(3) For `N = 2K` with `Y = (A₀, …, A₀)` and for `N = 2K + 1` with `Y = (A₀, …, A₀, r²)` the
function `k ↦ H_N(X, Y; ‖k‖)` on `ℝ³` is the characteristic function of a rotation invariant
probability measure with the support bound of Eq. (12). -/
theorem lem1_harish_chandra_quaternionic_pencil :
    (∀ (N : ℕ) (X Y : Fin N → ℝ) (t : ℝ),
      1 ≤ N → (∀ i, 0 ≤ X i) → (∀ j, 0 ≤ Y j) →
      harishChandraH N X Y 0 = 1 ∧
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
  refine ⟨fun N X Y t hN hX hY => part1_det_identity N X Y t hN hX hY,
    fun N X Y t _hN hX hY => part2_orbital_integral N X Y t hX hY, ?_⟩
  intro K A0 r _hK hA0 hr
  constructor
  · -- Even case N = 2*K, d = 4*K + 1
    intro X hX
    have hd : 2 * (2 * K) + 1 = 4 * K + 1 := by omega
    let D : Vec3 → Matrix (Fin (2 * (2 * K) + 1)) (Fin (2 * (2 * K) + 1)) ℝ :=
      fun k => blockDiag4 K 1 hd (Real.sqrt A0 • quatMat k) 0
    let Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ →
        Matrix.specialOrthogonalGroup (Fin (2 * (2 * K) + 1)) ℝ := fun R =>
      ⟨blockDiag4 K 1 hd (lift4Mat R.1) 1, by
        rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
        refine ⟨?_, ?_⟩
        · have hRR : R.1 * R.1.transpose = 1 := R.2.1.2
          rw [blockDiag4_transpose, blockDiag4_mul, lift4Mat_transpose, lift4Mat_mul,
            hRR, lift4Mat_one, Matrix.transpose_one, Matrix.mul_one, blockDiag4_one]
        · have hRdet : R.1.det = 1 := R.2.2
          rw [blockDiag4_det_eq, lift4Mat_det, hRdet, one_pow, Matrix.det_one, mul_one]⟩
    refine pencil_measure_of_equivariant (2 * K) X (fun _ => A0) (Real.sqrt A0) hX
      (fun _ => hA0.le) (Real.sqrt_nonneg _) (fun _ => le_rfl) D ?_ ?_ Q ?_ ?_
    · intro k₁ k₂; simp only [D, quatMat_add, smul_add, ← blockDiag4_add, add_zero]
    · intro c k; simp only [D, quatMat_smul, smul_comm c (Real.sqrt A0), ← blockDiag4_smul, smul_zero]
    · intro R k
      change blockDiag4 K 1 hd (lift4Mat R.1) 1 *
          blockDiag4 K 1 hd (Real.sqrt A0 • quatMat k) 0 *
          (blockDiag4 K 1 hd (lift4Mat R.1) 1).transpose = _
      rw [blockDiag4_transpose, blockDiag4_mul, blockDiag4_mul,
        Matrix.mul_smul, Matrix.smul_mul, quatMat_conj_SO3]
      simp [D]
    · refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      ext p q
      simp only [D, blockDiag4, blockSkew, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hp : p.1 < 4 * K
      · have hp2 : p.1 / 2 < 2 * K := by omega
        simp only [hp, hp2, ↓reduceDIte]
        by_cases hq : q.1 < 4 * K
        · simp only [hq, ↓reduceDIte]
          by_cases hblk : p.1 / 4 = q.1 / 4
          · simp only [hblk, ↓reduceIte]
            rw [quatMat_e0_apply]
            dsimp only
            split_ifs <;> first | (exfalso; omega) | ring
          · simp only [hblk, ↓reduceIte]
            split_ifs <;> first | rfl | omega
        · simp only [hq, ↓reduceDIte]
          split_ifs <;> first | rfl | omega
      · have hp2 : ¬(p.1 / 2 < 2 * K) := by omega
        simp only [hp, hp2, ↓reduceDIte]
        split_ifs <;> simp
  · -- Odd case N = 2*K + 1, d = 4*K + 3
    intro X hX
    have hd : 2 * (2 * K + 1) + 1 = 4 * K + 3 := by omega
    let Y : Fin (2 * K + 1) → ℝ := Fin.snoc (fun _ => A0) (r ^ 2)
    have hY_nn : ∀ j, 0 ≤ Y j := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [Y, sq_nonneg]
      · simp [Y, hA0.le]
    have hY_le : ∀ j, Real.sqrt (Y j) ≤ max (Real.sqrt A0) r := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [Y, Real.sqrt_sq hr]
      · simp [Y]
    let D : Vec3 → Matrix (Fin (2 * (2 * K + 1) + 1)) (Fin (2 * (2 * K + 1) + 1)) ℝ :=
      fun k => blockDiag4 K 3 hd (Real.sqrt A0 • quatMat k) (r • crossMat k)
    let Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ →
        Matrix.specialOrthogonalGroup (Fin (2 * (2 * K + 1) + 1)) ℝ := fun R =>
      ⟨blockDiag4 K 3 hd (lift4Mat R.1) R.1, by
        rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
        refine ⟨?_, ?_⟩
        · have hRR : R.1 * R.1.transpose = 1 := R.2.1.2
          rw [blockDiag4_transpose, blockDiag4_mul, lift4Mat_transpose, lift4Mat_mul,
            hRR, lift4Mat_one, blockDiag4_one]
        · have hRdet : R.1.det = 1 := R.2.2
          rw [blockDiag4_det_eq, lift4Mat_det, hRdet, one_pow, mul_one]⟩
    refine pencil_measure_of_equivariant (2 * K + 1) X Y (max (Real.sqrt A0) r) hX
      hY_nn (le_trans hr (le_max_right _ _)) hY_le D ?_ ?_ Q ?_ ?_
    · intro k₁ k₂; simp only [D, quatMat_add, crossMat_add, smul_add, ← blockDiag4_add]
    · intro c k; simp only [D, quatMat_smul, crossMat_smul, smul_comm c (Real.sqrt A0),
        smul_comm c r, ← blockDiag4_smul]
    · intro R k
      change blockDiag4 K 3 hd (lift4Mat R.1) R.1 *
          blockDiag4 K 3 hd (Real.sqrt A0 • quatMat k) (r • crossMat k) *
          (blockDiag4 K 3 hd (lift4Mat R.1) R.1).transpose = _
      rw [blockDiag4_transpose, blockDiag4_mul, blockDiag4_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        quatMat_conj_SO3, crossMat_conj_SO3]
    · let P0 : Matrix.specialOrthogonalGroup (Fin (2 * (2 * K + 1) + 1)) ℝ :=
        ⟨blockDiag4 K 3 hd 1 cyc3Mat, by
          rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
          refine ⟨?_, ?_⟩
          · rw [blockDiag4_transpose, blockDiag4_mul, Matrix.transpose_one, Matrix.mul_one,
              cyc3Mat_mul_transpose, blockDiag4_one]
          · rw [blockDiag4_det_eq, Matrix.det_one, one_pow, cyc3Mat_det, one_mul]⟩
      refine ⟨P0, ?_⟩
      change blockDiag4 K 3 hd 1 cyc3Mat *
          blockDiag4 K 3 hd (Real.sqrt A0 • quatMat (WithLp.toLp 2 ![1, 0, 0]))
            (r • crossMat (WithLp.toLp 2 ![1, 0, 0])) *
          (blockDiag4 K 3 hd 1 cyc3Mat).transpose = _
      rw [blockDiag4_transpose, blockDiag4_mul, blockDiag4_mul, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      have hcyc : cyc3Mat * crossMat (WithLp.toLp 2 ![1, 0, 0]) * cyc3Mat.transpose =
          Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [cyc3Mat, crossMat, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hcyc]
      ext p q
      simp only [blockDiag4, blockSkew, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hp : p.1 < 4 * K
      · have hp2 : p.1 / 2 < 2 * K + 1 := by omega
        have hY_lt : Y ⟨p.1 / 2, hp2⟩ = A0 := by
          simp [Y, Fin.snoc, show p.1 / 2 < 2 * K by omega]
        simp only [hp, hp2, ↓reduceDIte, hY_lt]
        by_cases hq : q.1 < 4 * K
        · simp only [hq, ↓reduceDIte]
          by_cases hblk : p.1 / 4 = q.1 / 4
          · simp only [hblk, ↓reduceIte]
            rw [quatMat_e0_apply]
            dsimp only
            split_ifs <;> first | (exfalso; omega) | ring
          · simp only [hblk, ↓reduceIte]
            split_ifs <;> first | rfl | omega
        · simp only [hq, ↓reduceDIte]
          split_ifs <;> first | rfl | omega
      · by_cases hq : q.1 < 4 * K
        · simp only [hp, hq, ↓reduceDIte]
          split_ifs <;> first | rfl | omega
        · simp only [hp, hq, ↓reduceDIte]
          have hcv := cyc3_crossMat_e0_apply ⟨p.1 - 4 * K, by omega⟩ ⟨q.1 - 4 * K, by omega⟩
          simp only [Matrix.of_apply] at hcv
          rw [hcv]
          by_cases hp2 : p.1 / 2 < 2 * K + 1
          · have hY_last : Y ⟨p.1 / 2, hp2⟩ = r ^ 2 := by
              have hval : (⟨p.1 / 2, hp2⟩ : Fin (2 * K + 1)) = Fin.last (2 * K) := by
                ext; simp only [Fin.val_last]; omega
              rw [hval]; simp [Y]
            simp only [hp2, ↓reduceDIte, hY_last, Real.sqrt_sq hr]
            split_ifs <;> first | (exfalso; omega) | ring
          · simp only [hp2, ↓reduceDIte]
            split_ifs <;> first | (exfalso; omega) | ring

end Part3QuaternionicPencil

end DarkMatterRotation
