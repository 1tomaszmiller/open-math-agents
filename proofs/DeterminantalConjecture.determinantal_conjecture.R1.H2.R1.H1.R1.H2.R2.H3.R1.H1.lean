import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2_H3_R1
import Mathlib

-- Adapted from Wylie Qian's seven-contact normalization, Apache-2.0.
-- Source: https://github.com/wylie-qian/marcus-de-oliveira-4d/tree/ee24f040189a568bdace4b5bacfee8ff7cd69526
-- The input here is any rank-two matrix. The application is the December H3.

/-! The canonical seven-contact proof. -/

namespace OMA.MDO4.SpectralMatching

open scoped BigOperators Matrix

open Matrix

set_option maxRecDepth 8000 in
def basisIndex : Fin 14 → Fin 24 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 16, 18]

end OMA.MDO4.SpectralMatching

namespace MDO4.Certificate

open scoped BigOperators

abbrev Perm := Equiv.Perm (Fin 4)

def code (σ : Perm) : ℕ :=
  1111 + 1000 * (σ 0).val + 100 * (σ 1).val + 10 * (σ 2).val + (σ 3).val

noncomputable section

end

end MDO4.Certificate

namespace OMA.MDO4.RelaxedOrders

abbrev Perm := Equiv.Perm (Fin 4)

def permutation : Fin 24 → Perm := ![
  ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
  ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
  ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩,
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
  ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩,
  ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
  ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩,
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
  ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
  ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩,
  ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩,
  ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩,
  ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩,
  ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩,
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩,
  ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩,
  ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩,
  ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩,
  ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩,
  ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩,
  ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩,
  ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩]

end OMA.MDO4.RelaxedOrders

namespace OMA.MDO4.SpectralCubic

open scoped BigOperators Matrix Topology

open Matrix SpectralMatching

open RelaxedOrders (permutation)

set_option maxRecDepth 8000 in
def products {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 24 → K :=
  fun p => ∏ i, A i (permutation p i)

set_option maxRecDepth 8000 in
def coordinates {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 14 → K :=
  fun i => products A (basisIndex i)

set_option maxRecDepth 8000 in
private def otherIndices (i : Fin 4) : Fin 3 → Fin 4 :=
  (![![1,2,3], ![0,2,3], ![0,1,3], ![0,1,2]] : Fin 4 → Fin 3 → Fin 4) i

set_option maxRecDepth 8000 in
def minor3 {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) : K :=
  (A.submatrix (otherIndices i) (otherIndices j)).det

set_option maxRecDepth 8000 in
private theorem minor3_expand {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    minor3 A i j =
      let z r s := A (otherIndices i r) (otherIndices j s)
      z 0 0 * z 1 1 * z 2 2 - z 0 0 * z 1 2 * z 2 1
      - z 0 1 * z 1 0 * z 2 2 + z 0 1 * z 1 2 * z 2 0
      + z 0 2 * z 1 0 * z 2 1 - z 0 2 * z 1 1 * z 2 0 :=
  Matrix.det_fin_three (A.submatrix (otherIndices i) (otherIndices j))

set_option maxRecDepth 8000 in
theorem minors_eq_zero_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) : ∀ i j, minor3 A i j = 0 := by
  intro i j
  by_contra h
  have hl := Matrix.rank_of_det_ne_zero h
  have hu := (Matrix.rank_submatrix_le A (otherIndices i) (otherIndices j)).trans hr
  rw [hl] at hu
  norm_num at hu

set_option maxRecDepth 8000 in
def interpolate {K : Type*} [CommRing K] (x : Fin 14 → K) : Fin 24 → K :=
  ![x 0, x 1, x 2, x 3, x 4, x 0 - x 1 - x 2 + x 3 + x 4,
    x 5, x 6, x 7, x 8, x 9, x 5 - x 6 - x 7 + x 8 + x 9,
    x 10, x 11, x 0 - x 2 - x 5 + x 7 + x 10, x 1 - x 3 - x 6 + x 8 + x 11,
    x 12, -x 0 + x 1 + x 2 - x 3 + x 5 - x 6 - x 7 + x 8 + x 12,
    x 13, x 5 - x 6 - x 10 + x 11 + x 13, x 1 - x 4 - x 6 + x 9 + x 13,
    x 1 + x 2 - x 3 - x 4 + x 5 - 2*x 6 - x 7 + x 8 + x 9 - x 10 + x 11 + x 13,
    -x 0 + x 1 + x 2 - x 4 + x 5 - x 6 - x 10 + x 12 + x 13,
    -x 0 + x 1 + 2*x 2 - x 3 - x 4 + x 5 - x 6 - x 7 + x 8 - x 10 + x 12 + x 13]

set_option maxRecDepth 8000 in
private def interpolationMinors {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) : Fin 24 → K :=
  let m i j := A i j * minor3 A i j
  ![0, 0, 0, 0, 0, -m 0 0, 0, 0, 0, 0, 0, -m 0 1, 0, 0, -m 3 3, -m 2 3,
    0, -m 0 2 - m 2 3 + m 3 3, 0, -m 1 0, -m 3 2,
    m 0 3 - m 1 0 - m 1 2 - m 3 2, -m 2 0 - m 3 2 + m 3 3,
    m 0 0 - m 1 0 - m 1 2 - m 3 1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem products_interpolation_formula {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (p : Fin 24) :
    products A p - interpolate (coordinates A) p = interpolationMinors A p := by
  fin_cases p <;>
    simp [interpolate, coordinates, products, permutation, basisIndex, Fin.prod_univ_four,
      interpolationMinors, minor3_expand, otherIndices] <;> ring

set_option maxRecDepth 8000 in
theorem interpolate_coordinates_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) : interpolate (coordinates A) = products A := by
  have hm := minors_eq_zero_of_rank_le_two A hr
  funext p
  symm
  apply sub_eq_zero.mp
  rw [products_interpolation_formula]
  fin_cases p <;> simp [interpolationMinors, hm]

end OMA.MDO4.SpectralCubic

namespace OMA.MDO4

open scoped BigOperators ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def weight (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) : ℝ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det).re

end OMA.MDO4

namespace OMA.MDO4.DenseNodes

open scoped BigOperators

noncomputable def liftedVertex {n : Type*} (i j l : n) (c : n → ℂ)
    (σ : Equiv.Perm n) : ℂ × ℂ :=
  let P := c (σ i) * (1 + c (σ j))
  (P, P * c (σ l))

noncomputable def coordinateFunctional (a : Fin 4 → ℝ) : (ℂ × ℂ) →ₗ[ℝ] ℝ :=
  a 0 • (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℂ)) +
  a 1 • (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℂ)) +
  a 2 • (Complex.reLm.comp (LinearMap.snd ℝ ℂ ℂ)) +
  a 3 • (Complex.imLm.comp (LinearMap.snd ℝ ℂ ℂ))

theorem coordinate_apply (a : Fin 4 → ℝ) (z : ℂ × ℂ) :
    coordinateFunctional a z = a 0 * z.1.re + a 1 * z.1.im + a 2 * z.2.re + a 3 * z.2.im := by
  simp [coordinateFunctional, smul_eq_mul]

theorem coordinate_evals (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (z : ℂ × ℂ) :
    coordinateFunctional ![f (1, 0), f (Complex.I, 0), f (0, 1), f (0, Complex.I)] z = f z := by
  have hz : z = z.1.re • ((1 : ℂ), (0 : ℂ)) + z.1.im • (Complex.I, 0) +
      z.2.re • (0, 1) + z.2.im • (0, Complex.I) := by
    apply Prod.ext <;> apply Complex.ext <;> simp
  conv_rhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]
  simp [coordinate_apply, mul_comm]

end OMA.MDO4.DenseNodes

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem blockMarginal_eq_normSq_det {k : Type*} [Fintype k] [DecidableEq k]
    (U : unitary (Matrix n n ℂ)) (I J : Finset n) (row : k ≃ I) (col : k ≃ J) :
    (∑ σ : Equiv.Perm n, if I.image σ = J then weight U σ else 0) =
      Complex.normSq (U.val.submatrix (fun r => (row r : n)) (fun r => (col r : n))).det := by
  classical
  let W := star U.val
  let A : Matrix n n ℂ := Matrix.of fun p q =>
    if p ∈ I then (if q ∈ J then U.val p q else 0) else U.val p q
  let M : Matrix n n ℂ := Matrix.of fun p q => ∑ t ∈ J, U.val p t * W t q
  let B : Matrix k k ℂ := U.val.submatrix (fun r => (row r : n)) (fun r => (col r : n))
  have hunit : U.val * W = 1 := Unitary.coe_mul_star_self U
  have hmask : A * W = Matrix.of (I.piecewise M.row (1 : Matrix n n ℂ).row) := by
    ext p q
    by_cases hp : p ∈ I
    · simp only [Matrix.mul_apply, A, M, Matrix.of_apply, Finset.piecewise, if_pos hp, ite_mul,
        zero_mul, Matrix.row_apply]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [Matrix.of_apply, Finset.piecewise_eq_of_notMem I _ _ hp, Matrix.row_apply]
      simpa only [Matrix.mul_apply, A, Matrix.of_apply, if_neg hp] using
        congrArg (fun N : Matrix n n ℂ => N p q) hunit
  have hgram : M.submatrix (fun r => (row r : n)) (fun r => (row r : n)) =
      B * B.conjTranspose := by
    ext p q
    simp only [Matrix.submatrix_apply, M, B, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, W, Matrix.star_eq_conjTranspose]
    rw [← Finset.sum_coe_sort]
    exact (col.sum_comp fun t : J => U.val (row p) t * star (U.val (row q) t)).symm
  have hdet : A.det * W.det = (Complex.normSq B.det : ℂ) := by
    rw [← Matrix.det_mul, hmask, Matrix.det_piecewise_one_eq_submatrix_det,
      ← Matrix.det_submatrix_equiv_self row]
    change (M.submatrix (fun r => (row r : n)) (fun r => (row r : n))).det = _
    rw [hgram, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj]
  have hcard : I.card = J.card := by
    rw [← Fintype.card_coe I, ← Fintype.card_coe J]
    exact Fintype.card_congr (row.symm.trans col)
  have himage (σ : Equiv.Perm n) : (∀ p ∈ I, σ p ∈ J) ↔ I.image σ = J := by
    constructor
    · intro h
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
        exact h p hp
      · rw [Finset.card_image_of_injective I σ.injective, hcard]
    · intro h p hp
      rw [← h]
      exact Finset.mem_image_of_mem σ hp
  have hsum : A.det * W.det = ∑ σ : Equiv.Perm n,
      if I.image σ = J then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ p, U.val p (σ p)) * W.det
      else 0 := by
    rw [← Matrix.det_transpose A, Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply]
    by_cases h : ∀ p ∈ I, σ p ∈ J
    · rw [if_pos ((himage σ).mp h)]
      congr 2
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p ∈ I
      · simp [A, hp, h p hp]
      · simp [A, hp]
    · rw [if_neg (mt (himage σ).mpr h)]
      obtain ⟨p, hp⟩ := not_forall.mp h
      obtain ⟨hpI, hpJ⟩ := Classical.not_imp.mp hp
      have hf : (∏ p, A p (σ p)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p) (by simp [A, hpI, hpJ])
      rw [hf, mul_zero, zero_mul]
  simpa only [weight, W, B, Complex.re_sum, apply_ite Complex.re, Complex.zero_re,
    Complex.ofReal_re] using congrArg Complex.re (hsum.symm.trans hdet)

end OMA.MDO4

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def blockMass (w : Equiv.Perm n → ℝ) (I J : Finset n) : ℝ :=
  ∑ σ : Equiv.Perm n, if I.image σ = J then w σ else 0

theorem blockMass_zero_of_card_ne (w : Equiv.Perm n → ℝ) (I J : Finset n)
    (h : I.card ≠ J.card) : blockMass w I J = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  have he : I.image σ ≠ J := by
    intro h'
    exact h ((Finset.card_image_of_injective I σ.injective).symm.trans (congrArg Finset.card h'))
  simp [he]

end OMA.MDO4

namespace OMA.MDO4.SpectralOrbit

open scoped BigOperators Matrix Quaternion

abbrev Perm := Equiv.Perm (Fin 4)

abbrev Unitary4 := unitary (Matrix (Fin 4) (Fin 4) ℂ)

def exceptional (σ : Perm) : ℤ :=
  match _root_.MDO4.Certificate.code σ with
  | 1234 => 2
  | 1243 | 1324 | 1423 | 1432 | 2134 | 2314 | 3214 | 3241 | 4132 | 4231 => 1
  | _ => 0

end OMA.MDO4.SpectralOrbit

namespace OMA.MDO4.SpectralContact

open scoped BigOperators Matrix

open SpectralMatching SpectralOrbit

open RelaxedOrders (permutation)

set_option maxRecDepth 8000 in
noncomputable def value (c : Fin 4 → ℂ) (α β : ℂ) (p : Fin 24) : ℂ :=
  let σ := permutation p
  c (σ 0) * (1 + c (σ 1)) * (α + β * c (σ 2))

set_option maxRecDepth 8000 in
theorem exists_coefficients (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    ∃ α β : ℂ, ∀ (c : Fin 4 → ℂ) (p : Fin 24),
        f (DenseNodes.liftedVertex 0 1 2 c (permutation p)) = (value c α β p).re := by
  refine ⟨⟨f (1,0), -f (Complex.I,0)⟩, ⟨f (0,1), -f (0,Complex.I)⟩, ?_⟩
  intro c p
  rw [← DenseNodes.coordinate_evals f]
  simp [DenseNodes.coordinate_apply, DenseNodes.liftedVertex, value, Complex.mul_re,
    Complex.add_re, Complex.mul_im, Complex.add_im]
  ring

end OMA.MDO4.SpectralContact

namespace OMA.MDO4.BlockGapCoordinates

open scoped BigOperators Matrix

open RelaxedOrders (permutation)

open SpectralMatching (basisIndex)

open SpectralCubic (interpolate)

set_option maxRecDepth 8192 in
def contactIndex : Fin 13 → Fin 24 :=
  ![7, 16, 23, 4, 15, 19, 8, 13, 10, 22, 17, 9, 18]

set_option maxRecDepth 8192 in
def blockSets : Fin 13 → Finset (Fin 4) × Finset (Fin 4) :=
  ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]

set_option maxRecDepth 8192 in
def blockIndicatorInt (I J : Finset (Fin 4)) (p : Fin 24) : ℤ :=
  if I.image (permutation p) = J then 1 else 0

set_option maxRecDepth 8192 in
def exceptionalInt : Fin 24 → ℤ :=
  ![2, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0]

set_option maxRecDepth 8192 in
def ordinaryInt : Fin 13 → Fin 24 → ℤ :=
  ![
    ![1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    ![1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0],
    ![1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0]]

set_option maxRecDepth 8192 in
def exceptional (p : Fin 24) : ℝ := exceptionalInt p

set_option maxRecDepth 8192 in
def ordinary (i : Fin 13) (p : Fin 24) : ℝ := ordinaryInt i p

set_option maxRecDepth 8192 in
def blockIndicator (I J : Finset (Fin 4)) (p : Fin 24) : ℝ := blockIndicatorInt I J p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem ordinaryInt_eq_blockIndicator (i : Fin 13) (p : Fin 24) :
    ordinaryInt i p = blockIndicatorInt (blockSets i).1 (blockSets i).2 p := by
  revert i p
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exceptionalInt_eq_blocks (p : Fin 24) :
    2 * exceptionalInt p =
      (∑ i : Fin 4, blockIndicatorInt {i} {i} p) +
      blockIndicatorInt {0,1} {0,2} p + blockIndicatorInt {0,1} {1,3} p -
      blockIndicatorInt {0,2} {0,1} p - blockIndicatorInt {0,2} {2,3} p := by
  revert p
  decide +kernel

set_option maxRecDepth 8192 in
theorem exceptionalInt_eq_conjugate (p : Fin 24) :
    exceptionalInt p = SpectralOrbit.exceptional
      (Equiv.swap (1 : Fin 4) 2 * permutation p * Equiv.swap (1 : Fin 4) 2) := by
  revert p
  decide +kernel

set_option maxRecDepth 8192 in
theorem contactIndex_injective : Function.Injective contactIndex := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem exceptionalInt_zero_iff_contact (p : Fin 24) :
    exceptionalInt p = 0 ↔ ∃ i, contactIndex i = p := by
  revert p
  decide +kernel

set_option maxRecDepth 8192 in
theorem exceptionalInt_nonneg (p : Fin 24) : 0 ≤ exceptionalInt p := by
  revert p
  decide +kernel

set_option maxRecDepth 8192 in
theorem exceptional_nonneg (p : Fin 24) : 0 ≤ exceptional p := by
  change 0 ≤ (exceptionalInt p : ℝ)
  exact_mod_cast exceptionalInt_nonneg p

set_option maxRecDepth 8192 in
theorem ordinary_nonneg (i : Fin 13) (p : Fin 24) : 0 ≤ ordinary i p := by
  unfold ordinary
  rw [ordinaryInt_eq_blockIndicator]
  unfold blockIndicatorInt
  split <;> norm_num

set_option maxRecDepth 8192 in
private theorem interpolate_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (x : Fin 14 → K) :
    interpolate (fun i => f (x i)) = fun p => f (interpolate x p) := by
  funext p
  fin_cases p <;> simp [interpolate, map_ofNat]

set_option maxRecDepth 8192 in
def interpolation : (Fin 14 → ℝ) →ₗ[ℝ] (Fin 24 → ℝ) where
  toFun := interpolate
  map_add' x y := by
    funext p
    fin_cases p <;> simp [interpolate, Pi.add_apply] <;> ring
  map_smul' r x := by
    funext p
    fin_cases p <;> simp [interpolate, Pi.smul_apply] <;> ring

set_option maxRecDepth 8192 in
def K : Submodule ℝ (Fin 24 → ℝ) := LinearMap.range interpolation

set_option maxRecDepth 8192 in
theorem interpolate_basis {R : Type*} [CommRing R] (x : Fin 14 → R) (i : Fin 14) :
    interpolate x (basisIndex i) = x i := by
  fin_cases i <;> rfl

set_option maxRecDepth 8192 in
private def center {R : Type*} [CommRing R] (g : Fin 24 → R) : R :=
  g 0 - ∑ i, (ordinaryInt i 0 : R) * g (contactIndex i)

set_option maxRecDepth 8192 in
private def doubleReconstruct {R : Type*} [CommRing R] (g : Fin 24 → R) (p : Fin 24) : R :=
  center g * (exceptionalInt p : R) +
    2 * ∑ i, g (contactIndex i) * (ordinaryInt i p : R)

set_option maxRecDepth 8192 in
private def basisVector {R : Type*} [One R] [Zero R] (i j : Fin 14) : R :=
  if i = j then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem doubleReconstruct_int : ∀ i : Fin 14, ∀ p : Fin 24,
    doubleReconstruct (interpolate (basisVector i : Fin 14 → ℤ)) p =
      2 * interpolate (basisVector i : Fin 14 → ℤ) p := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem doubleReconstruct_map {R : Type*} [CommRing R] (g : Fin 24 → ℤ) (p : Fin 24) :
    doubleReconstruct (fun i => (g i : R)) p = ((doubleReconstruct g p : ℤ) : R) := by
  simp [doubleReconstruct, center]

set_option maxRecDepth 8192 in
private def reconstruction : (Fin 24 → ℝ) →ₗ[ℝ] (Fin 24 → ℝ) where
  toFun := doubleReconstruct
  map_add' x y := by
    funext p
    simp only [doubleReconstruct, center, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    funext p
    simp only [doubleReconstruct, center, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hc : (∑ i, (ordinaryInt i 0 : ℝ) * (r * x (contactIndex i))) =
        r * ∑ i, (ordinaryInt i 0 : ℝ) * x (contactIndex i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    have hs : (∑ i, r * x (contactIndex i) * (ordinaryInt i p : ℝ)) =
        r * ∑ i, x (contactIndex i) * (ordinaryInt i p : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [hc, hs]
    ring

set_option maxRecDepth 8192 in
private theorem doubleReconstruct_basis (i : Fin 14) :
    reconstruction (interpolation (basisVector i)) =
      (2 : ℝ) • interpolation (basisVector i) := by
  have h := interpolate_map (Int.castRingHom ℝ) (basisVector i : Fin 14 → ℤ)
  have hb : (fun j => ((basisVector i j : ℤ) : ℝ)) = basisVector i := by
    funext j
    by_cases h : i = j <;> simp [basisVector, h]
  change interpolate (fun j => ((basisVector i j : ℤ) : ℝ)) =
    (fun p => ((interpolate (basisVector i : Fin 14 → ℤ) p : ℤ) : ℝ)) at h
  rw [hb] at h
  funext p
  change doubleReconstruct (interpolate (basisVector i : Fin 14 → ℝ)) p =
      2 * interpolate (basisVector i : Fin 14 → ℝ) p
  rw [h, doubleReconstruct_map, doubleReconstruct_int]
  norm_num

set_option maxRecDepth 8192 in
private theorem doubleReconstruct_on_K (g : Fin 24 → ℝ) (hg : g ∈ K) :
    reconstruction g = (2 : ℝ) • g := by
  obtain ⟨x, rfl⟩ := hg
  have hb : (∑ i, x i • (basisVector i : Fin 14 → ℝ)) = x := by
    funext j
    simp [basisVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  rw [← hb]
  simp only [map_sum, map_smul, doubleReconstruct_basis, Finset.smul_sum]
  congr 1
  funext i
  rw [smul_smul, smul_smul, mul_comm]

set_option maxRecDepth 8192 in
noncomputable def exceptionalCoefficient (g : Fin 24 → ℝ) : ℝ := center g / 2

set_option maxRecDepth 8192 in
theorem gap_coordinates (g : Fin 24 → ℝ) (hg : g ∈ K) (p : Fin 24) :
    g p = exceptionalCoefficient g * exceptional p + ∑ i, g (contactIndex i) * ordinary i p := by
  have h := congrFun (doubleReconstruct_on_K g hg) p
  change center g * exceptional p + 2 * (∑ i, g (contactIndex i) * ordinary i p) = 2 * g p at h
  unfold exceptionalCoefficient
  linarith only [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem permutation_bijective : Function.Bijective permutation := by
  decide +kernel

set_option maxRecDepth 8192 in
noncomputable def expectation (w : SpectralOrbit.Perm → ℝ) :
    (Fin 24 → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ p, g p * w (permutation p)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_assoc, Finset.mul_sum]

set_option maxRecDepth 8192 in
noncomputable def ordinaryCost (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) : ℝ :=
  blockMass w (blockSets i).1 (blockSets i).2

set_option maxRecDepth 8192 in
theorem expectation_blockIndicator (w : SpectralOrbit.Perm → ℝ) (I J : Finset (Fin 4)) :
    expectation w (blockIndicator I J) = blockMass w I J := by
  let e := Equiv.ofBijective permutation permutation_bijective
  simpa [e, expectation, blockIndicator, blockIndicatorInt, blockMass, apply_ite, ite_mul] using
    (Equiv.sum_comp e (fun σ => if I.image σ = J then w σ else 0))

set_option maxRecDepth 8192 in
theorem expectation_ordinary (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) :
    expectation w (ordinary i) = ordinaryCost w i := by
  have h : ordinary i = blockIndicator (blockSets i).1 (blockSets i).2 := by
    funext p
    simp [ordinary, blockIndicator, ordinaryInt_eq_blockIndicator]
  rw [h, expectation_blockIndicator]
  rfl

set_option maxRecDepth 8192 in
theorem ordinaryCost_nonneg (U : SpectralOrbit.Unitary4) (i : Fin 13) :
    0 ≤ ordinaryCost (weight U) i := by
  classical
  let I := (blockSets i).1
  let J := (blockSets i).2
  change 0 ≤ blockMass (weight U) I J
  by_cases he : I.card = J.card
  · let e : I ≃ J := Fintype.equivOfCardEq (by simpa using he)
    rw [show blockMass (weight U) I J = _ from
      blockMarginal_eq_normSq_det U I J (Equiv.refl I) e]
    exact Complex.normSq_nonneg _
  · rw [blockMass_zero_of_card_ne _ _ _ he]

set_option maxRecDepth 8192 in
theorem expectation_gap_coordinates (w : SpectralOrbit.Perm → ℝ) (g : Fin 24 → ℝ) (hg : g ∈ K) :
    expectation w g = exceptionalCoefficient g * expectation w exceptional +
      ∑ i, g (contactIndex i) * ordinaryCost w i := by
  have h : g = exceptionalCoefficient g • exceptional + ∑ i, g (contactIndex i) • ordinary i := by
    funext p
    simpa [Finset.sum_apply] using gap_coordinates g hg p
  calc
    expectation w g = expectation w
        (exceptionalCoefficient g • exceptional + ∑ i, g (contactIndex i) • ordinary i) :=
      congrArg (expectation w) h
    _ = _ := by simp [expectation_ordinary]

set_option maxRecDepth 8192 in
theorem exceptionalCoefficient_pos (w : SpectralOrbit.Perm → ℝ) (g : Fin 24 → ℝ)
    (hg : g ∈ K) (hn : ∀ p, 0 ≤ g p) (hc : ∀ i, 0 ≤ ordinaryCost w i)
    (he : expectation w exceptional < 0) (hf : expectation w g < 0) :
    0 < exceptionalCoefficient g := by
  by_contra! hμ
  have hs : 0 ≤ ∑ i, g (contactIndex i) * ordinaryCost w i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hn _) (hc i)
  rw [expectation_gap_coordinates w g hg] at hf
  linarith only [hf, hs, mul_nonneg_of_nonpos_of_nonpos hμ he.le]

set_option maxRecDepth 8192 in
noncomputable def normalized (g : Fin 24 → ℝ) (i : Fin 13) : ℝ :=
  g (contactIndex i) / exceptionalCoefficient g

set_option maxRecDepth 8192 in
theorem normalized_failure (U : SpectralOrbit.Unitary4) (g : Fin 24 → ℝ) (hg : g ∈ K)
    (hn : ∀ p, 0 ≤ g p) (he : expectation (weight U) exceptional < 0)
    (hf : expectation (weight U) g < 0) :
    0 < exceptionalCoefficient g ∧
      (∀ i, 0 ≤ normalized g i) ∧
      (∀ p, g p = exceptionalCoefficient g *
        (exceptional p + ∑ i, normalized g i * ordinary i p)) ∧
      (∑ i, normalized g i * ordinaryCost (weight U) i) <
        -expectation (weight U) exceptional := by
  let μ := exceptionalCoefficient g
  have hμ : 0 < μ := exceptionalCoefficient_pos _ g hg hn (ordinaryCost_nonneg U) he hf
  have hnorm (i : Fin 13) : μ * normalized g i = g (contactIndex i) := by
    unfold normalized
    change μ * (g (contactIndex i) / μ) = g (contactIndex i)
    rw [mul_comm, div_mul_cancel₀ _ hμ.ne']
  refine ⟨hμ, fun i => div_nonneg (hn _) hμ.le, ?_, ?_⟩
  · intro p
    calc
      g p = μ * exceptional p + ∑ i, g (contactIndex i) * ordinary i p :=
        gap_coordinates g hg p
      _ = μ * (exceptional p + ∑ i, normalized g i * ordinary i p) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_assoc, hnorm]
  · apply (mul_lt_mul_iff_right₀ hμ).mp
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, hnorm]
    rw [expectation_gap_coordinates (weight U) g hg] at hf
    change _ < μ * _
    rw [mul_neg]
    linarith only [hf]

set_option maxRecDepth 8192 in
noncomputable def zeroPermutations (g : Fin 24 → ℝ) : Finset (Fin 24) := by
  classical
  exact Finset.univ.filter fun p => g p = 0

set_option maxRecDepth 8192 in
noncomputable def positiveAxes (g : Fin 24 → ℝ) : Finset (Fin 13) := by
  classical
  exact Finset.univ.filter fun i => 0 < normalized g i

set_option maxRecDepth 8192 in
theorem card_zeroPermutations_add_card_positiveAxes (g : Fin 24 → ℝ) (hg : g ∈ K)
    (hn : ∀ p, 0 ≤ g p) (hμ : 0 < exceptionalCoefficient g) :
    (zeroPermutations g).card + (positiveAxes g).card = 13 := by
  classical
  let zeroAxes : Finset (Fin 13) := Finset.univ.filter fun i => g (contactIndex i) = 0
  have hz (p : Fin 24) (hp : g p = 0) : exceptionalInt p = 0 := by
    have hs : 0 ≤ ∑ i, g (contactIndex i) * ordinary i p :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hn _) (ordinary_nonneg i p)
    have he := exceptional_nonneg p
    have hh := gap_coordinates g hg p
    rw [hp] at hh
    have hzero : exceptional p = 0 := by
      by_contra hnz
      have hpos := mul_pos hμ (he.lt_of_ne (Ne.symm hnz))
      linarith only [hh, hs, hpos]
    change (exceptionalInt p : ℝ) = 0 at hzero
    exact_mod_cast hzero
  have hall : zeroPermutations g = zeroAxes.image contactIndex := by
    ext p
    simp only [zeroPermutations, zeroAxes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := (exceptionalInt_zero_iff_contact p).mp (hz p hp)
      exact ⟨i, by simpa only [hi] using hp, hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [hall, Finset.card_image_of_injective _ contactIndex_injective]
  have hpos : positiveAxes g = Finset.univ.filter fun i => g (contactIndex i) ≠ 0 := by
    ext i
    simp only [positiveAxes, Finset.mem_filter, Finset.mem_univ, true_and, normalized,
      div_pos_iff_of_pos_right hμ]
    exact ⟨ne_of_gt, fun hi => (hn _).lt_of_ne hi.symm⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 13))) (fun i => g (contactIndex i) = 0)
  rw [← hpos] at hsplit
  change zeroAxes.card + (positiveAxes g).card = _ at hsplit
  simpa using hsplit

set_option maxRecDepth 8192 in
theorem card_positiveAxes_le_six (g : Fin 24 → ℝ) (hg : g ∈ K) (hn : ∀ p, 0 ≤ g p)
    (hμ : 0 < exceptionalCoefficient g) (hseven : 7 ≤ (zeroPermutations g).card) :
    (positiveAxes g).card ≤ 6 := by
  have htotal := card_zeroPermutations_add_card_positiveAxes g hg hn hμ
  omega

set_option maxRecDepth 8192 in
theorem seven_contact_budget_of_gap (U : SpectralOrbit.Unitary4) (g : Fin 24 → ℝ) (hg : g ∈ K)
    (hn : ∀ p, 0 ≤ g p) (he : expectation (weight U) exceptional < 0)
    (hf : expectation (weight U) g < 0) (hseven : 7 ≤ (zeroPermutations g).card) :
    0 < exceptionalCoefficient g ∧
      (∀ i, 0 ≤ normalized g i) ∧
      (∀ p, g p = exceptionalCoefficient g *
        (exceptional p + ∑ i, normalized g i * ordinary i p)) ∧
      (∑ i, normalized g i * ordinaryCost (weight U) i) <
        -expectation (weight U) exceptional ∧
      (positiveAxes g).card ≤ 6 := by
  obtain ⟨hμ, hx, hdec, hcost⟩ := normalized_failure U g hg hn he hf
  exact ⟨hμ, hx, hdec, hcost, card_positiveAxes_le_six g hg hn hμ hseven⟩

set_option maxRecDepth 8192 in
theorem rankTwo_gap_mem_K (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2) (M : ℝ) :
    (fun p => M - (SpectralCubic.products A p).re) ∈ K := by
  refine ⟨fun i => M - (SpectralCubic.coordinates A i).re, ?_⟩
  change interpolate (fun i => M - (SpectralCubic.coordinates A i).re) =
    fun p => M - (SpectralCubic.products A p).re
  rw [← SpectralCubic.interpolate_coordinates_of_rank_le_two A hr]
  funext p
  fin_cases p <;> simp [interpolate, Complex.mul_re] <;> ring

end OMA.MDO4.BlockGapCoordinates

namespace OMA.MDO4.CompactContactConeSupport

open scoped BigOperators NNReal

section Support

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

def Feasible (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (x : V) : Prop :=
  ∀ i ∈ s, 0 ≤ ℓ i x

def Supported (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (r x : V) : Prop :=
  ∀ i ∈ s, 0 < ℓ i r → 0 < ℓ i x

omit [DecidableEq ι] in
theorem span_of_supported {κ : Type*} (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (K : Submodule ℝ V)
    (r : κ → V) (hr : ∀ k, r k ∈ K ∧ Feasible ℓ s (r k))
    (choose : ∀ x ∈ K, Feasible ℓ s x → x ≠ 0 →
      ∃ k, (∃ i ∈ s, 0 < ℓ i (r k)) ∧ Supported ℓ s (r k) x)
    {x : V} (hx : x ∈ K) (h : Feasible ℓ s x) : x ∈ Submodule.span ℝ≥0 (Set.range r) := by
  classical
  let supp (v : V) := s.filter fun i => 0 < ℓ i v
  let C := Submodule.span ℝ≥0 (Set.range r)
  suffices hAux : ∀ n : ℕ, ∀ y ∈ K, Feasible ℓ s y → (supp y).card = n → y ∈ C from
    hAux _ x hx h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hyK hy hn
    by_cases hz : y = 0
    · rw [hz]
      exact C.zero_mem
    obtain ⟨k,⟨i,hi,hpi⟩,hcover⟩ := choose y hyK hy hz
    let ratio (j : ι) := ℓ j y / ℓ j (r k)
    have hnonempty : (supp (r k)).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hpi⟩⟩
    obtain ⟨j,hj,hMin⟩ := Finset.exists_min_image (supp (r k)) ratio hnonempty
    let t := ratio j
    let z := y-t • r k
    have hjs := Finset.mem_filter.mp hj
    have ht : 0 < t := div_pos (hcover j hjs.1 hjs.2) hjs.2
    have hzK : z ∈ K := K.sub_mem hyK (K.smul_mem _ (hr k).1)
    have hzVal (a : ι) : ℓ a z = ℓ a y-t*ℓ a (r k) := by simp [z]
    have hzNonneg : Feasible ℓ s z := by
      intro a ha
      rw [hzVal,sub_nonneg]
      by_cases hp : 0 < ℓ a (r k)
      · exact (le_div_iff₀ hp).mp (hMin a (Finset.mem_filter.mpr ⟨ha,hp⟩))
      · have ha0 : ℓ a (r k) = 0 := le_antisymm (le_of_not_gt hp) ((hr k).2 a ha)
        rw [ha0,mul_zero]
        exact hy a ha
    have hsub : supp z ⊆ supp y := by
      intro a ha
      obtain ⟨haS,haP⟩ := Finset.mem_filter.mp ha
      rw [hzVal] at haP
      exact Finset.mem_filter.mpr ⟨haS,lt_of_le_of_lt (mul_nonneg ht.le ((hr k).2 a haS)) (sub_pos.mp haP)⟩
    have hj0 : ℓ j z = 0 := by
      rw [hzVal,show t = ℓ j y / ℓ j (r k) from rfl,div_mul_cancel₀ _ hjs.2.ne',sub_self]
    have hjmem : j ∈ supp y := Finset.mem_filter.mpr ⟨hjs.1,hcover j hjs.1 hjs.2⟩
    have hjnot : j ∉ supp z := fun hmem => hj0.symm.not_lt (Finset.mem_filter.mp hmem).2
    have hlt : (supp z).card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub,fun he => hjnot (he.symm ▸ hjmem)⟩)
    have hzmem := ih _ hlt z hzK hzNonneg rfl
    have hrmem : r k ∈ C := Submodule.subset_span (Set.mem_range_self k)
    have hm := C.add_mem hzmem (C.smul_mem (⟨t,ht.le⟩ : ℝ≥0) hrmem)
    change z + t • r k ∈ C at hm
    simpa only [z,sub_add_cancel] using hm

variable {κ η : Type*} [Fintype κ]

private theorem positive_summand (a : κ → ℝ) (h : 0 < ∑ j, a j) : ∃ j, 0 < a j := by
  by_contra! hh
  exact (not_lt_of_ge (Finset.sum_nonpos fun j _ => hh j)) h

theorem cut_by_support (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (p : ι) (K : Submodule ℝ V)
    (old : κ → V) (new : η → V)
    (hold : ∀ i, Feasible ℓ s (old i))
    (hspan : ∀ x ∈ K, Feasible ℓ s x → x ∈ Submodule.span ℝ≥0 (Set.range old))
    (hnew : ∀ j, new j ∈ K ∧ Feasible ℓ (insert p s) (new j))
    (hkeep : ∀ i, 0 ≤ ℓ p (old i) → ∃ j, (∃ q ∈ insert p s, 0 < ℓ q (new j)) ∧
      Supported ℓ (insert p s) (new j) (old i))
    (hcross : ∀ a b, 0 < ℓ p (old a) → ℓ p (old b) < 0 →
      ∃ j, (∃ q ∈ insert p s, 0 < ℓ q (new j)) ∧
        ∀ q ∈ insert p s, 0 < ℓ q (new j) → q ∈ s ∧ (0 < ℓ q (old a) ∨ 0 < ℓ q (old b)))
    {x : V} (hx : x ∈ K) (hp : Feasible ℓ (insert p s) x) :
    x ∈ Submodule.span ℝ≥0 (Set.range new) := by
  refine span_of_supported ℓ (insert p s) K new hnew ?_ hx hp
  intro y hyK hy hne
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ≥0).mp
    (hspan y hyK fun q hq => hy q (Finset.mem_insert_of_mem hq))
  have hsum (q : ι) : (∑ i, (c i : ℝ)*ℓ q (old i)) = ℓ q y := by
    simpa only [map_sum, NNReal.smul_def, map_smul, smul_eq_mul] using congrArg (ℓ q) hc
  have hsupport (i : κ) (hi : 0 < (c i : ℝ)) : Supported ℓ s (old i) y := by
    intro q hq hn
    rw [← hsum]
    exact (mul_pos hi hn).trans_le (Finset.single_le_sum
      (f := fun j => (c j : ℝ)*ℓ q (old j)) (fun j _ => mul_nonneg (c j).2 (hold j q hq)) (Finset.mem_univ i))
  have split_positive {i : κ} (h : 0 < (c i : ℝ)*ℓ p (old i)) :
      0 < (c i : ℝ) ∧ 0 < ℓ p (old i) := by
    have hn : (c i : ℝ) ≠ 0 := fun he => by rw [he,zero_mul] at h; exact (lt_irrefl _ h)
    have hi := lt_of_le_of_ne (c i).2 hn.symm
    exact ⟨hi,(mul_pos_iff_of_pos_left hi).mp h⟩
  by_cases hP : 0 < ℓ p y
  · obtain ⟨i,hi⟩ := positive_summand _ ((hsum p).symm ▸ hP)
    obtain ⟨hcip,hip⟩ := split_positive hi
    obtain ⟨j,hj,hr⟩ := hkeep i hip.le
    refine ⟨j,hj,?_⟩
    intro q hq hn
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hP
    · exact hsupport i hcip q hqs (hr q hq hn)
  · have hp0 : ℓ p y = 0 := le_antisymm (le_of_not_gt hP) (hy p (Finset.mem_insert_self _ _))
    by_cases hNeg : ∃ i, 0 < (c i : ℝ) ∧ ℓ p (old i) < 0
    · obtain ⟨b,hcb,hbp⟩ := hNeg
      have h0 : ∑ i, (c i : ℝ)*ℓ p (old i) = 0 := (hsum p).trans hp0
      obtain ⟨a,_,hap⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ h0
        ⟨b,Finset.mem_univ b,(mul_neg_of_pos_of_neg hcb hbp).ne⟩
      obtain ⟨hca,hap⟩ := split_positive hap
      obtain ⟨j,hj,hpair⟩ := hcross a b hap hbp
      refine ⟨j,hj,?_⟩
      intro q hq hn
      obtain ⟨hqs,ha | hb⟩ := hpair q hq hn
      · exact hsupport a hca q hqs ha
      · exact hsupport b hcb q hqs hb
    · have hnonneg (i : κ) : 0 ≤ (c i : ℝ)*ℓ p (old i) := by
        by_cases hi : 0 < (c i : ℝ)
        · have hv := le_of_not_gt (fun h => hNeg ⟨i,hi,h⟩)
          exact mul_nonneg hi.le hv
        · have hz := le_antisymm (le_of_not_gt hi) (c i).2
          rw [hz,zero_mul]
      have hci : ∃ i, 0 < (c i : ℝ) := by
        by_contra! hz
        have he (i : κ) : c i = 0 := NNReal.eq (le_antisymm (hz i) (c i).2)
        simp only [he,zero_smul,Finset.sum_const_zero] at hc
        exact hne hc.symm
      obtain ⟨i,hi⟩ := hci
      have hi0 : ℓ p (old i) = 0 := by
        have hh := Finset.single_le_sum (f := fun j => (c j : ℝ)*ℓ p (old j))
          (fun j _ => hnonneg j) (Finset.mem_univ i)
        rw [hsum p,hp0] at hh
        exact (mul_eq_zero.mp (le_antisymm hh (hnonneg i))).resolve_left hi.ne'
      obtain ⟨j,hj,hr⟩ := hkeep i hi0.ge
      refine ⟨j,hj,?_⟩
      intro q hq hn
      have hp' := hr q hq hn
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · rw [hi0] at hp'
        exact (lt_irrefl _ hp').elim
      · exact hsupport i hi q hqs hp'

end Support

end OMA.MDO4.CompactContactConeSupport

namespace OMA.MDO4.CompactContactConeData

open scoped Matrix

abbrev Word := ℕ

def initialCode : Word := 0x6db6d24924924924926d249b49249249249249a69269a49249249224a2924d349249249249b4924926d249249269a49a69269a49249228a48a4d229349249224128a2922926924926da69a4526924d249224949249249249b49228a48a29249249a6928da49a45249248a4d26db49a69249248a49a25248a4d249249a493

def increments : Fin 10 → ℕ × Word := ![
  (6, 0x49b4926d249249249b69a4924924924924d34d349249249249269a49249a69249249349a6d24922524924926d269149a4524924934d2),
  (6, 0x4894922524926d24924d26924924934d249244929249249a69249224a28a2924d26924924924926d249b49249229348a4d24d3492492),
  (12, 0x4924924924926d249b6e369a6926924d249b24948a2924926da49349a6924926924da4936d249249249b4926d24d348a2924d34926d248a2922934924926d269149a69249b4934d24924924924d34934d244929a4934924934d22412922934926d249249249a4936924d2492),
  (12, 0x25328a4d24d269249b25168a49a4926da49324129a4934926d349a24a2924924d269349a4db68a49a4d34926d269229a49369a4926d249249249b4924926d228a48a4d249b49a69249249249269a49a69229268a49a49249a69224949249b4926d249225248a49a4d2692492),
  (12, 0x4932934d24d269249b49169349a4926da49345a4926d269a49a4934924934d249249a4932934926d24d349349a71b69349a4d34926d220929249b4d26934d229269249b6924da6924ca4934d249b49a6924d269349a49249a69249249349a4d26924924d34934d24d3492492),
  (24, 0x6dc4d34d24d269249b44849349a49a8da49345149249269a6da4932524924d36924da49328149a49349371349a28a4924924d36d349a48a4da4934926d349a25249269a4d269349a4934d24924d269349a8db4da49369a4926d248949a4934934d34d22114926a34d26934d24524d249b4d26934d245149a69b4924934d26924da4934924934d204a4924dc6924da69248949349a49a69a69228a4934db49249a69248949249249b6d249228a4924d34934d249245149269a49a6924926924d249249a6924922524926db4924924924934d24d3492492492),
  (27, 0x2524926d249249b49b45a4928da49a69249b45a4924928da6da4936da8d349a4926da4932c249a4934937136a24ca49a4934934d36da4ca49349a49a69a89a28a49249249249b69a4ca49249249b6d269a28a49249b4926d269a49249269a49a69269a24a4d24924d269c49a04a4926d24d349c49a24a4d249b4d28d349a21a4926a37126934d28da6da69249b4934d245a49a69b6d24934d228a4934d24d349b4922524924926d249b49224a4d24d349249b4924926d249249249b4924ca4934d24dc6d24924924924926db6d249225249249b6d26d249224a4d24dc4926d24924926d249b4926d249245a49269a6da692492),
  (23, 0x6d249a4934934d371b6d249349a49a69a8db49249249249249b6db4524d24924d269c4db2926924926924e369b2934927134934d249b4524d24d349249b4d36d24934d24dc6d24d34524d24dc4926d24d34924924d34934d24d32124d271369a4a349329269269a49249b69a6d249a6926a36d269a2926926a34926d269a0526928da4d349c49a2934924927136d349a6d371a4934926d349a0534924dc8d24da6927136d34d249b49a6922934934db6d249a6922926936da4d349b4924524da6d369a49b4922934924d36d34d2492),
  (30, 0x2934926d249249b6a36924db4924d269c4db2934924d36924da69b2926926d24934db49b69a49b8da49a69249b6924d24d349b49b7136924db4dc4926d24d32926924d369351a49369a49b4928da6da4936a36d26d269a49a49329349269a4d26936a20944924dc8d24da89a2934924926d249b69a29349249b6d26d269a2934926db49249269a0928928da4d44dc49a29269269a4d36d349a69a49269a6e36926d269b71249b4d26934d269a4a369b6d24934d229269349a6d24a36922926936e349249a6922926924926d34db4922934934d271349b4926924e36d369a49b49249249b4926d249b49229269249b6d37124922926926db4934d249229349371b4d349249249249b6db492492492),
  (26, 0x49b4924d36924da6dc49a6926d24934db4dc49b49269a4d26936e34934d26d249a69b6a34d269b4926924e369b4d349b7134934d249b49a69349a6d24a36d349a69249b6d37124d349b49371b4d34924d34926d24d369b71a4934d269269a49b49b8da4934da4936d249c6da4934d249b6da8d269a4d269b6a34926d269a49b49a8db69a49269a4926d269a4db8d349a4d349b4927136d349a4dc6d26d24d349349a4d34924d36dc4d26d24926da6dc4934d34d24db8d249b6924da6924926d36e349a69a6924d349c4db6d249a69249a69a6928db4db4924934d34d271b69b4924d269c6da4d349b492)]

def cut : Fin 10 → Fin 24 := ![5,11,14,15,17,19,20,21,22,23]

def labels : Word := 0x11a2489563e5ab9faf52a98bd80c1bcb64ee43c86e5b42570533a7131ac789143824ea00331ed234f922e812021250ea224d212f3869f1044e109a2831632809853c60e832a6ca0c

end OMA.MDO4.CompactContactConeData

namespace OMA.MDO4.CompactContactConeCertificate

open scoped BigOperators NNReal

open BlockGapCoordinates (K interpolation interpolate_basis)

open SpectralMatching (basisIndex)

open CompactContactConeData (Word initialCode increments cut)

open CompactContactConeSupport (Feasible Supported cut_by_support)

private abbrev Space := Fin 24 → ℝ

def entry (r : Word) (i : Fin 24) : ℤ := ((r >>> (3*i.val)) &&& 7 : ℕ) - (2 : ℤ)

private def decode : ℕ → Word → List Word
  | 0, _ => []
  | n+1, r => (r &&& (2^72-1)) :: decode n (r >>> 72)

def cutAt (n : ℕ) : Fin 24 := if h : n < 10 then cut ⟨n,h⟩ else 0

def active : ℕ → Finset (Fin 24)
  | 0 => Finset.univ.image basisIndex
  | n+1 => insert (cutAt n) (active n)

private def extra (n : ℕ) : List Word :=
  if h : n < 10 then let (length,data) := increments ⟨n,h⟩; decode length data else []

def rays : ℕ → List Word
  | 0 => decode 14 initialCode
  | n+1 => ((rays n).filter fun r => decide (0 ≤ entry r (cutAt n))) ++ extra n

def real (r : Word) : Space := fun p => entry r p

def family (n : ℕ) (i : Fin (rays n).length) : Space := real ((rays n).get i)

def eval (i : Fin 24) : Space →ₗ[ℝ] ℝ := LinearMap.proj i

private def inSpace (r : Word) : Bool := (List.finRange 24).all fun p =>
  SpectralCubic.interpolate (fun i => entry r (basisIndex i)) p == entry r p

private def valid (s : Finset (Fin 24)) (r : Word) : Bool :=
  (inSpace r && ((List.finRange 24).all fun p => decide (p ∈ s → 0 ≤ entry r p))) &&
    ((List.finRange 24).any fun p => decide (p ∈ s ∧ 0 < entry r p))

def checkStage (n : ℕ) : Bool := (rays n).all (valid (active n))

private theorem real_in_K (r : Word) (h : inSpace r = true) : real r ∈ K := by
  refine ⟨fun i => real r (basisIndex i),?_⟩
  funext p
  have hcast : interpolation (fun i => real r (basisIndex i)) p =
      ((SpectralCubic.interpolate (K := ℤ) (fun i => entry r (basisIndex i)) p : ℤ) : ℝ) := by
    fin_cases p <;> simp [interpolation,real,SpectralCubic.interpolate]
  rw [hcast]
  exact congrArg (fun z : ℤ => (z : ℝ)) (beq_iff_eq.mp (List.all_eq_true.mp h p (List.mem_finRange p)))

theorem stage_valid (n : ℕ) (h : checkStage n = true) (i : Fin (rays n).length) :
    family n i ∈ K ∧ Feasible eval (active n) (family n i) ∧
      ∃ p ∈ active n, 0 < eval p (family n i) := by
  have hv := List.all_eq_true.mp h _ (List.get_mem (rays n) i)
  simp only [valid,Bool.and_eq_true] at hv
  obtain ⟨⟨hK,hn⟩,hp⟩ := hv
  refine ⟨real_in_K _ hK,fun p hs => ?_,?_⟩
  · have he := (of_decide_eq_true (List.all_eq_true.mp hn p (List.mem_finRange p))) hs
    change 0 ≤ ((entry ((rays n).get i) p : ℤ) : ℝ)
    exact_mod_cast he
  · obtain ⟨p,_,hv⟩ := List.any_eq_true.mp hp
    obtain ⟨hm,hp⟩ := of_decide_eq_true hv
    refine ⟨p,hm,?_⟩
    change 0 < ((entry ((rays n).get i) p : ℤ) : ℝ)
    exact_mod_cast hp

private def mask (s : Finset (Fin 24)) (r : Word) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun p : Fin 24 => decide (p ∈ s ∧ 0 < entry r p))).toNat

private theorem mask_bit (s : Finset (Fin 24)) (r : Word) (p : Fin 24) :
    (mask s r).testBit p.val = true ↔ p ∈ s ∧ 0 < entry r p := by
  have hp : p.val < (List.ofFn fun q : Fin 24 => decide (q ∈ s ∧ 0 < entry r q)).length := by simp
  rw [mask,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem _ _ hp,List.getElem_ofFn]
  simp only [decide_eq_true_eq]

private def contained (x y : ℕ) : Bool := (x &&& y) == x

private theorem contained_bit {x y p : ℕ} (h : contained x y = true) (hp : x.testBit p = true) :
    y.testBit p = true := by
  have he := congrArg (fun z : ℕ => z.testBit p) (beq_iff_eq.mp (show ((x &&& y) == x) = true from h))
  simpa only [Nat.testBit_and,hp,Bool.true_and] using he

private def cached {α : Type*} (k : List ℕ → α) : List ℕ → α
  | [] => k []
  | a::l => match a with
    | 0 => cached (fun t => k (0::t)) l
    | n+1 => cached (fun t => k ((n+1)::t)) l

private theorem cached_eq {α : Type*} (k : List ℕ → α) (l : List ℕ) : cached k l = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a t ih => cases a <;> simp [cached,ih]

private def positive (n : ℕ) := (rays n).filter fun r => decide (0 < entry r (cutAt n))

private def negative (n : ℕ) := (rays n).filter fun r => decide (entry r (cutAt n) < 0)

def checkCross (n : ℕ) : Bool :=
  cached (fun after =>
    cached (fun pos => cached (fun neg => pos.all fun a => neg.all fun b =>
      after.any fun m => contained m (a ||| b)) ((negative n).map (mask (active n))))
      ((positive n).map (mask (active n)))) ((rays (n+1)).map (mask (active (n+1))))

private theorem cross_cover (n : ℕ) (h : checkCross n = true) (a b : Fin (rays n).length)
    (ha : 0 < eval (cutAt n) (family n a)) (hb : eval (cutAt n) (family n b) < 0) :
    ∃ j : Fin (rays (n+1)).length, ∀ q ∈ active (n+1), 0 < eval q (family (n+1) j) →
      q ∈ active n ∧ (0 < eval q (family n a) ∨ 0 < eval q (family n b)) := by
  let u := (rays n).get a
  let v := (rays n).get b
  change (0 : ℝ) < (entry u (cutAt n) : ℝ) at ha
  change (entry v (cutAt n) : ℝ) < 0 at hb
  have hapos : 0 < entry u (cutAt n) := by exact_mod_cast ha
  have hbneg : entry v (cutAt n) < 0 := by exact_mod_cast hb
  have hu : mask (active n) u ∈ (positive n).map (mask (active n)) := List.mem_map.mpr
    ⟨u,List.mem_filter.mpr ⟨List.get_mem _ a,decide_eq_true hapos⟩,rfl⟩
  have hv : mask (active n) v ∈ (negative n).map (mask (active n)) := List.mem_map.mpr
    ⟨v,List.mem_filter.mpr ⟨List.get_mem _ b,decide_eq_true hbneg⟩,rfl⟩
  simp only [checkCross,cached_eq] at h
  have he := List.all_eq_true.mp (List.all_eq_true.mp h _ hu) _ hv
  obtain ⟨m,hm,hset⟩ := List.any_eq_true.mp he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
  subst r
  refine ⟨j,?_⟩
  intro q hq hp
  change (0 : ℝ) < (entry ((rays (n+1)).get j) q : ℝ) at hp
  have hqpos : 0 < entry ((rays (n+1)).get j) q := by exact_mod_cast hp
  have hd := contained_bit hset ((mask_bit _ _ q).mpr ⟨hq,hqpos⟩)
  rw [Nat.testBit_or,Bool.or_eq_true] at hd
  rcases hd with hpos | hneg
  · obtain ⟨hqm,hqp⟩ := (mask_bit _ _ q).mp hpos
    exact ⟨hqm,Or.inl (show (0 : ℝ) < (entry u q : ℝ) from by exact_mod_cast hqp)⟩
  · obtain ⟨hqm,hqp⟩ := (mask_bit _ _ q).mp hneg
    exact ⟨hqm,Or.inr (show (0 : ℝ) < (entry v q : ℝ) from by exact_mod_cast hqp)⟩

private theorem survivor (n : ℕ) (i : Fin (rays n).length) (hp : 0 ≤ eval (cutAt n) (family n i)) :
    ∃ j : Fin (rays (n+1)).length, family (n+1) j = family n i := by
  let r := (rays n).get i
  change (0 : ℝ) ≤ (entry r (cutAt n) : ℝ) at hp
  have he : 0 ≤ entry r (cutAt n) := by exact_mod_cast hp
  have hm : r ∈ rays (n+1) := List.mem_append.mpr (Or.inl
    (List.mem_filter.mpr ⟨List.get_mem _ i,decide_eq_true he⟩))
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
  exact ⟨j,congrArg real hj⟩

theorem cut_sound (n : ℕ) (hBefore : checkStage n = true) (hAfter : checkStage (n+1) = true)
    (hCross : checkCross n = true)
    (hspan : ∀ x ∈ K, Feasible eval (active n) x → x ∈ Submodule.span ℝ≥0 (Set.range (family n)))
    {x : Space} (hx : x ∈ K) (hn : Feasible eval (active (n+1)) x) :
    x ∈ Submodule.span ℝ≥0 (Set.range (family (n+1))) := by
  refine cut_by_support eval (active n) (cutAt n) K (family n) (family (n+1))
    (fun i => (stage_valid n hBefore i).2.1) hspan (fun j => ?_) (fun i hi => ?_) (fun a b ha hb => ?_) hx hn
  · exact ⟨(stage_valid (n+1) hAfter j).1,(stage_valid (n+1) hAfter j).2.1⟩
  · obtain ⟨j,he⟩ := survivor n i hi
    exact ⟨j,(stage_valid (n+1) hAfter j).2.2,fun q _ h => he ▸ h⟩
  · obtain ⟨j,h⟩ := cross_cover n hCross a b ha hb
    exact ⟨j,(stage_valid (n+1) hAfter j).2.2,h⟩

end OMA.MDO4.CompactContactConeCertificate

namespace OMA.MDO4.CompactContactConeChecked

open scoped BigOperators NNReal

open CompactContactConeCertificate (entry rays active real family eval checkStage checkCross cut_sound)

open CompactContactConeSupport (Feasible)

open BlockGapCoordinates (K interpolation interpolate_basis)

open SpectralMatching (basisIndex)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage0 : checkStage 0 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage1 : checkStage 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage2 : checkStage 2 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage3 : checkStage 3 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage4 : checkStage 4 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage5 : checkStage 5 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage6 : checkStage 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage7 : checkStage 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage8 : checkStage 8 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage9 : checkStage 9 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage10 : checkStage 10 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair0 : checkCross 0 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair1 : checkCross 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair2 : checkCross 2 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair3 : checkCross 3 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair4 : checkCross 4 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair5 : checkCross 5 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair6 : checkCross 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair7 : checkCross 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair8 : checkCross 8 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair9 : checkCross 9 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stages (n : Fin 11) : checkStage n.val = true := by
  fin_cases n
  · exact stage0
  · exact stage1
  · exact stage2
  · exact stage3
  · exact stage4
  · exact stage5
  · exact stage6
  · exact stage7
  · exact stage8
  · exact stage9
  · exact stage10

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pairs (n : Fin 10) : checkCross n.val = true := by
  fin_cases n
  · exact pair0
  · exact pair1
  · exact pair2
  · exact pair3
  · exact pair4
  · exact pair5
  · exact pair6
  · exact pair7
  · exact pair8
  · exact pair9

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem initial_length : (rays 0).length = 14 := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem basis_value (i j : Fin 14) :
    entry ((rays 0).get (Fin.cast initial_length.symm i)) (basisIndex j) = if i = j then 1 else 0 := by
  revert i j
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem initial_generated (x : Fin 24 → ℝ) (hx : x ∈ K) (hn : Feasible eval (active 0) x) :
    x ∈ Submodule.span ℝ≥0 (Set.range (family 0)) := by
  classical
  obtain ⟨v,rfl⟩ := hx
  have hpositive (i : Fin 14) : 0 ≤ v i := by
    have hi := hn (basisIndex i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    change 0 ≤ SpectralCubic.interpolate v (basisIndex i) at hi
    rwa [interpolate_basis] at hi
  let I (i : Fin 14) : Fin (rays 0).length := Fin.cast initial_length.symm i
  let D := Submodule.span ℝ≥0 (Set.range (family 0))
  let r (i : Fin 14) := family 0 (I i)
  have hmem (i : Fin 14) : r i ∈ D := Submodule.subset_span (Set.mem_range_self (I i))
  have hK : (∑ i, v i • r i) ∈ K := K.sum_mem fun i _ => K.smul_mem _
    (CompactContactConeCertificate.stage_valid 0 stage0 (I i)).1
  have he : (∑ i, v i • r i) = interpolation v := by
    obtain ⟨w,hw⟩ := hK
    have hWV (j : Fin 14) : w j = v j := by
      have h := congrFun hw (basisIndex j)
      change SpectralCubic.interpolate w (basisIndex j) = _ at h
      rw [interpolate_basis] at h
      rw [h]
      have hb (i : Fin 14) : r i (basisIndex j) = if i = j then 1 else 0 := by
        change (entry ((rays 0).get (Fin.cast initial_length.symm i)) (basisIndex j) : ℝ) = _
        rw [basis_value]
        split <;> norm_num
      simp [hb,mul_ite,Finset.sum_apply]
    rw [← hw,funext hWV]
  rw [← he]
  exact D.sum_mem fun i _ => D.smul_mem (⟨v i,hpositive i⟩ : ℝ≥0) (hmem i)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem generated (n : ℕ) (hn : n ≤ 10) (x : Fin 24 → ℝ) (hx : x ∈ K)
    (h : Feasible eval (active n) x) : x ∈ Submodule.span ℝ≥0 (Set.range (family n)) := by
  induction n generalizing x with
  | zero => exact initial_generated x hx h
  | succ n ih =>
      have hlt : n < 10 := hn
      exact cut_sound n (stages ⟨n,hlt.trans (by decide)⟩) (stages ⟨n+1,Nat.lt_succ_of_le hn⟩)
        (pairs ⟨n,hlt⟩) (ih (Nat.le_of_lt hlt)) hx h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem active_final : active 10 = Finset.univ := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem final_generated (x : Fin 24 → ℝ) (hx : x ∈ K) (hn : ∀ p, 0 ≤ x p) :
    x ∈ Submodule.span ℝ≥0 (Set.range (family 10)) := by
  refine generated 10 (by decide) x hx ?_
  intro p _
  exact hn p

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem final_valid (i : Fin (rays 10).length) (p : Fin 24) : 0 ≤ family 10 i p :=
  (CompactContactConeCertificate.stage_valid 10 stage10 i).2.1 p (active_final.symm ▸ Finset.mem_univ p)

end OMA.MDO4.CompactContactConeChecked

namespace OMA.MDO4.CompactContactCone

open scoped BigOperators NNReal Matrix

open BlockGapCoordinates (K expectation blockIndicator blockIndicatorInt)

open RelaxedOrders (permutation)

open CompactContactConeCertificate (entry rays family)

open CompactContactConeChecked (final_generated final_valid)

abbrev RayIndex := (Fin 4 × Fin 4) ⊕ ((Fin 3 × Fin 6) ⊕ (Fin 24 × Bool))

private def pairSets : Fin 6 → Finset (Fin 4) := ![{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]

def movedExceptionalInt (center : Fin 24) (plus : Bool) (p : Fin 24) : ℤ :=
  let shifted := (permutation center)⁻¹ * permutation p
  let swap := Equiv.swap (1 : Fin 4) 2
  SpectralOrbit.exceptional (if plus then swap * shifted * swap else shifted)

theorem movedExceptional_canonical_labels (center : Fin 24) (plus : Bool) :
    ∃ left right : SpectralOrbit.Perm, ∀ p q : Fin 24,
      permutation q = left * permutation p * right →
        movedExceptionalInt center plus p = BlockGapCoordinates.exceptionalInt q := by
  let swap := Equiv.swap (1 : Fin 4) 2
  cases plus
  · refine ⟨swap * (permutation center)⁻¹, swap, ?_⟩
    intro p q hq
    rw [BlockGapCoordinates.exceptionalInt_eq_conjugate, hq]
    simp only [movedExceptionalInt, Bool.false_eq_true, if_false]
    congr 1
    ext i
    simp [swap, Equiv.Perm.mul_apply]
  · refine ⟨(permutation center)⁻¹, 1, ?_⟩
    intro p q hq
    rw [BlockGapCoordinates.exceptionalInt_eq_conjugate, hq, mul_one]
    rfl

private def rayInt (i : RayIndex) (p : Fin 24) : ℤ :=
  match i with
  | .inl (r,c) => blockIndicatorInt {r} {c} p
  | .inr (.inl (r,c)) => blockIndicatorInt (pairSets (Fin.castLE (by decide) r)) (pairSets c) p
  | .inr (.inr (center,plus)) => movedExceptionalInt center plus p

private def ray (i : RayIndex) (p : Fin 24) : ℝ := rayInt i p

private def label (i : ℕ) : RayIndex :=
  let z := (CompactContactConeData.labels >>> (7*i)) &&& 127
  if z < 16 then .inl (⟨(z/4)%4,Nat.mod_lt _ (by decide)⟩,⟨z%4,Nat.mod_lt _ (by decide)⟩)
  else if z < 34 then .inr (.inl (⟨((z-16)/6)%3,Nat.mod_lt _ (by decide)⟩,
    ⟨(z-16)%6,Nat.mod_lt _ (by decide)⟩))
  else .inr (.inr (⟨((z-34)/2)%24,Nat.mod_lt _ (by decide)⟩,decide ((z-34)%2=1)))

private def checkLabels : Bool := (rays 10).zipIdx.all fun (r,i) =>
  (List.finRange 24).all fun p => entry r p == rayInt (label i) p

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem labels_valid : checkLabels = true := by decide +kernel

private theorem final_label (i : Fin (rays 10).length) : family 10 i = ray (label i.val) := by
  funext p
  have hm : ((rays 10).get i,i.val) ∈ (rays 10).zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    exact List.getElem?_eq_getElem i.isLt
  have h := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp labels_valid _ hm) p (List.mem_finRange p))
  exact congrArg (fun z : ℤ => (z : ℝ)) h

private theorem nonnegative_block (U : SpectralOrbit.Unitary4) (I J : Finset (Fin 4)) :
    0 ≤ expectation (weight U) (blockIndicator I J) := by
  rw [BlockGapCoordinates.expectation_blockIndicator]
  by_cases he : I.card = J.card
  · let e : I ≃ J := Fintype.equivOfCardEq (by simpa using he)
    rw [show blockMass (weight U) I J = _ from blockMarginal_eq_normSq_det U I J (Equiv.refl I) e]
    exact Complex.normSq_nonneg _
  · rw [blockMass_zero_of_card_ne _ _ _ he]

theorem exists_negative_exceptional (U : SpectralOrbit.Unitary4) (g : Fin 24 → ℝ)
    (hg : g ∈ K) (hn : ∀ p, 0 ≤ g p) (hf : expectation (weight U) g < 0) :
    ∃ center plus, expectation (weight U) (fun p => (movedExceptionalInt center plus p : ℝ)) < 0 ∧
      ∀ p, g p = 0 → movedExceptionalInt center plus p = 0 := by
  classical
  let E := expectation (weight U)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ≥0).mp (final_generated g hg hn)
  simp only [NNReal.smul_def] at hc
  have he : (∑ i, (c i : ℝ)*E (family 10 i)) < 0 := by
    change E g < 0 at hf
    rw [← hc,map_sum] at hf
    simpa only [map_smul,smul_eq_mul] using hf
  have hi : ∃ i, (c i : ℝ)*E (family 10 i) < 0 := by
    by_contra! hb
    exact (Finset.sum_nonneg fun i _ => hb i).not_gt he
  obtain ⟨i,hi⟩ := hi
  have hE : E (family 10 i) < 0 := by
    by_contra! hb
    exact (mul_nonneg (c i).2 hb).not_gt hi
  have hci : 0 < (c i : ℝ) := by
    have hne : (c i : ℝ) ≠ 0 := fun hh => by rw [hh,zero_mul] at hi; exact lt_irrefl _ hi
    exact lt_of_le_of_ne (c i).2 hne.symm
  have hzero (p : Fin 24) (hp : g p = 0) : family 10 i p = 0 := by
    have hle := Finset.single_le_sum (f := fun j => (c j : ℝ)*family 10 j p)
      (fun j _ => mul_nonneg (c j).2 (final_valid j p)) (Finset.mem_univ i)
    have hv := congrFun hc p
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hp] at hv
    rw [hv] at hle
    exact (mul_eq_zero.mp (le_antisymm hle (mul_nonneg hci.le (final_valid i p)))).resolve_left hci.ne'
  rw [final_label i] at hE hzero
  generalize hk : label i.val = k at hE hzero
  rcases k with ⟨r,c⟩ | ⟨r,c⟩ | ⟨center,plus⟩
  · exact False.elim ((nonnegative_block U {r} {c}).not_gt hE)
  · exact False.elim ((nonnegative_block U (pairSets (Fin.castLE (by decide) r)) (pairSets c)).not_gt hE)
  · refine ⟨center,plus,hE,fun p hp => ?_⟩
    have hz : (movedExceptionalInt center plus p : ℝ) = 0 := hzero p hp
    exact_mod_cast hz

end OMA.MDO4.CompactContactCone

namespace OMA.MDO4.BlockGapRelabel

open scoped BigOperators Matrix

open SpectralOrbit (Perm Unitary4)

open RelaxedOrders (permutation)

open BlockGapCoordinates (expectation exceptional exceptionalCoefficient ordinary ordinaryCost normalized positiveAxes zeroPermutations)

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def relabelPerm (row col : Perm) : Perm ≃ Perm where
  toFun σ := col * σ * row⁻¹
  invFun σ := col⁻¹ * σ * row
  left_inv σ := by group
  right_inv σ := by group

def relabelUnitary (row col : Perm) (U : Unitary4) : Unitary4 := by
  refine ⟨U.val.submatrix row col, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change U.val.submatrix row col * (star U.val).submatrix col row = 1
  have h : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

theorem prod_submatrix (A : Mat) (row col σ : Perm) :
    (∏ i, (A.submatrix row col) i (σ i)) = ∏ i, A i (relabelPerm row col σ i) := by
  simpa [relabelPerm, Equiv.Perm.mul_apply] using
    Equiv.prod_comp row (fun i => A i ((col * σ * row⁻¹) i))

theorem weight_relabel (U : Unitary4) (row col σ : Perm) :
    weight (relabelUnitary row col U) σ = weight U (relabelPerm row col σ) := by
  have hdet : ((star U.val).submatrix col row).det =
      ((Equiv.Perm.sign col : ℤ) : ℂ) * ((Equiv.Perm.sign row : ℤ) : ℂ) * (star U.val).det := by
    have hsub : (star U.val).submatrix col row =
        ((star U.val).submatrix col id).submatrix id row := rfl
    rw [hsub, Matrix.det_permute', Matrix.det_permute]
    ring
  change (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, (U.val.submatrix row col) i (σ i)) *
    ((star U.val).submatrix col row).det).re = _
  rw [hdet, prod_submatrix]
  unfold weight
  simp only [relabelPerm, Equiv.coe_fn_mk, map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  congr 1
  ring

set_option maxHeartbeats 12000000 in
private theorem permutation_bijective : Function.Bijective permutation := by decide +kernel

noncomputable def permutationEquiv : Fin 24 ≃ Perm := Equiv.ofBijective permutation permutation_bijective

noncomputable def relabelIndex (row col : Perm) : Fin 24 ≃ Fin 24 :=
  permutationEquiv.trans ((relabelPerm row col).trans permutationEquiv.symm)

@[simp] theorem permutation_relabelIndex (row col : Perm) (p : Fin 24) :
    permutation (relabelIndex row col p) = relabelPerm row col (permutation p) := by
  exact permutationEquiv.apply_symm_apply _

theorem expectation_relabel (U : Unitary4) (row col : Perm) (g : Fin 24 → ℝ) :
    expectation (weight (relabelUnitary row col U)) (g ∘ relabelIndex row col) =
      expectation (weight U) g := by
  change (∑ p, g (relabelIndex row col p) * weight (relabelUnitary row col U) (permutation p)) =
    ∑ p, g p * weight U (permutation p)
  simp only [weight_relabel, ← permutation_relabelIndex]
  exact Equiv.sum_comp (relabelIndex row col) (fun p => g p * weight U (permutation p))

noncomputable def rankTwoGap (A : Mat) (M : ℝ) (p : Fin 24) : ℝ :=
  M - (SpectralCubic.products A p).re

theorem rankTwoGap_relabel (A : Mat) (M : ℝ) (row col : Perm) :
    rankTwoGap (A.submatrix row col) M = rankTwoGap A M ∘ relabelIndex row col := by
  funext p
  change M - (∏ i, (A.submatrix row col) i (permutation p i)).re =
    M - (∏ i, A i (permutation (relabelIndex row col p) i)).re
  rw [prod_submatrix, permutation_relabelIndex]

theorem card_zeroPermutations_comp (g : Fin 24 → ℝ) (e : Fin 24 ≃ Fin 24) :
    (zeroPermutations (g ∘ e)).card = (zeroPermutations g).card := by
  have hmap : (zeroPermutations (g ∘ e)).map e.toEmbedding = zeroPermutations g := by
    ext p
    obtain ⟨r, rfl⟩ := e.surjective p
    simp [zeroPermutations]
  rw [← hmap, Finset.card_map]

theorem expectation_rankTwoGap (U : Unitary4) (A : Mat) (M : ℝ) :
    expectation (weight U) (rankTwoGap A M) =
      M - ∑ σ : Perm, weight U σ * (∏ i, A i (σ i)).re := by
  change (∑ p, (M - (∏ i, A i (permutation p i)).re) * weight U (permutation p)) = _
  have hs := Equiv.sum_comp permutationEquiv
    (fun σ => (M - (∏ i, A i (σ i)).re) * weight U σ)
  change (∑ p, (M - (∏ i, A i (permutation p i)).re) * weight U (permutation p)) = _ at hs
  rw [hs]
  have hm : (∑ σ : Perm, weight U σ) = 1 :=
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

noncomputable def contactsAt (A : Mat) (M : ℝ) : Finset Perm := by
  classical
  exact Finset.univ.filter fun σ : Perm => (∏ i, A i (σ i)).re = M

theorem card_zeroPermutations_rankTwoGap (A : Mat) (M : ℝ) :
    (zeroPermutations (rankTwoGap A M)).card = (contactsAt A M).card := by
  classical
  have hmap : (zeroPermutations (rankTwoGap A M)).map permutationEquiv.toEmbedding = contactsAt A M := by
    ext σ
    obtain ⟨p, rfl⟩ := permutationEquiv.surjective σ
    have hmem : permutationEquiv p ∈ (zeroPermutations (rankTwoGap A M)).map permutationEquiv.toEmbedding ↔
        rankTwoGap A M p = 0 := by simp [zeroPermutations]
    have hperm : permutationEquiv p = permutation p := rfl
    rw [hmem]
    simp only [rankTwoGap, SpectralCubic.products, contactsAt, Finset.mem_filter, Finset.mem_univ,
      true_and, hperm, sub_eq_zero]
    exact eq_comm
  rw [← hmap, Finset.card_map]

theorem exists_canonical_failure (U : Unitary4) (A : Mat) (M : ℝ) (hA : A.rank ≤ 2)
    (hn : ∀ p, 0 ≤ rankTwoGap A M p) (hf : expectation (weight U) (rankTwoGap A M) < 0) :
    ∃ row col : Perm,
      let V := relabelUnitary row col U
      let B := A.submatrix row col
      let g := rankTwoGap B M
      B.rank ≤ 2 ∧ (∀ p, 0 ≤ g p) ∧ expectation (weight V) g < 0 ∧
        expectation (weight V) exceptional < 0 ∧
        (zeroPermutations g).card = (zeroPermutations (rankTwoGap A M)).card := by
  obtain ⟨center, plus, he, _⟩ := CompactContactCone.exists_negative_exceptional U (rankTwoGap A M)
    (BlockGapCoordinates.rankTwo_gap_mem_K A hA M) hn hf
  obtain ⟨left, right, hlabels⟩ := CompactContactCone.movedExceptional_canonical_labels center plus
  let e := relabelIndex right left⁻¹
  have hray : exceptional = (fun p => (CompactContactCone.movedExceptionalInt center plus p : ℝ)) ∘ e := by
    funext p
    have hp : permutation p = left * permutation (e p) * right := by
      rw [show e = relabelIndex right left⁻¹ from rfl, permutation_relabelIndex]
      change permutation p = left * (left⁻¹ * permutation p * right⁻¹) * right
      group
    change (BlockGapCoordinates.exceptionalInt p : ℝ) =
      (CompactContactCone.movedExceptionalInt center plus (e p) : ℝ)
    exact_mod_cast (hlabels (e p) p hp).symm
  refine ⟨right, left⁻¹, ?_⟩
  dsimp only
  rw [Matrix.rank_submatrix, rankTwoGap_relabel]
  refine ⟨hA, fun p => hn (e p), ?_, ?_, card_zeroPermutations_comp _ _⟩
  · rwa [expectation_relabel]
  · rwa [hray, expectation_relabel]

theorem exists_canonical_seven_contact_budget (U : Unitary4) (A : Mat) (M : ℝ)
    (hA : A.rank ≤ 2) (hn : ∀ p, 0 ≤ rankTwoGap A M p)
    (hf : expectation (weight U) (rankTwoGap A M) < 0)
    (hseven : 7 ≤ (zeroPermutations (rankTwoGap A M)).card) :
    ∃ row col : Perm,
      let V := relabelUnitary row col U
      let B := A.submatrix row col
      let g := rankTwoGap B M
      B.rank ≤ 2 ∧ expectation (weight V) exceptional < 0 ∧
        0 < exceptionalCoefficient g ∧
        (∀ i, 0 ≤ normalized g i) ∧
        (∀ p, g p = exceptionalCoefficient g *
          (exceptional p + ∑ i, normalized g i * ordinary i p)) ∧
        (∑ i, normalized g i * ordinaryCost (weight V) i) < -expectation (weight V) exceptional ∧
        (positiveAxes g).card ≤ 6 := by
  obtain ⟨row, col, hB, hnonneg, hfail, hneg, hcard⟩ := exists_canonical_failure U A M hA hn hf
  refine ⟨row, col, hB, hneg, ?_⟩
  exact BlockGapCoordinates.seven_contact_budget_of_gap _ _
    (BlockGapCoordinates.rankTwo_gap_mem_K _ hB M) hnonneg hneg hfail (hcard ▸ hseven)

end OMA.MDO4.BlockGapRelabel

namespace OMA.MDO4.ContactFiber

abbrev Indices := Fin 4

noncomputable def value (c : Indices → ℂ) (α β : ℂ) (i j k : Indices) : ℂ :=
  c i * (1 + c j) * (α + β * c k)

noncomputable def matchingScore (c : Indices → ℂ) (α β : ℂ) (σ : Equiv.Perm Indices) : ℂ :=
  value c α β (σ 0) (σ 1) (σ 2)

end OMA.MDO4.ContactFiber

namespace OMA.MDO4.ProductCone

open scoped BigOperators

open Matrix

open RelaxedOrders (permutation)

abbrev Label := Fin 4

abbrev Perm := Equiv.Perm Label

abbrev Mat := Matrix Label Label ℂ

noncomputable def products (A : Mat) (s : Perm) : ℂ := ∏ i, A i (s i)

end OMA.MDO4.ProductCone

namespace OMA.MDO4.ContactGrowth

open scoped BigOperators Topology

open Set Filter ProductCone MvPolynomial

abbrev Params := Fin 6 → ℂ

abbrev Poly := MvPolynomial (Fin 6) ℂ

def nodeIndex (i : Fin 4) : Fin 6 := i.castLE (by decide)

noncomputable def matching (s : ProductCone.Perm) : Poly :=
  X (nodeIndex (s 0)) * (1 + X (nodeIndex (s 1))) * (X 4 + X 5 * X (nodeIndex (s 2)))

theorem eval_matching (x : Params) (s : ProductCone.Perm) :
    aeval x (matching s) = ContactFiber.matchingScore (x ∘ nodeIndex) (x 4) (x 5) s := by
  simp [matching,ContactFiber.matchingScore,ContactFiber.value]

theorem matching_realization (x : Params) : ∃ A : Mat, A.rank ≤ 2 ∧
    ∀ s : ProductCone.Perm, products A s = aeval x (matching s) := by
  let L : Matrix Label (Fin 2) ℂ := !![0,1; 1,1; x 4,x 5; 1,0]
  let R : Matrix (Fin 2) Label ℂ := Matrix.of ![fun _ => 1,x ∘ nodeIndex]
  let A : Mat := Matrix.of ![x ∘ nodeIndex,fun i => 1+x (nodeIndex i),
    fun i => x 4+x 5*x (nodeIndex i),fun _ => 1]
  have hA : A = L*R := by
    ext i j
    fin_cases i <;> simp [A,L,R,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨A,hA ▸ (Matrix.rank_mul_le_left L R).trans L.rank_le_width,?_⟩
  intro s
  rw [products,Fin.prod_univ_four,eval_matching]
  change (_*_*_*1 : ℂ) = _
  rw [mul_one]
  rfl

end OMA.MDO4.ContactGrowth

namespace OMA.MDO4.SevenContactTarget

open scoped BigOperators

open BlockGapCoordinates (expectation exceptional ordinary ordinaryCost exceptional_nonneg ordinary_nonneg expectation_ordinary exceptionalCoefficient normalized zeroPermutations)

open BlockGapRelabel (Mat rankTwoGap permutationEquiv relabelUnitary)

open ContactGrowth (Params matching)

open MvPolynomial (aeval)

open SpectralOrbit (Perm Unitary4)

noncomputable def positiveSupport (x : Fin 13 → ℝ) : Finset (Fin 13) := by
  classical
  exact Finset.univ.filter fun i => 0 < x i

end OMA.MDO4.SevenContactTarget

namespace OMA.MDO4.CanonicalContactNormalization

open scoped BigOperators Matrix

open BlockGapCoordinates (blockSets blockIndicatorInt exceptional exceptionalInt ordinary ordinaryCost expectation normalized exceptionalCoefficient zeroPermutations)

open BlockGapRelabel (Mat permutationEquiv rankTwoGap relabelUnitary contactsAt)

open RelaxedOrders (permutation)

open SpectralOrbit (Perm Unitary4)

def indicator (I J : Finset (Fin 4)) (s : Perm) : ℝ :=
  if I.image s = J then 1 else 0

noncomputable def ray (s : Perm) : ℝ :=
  ((∑ i, indicator {i} {i} s) + indicator {0,1} {0,2} s + indicator {0,1} {1,3} s
    - indicator {0,2} {0,1} s - indicator {0,2} {2,3} s) / 2

def axis (i : Fin 13) := indicator (blockSets i).1 (blockSets i).2

private theorem indicator_at (q : Fin 24) (I J : Finset (Fin 4)) :
    (blockIndicatorInt I J q : ℝ) = indicator I J (permutation q) := by
  unfold blockIndicatorInt indicator
  split <;> norm_num

theorem ordinary_at (i : Fin 13) (q : Fin 24) : ordinary i q = axis i (permutation q) := by
  unfold ordinary axis
  rw [BlockGapCoordinates.ordinaryInt_eq_blockIndicator]
  exact indicator_at q _ _

theorem exceptional_at (q : Fin 24) : exceptional q = ray (permutation q) := by
  have h := congrArg (fun a : ℤ => (a : ℝ)) (BlockGapCoordinates.exceptionalInt_eq_blocks q)
  push_cast at h
  simp only [indicator_at] at h
  unfold exceptional ray
  linarith only [h]

theorem mean_ray (V : Unitary4) :
    expectation (weight V) exceptional = ∑ s, ray s * weight V s := by
  change (∑ q, exceptional q * weight V (permutation q)) = _
  simp_rw [exceptional_at]
  exact Equiv.sum_comp permutationEquiv (fun s => ray s * weight V s)

theorem normalize (U : Unitary4) (A : Mat) (M : ℝ) (hA : A.rank ≤ 2) :
    let h (s : Perm) := (∏ i, A i (s i)).re
    (∀ s, h s ≤ M) → 7 ≤ (Finset.univ.filter (fun s => h s = M)).card →
    M < ∑ s, weight U s * h s →
    ∃ (V : Unitary4) (B : Mat) (M μ : ℝ) (x : Fin 13 → ℝ),
      B.rank ≤ 2 ∧ 0 < μ ∧ (∀ i, 0 ≤ x i) ∧
      (∀ s : Perm, M - (∏ r, B r (s r)).re = μ * (ray s + ∑ i, x i * axis i s)) ∧
      (SevenContactTarget.positiveSupport x).card ≤ 6 ∧ (∑ s, ray s * weight V s) < 0 ∧
      (∑ i, x i * ordinaryCost (weight V) i) < -(∑ s, ray s * weight V s) := by
  classical
  intro h hm hc fail
  have hn (q : Fin 24) : 0 ≤ rankTwoGap A M q := by
    exact sub_nonneg.mpr (hm (permutation q))
  have neg : expectation (weight U) (rankTwoGap A M) < 0 := by
    rw [BlockGapRelabel.expectation_rankTwoGap]
    exact sub_neg.mpr fail
  have card : 7 ≤ (zeroPermutations (rankTwoGap A M)).card := by
    rw [BlockGapRelabel.card_zeroPermutations_rankTwoGap]
    exact hc
  obtain ⟨r, s, hr, he, hμ, hx, hg, hb, hs⟩ :=
    BlockGapRelabel.exists_canonical_seven_contact_budget U A M hA hn neg card
  let V := relabelUnitary r s U
  let B := A.submatrix r s
  let g := rankTwoGap B M
  refine ⟨V, B, M, exceptionalCoefficient g, normalized g, hr, hμ, hx, ?_, hs, ?_, ?_⟩
  · intro t
    obtain ⟨q, rfl⟩ := permutationEquiv.surjective t
    change rankTwoGap B M q = exceptionalCoefficient g *
      (ray (permutation q) + ∑ i, normalized g i * axis i (permutation q))
    rw [← exceptional_at]
    simp_rw [← ordinary_at]
    exact hg q
  · exact mean_ray V ▸ he
  · exact mean_ray V ▸ hb

end OMA.MDO4.CanonicalContactNormalization


theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2_H3_R1.H1 :=
  OMA.MDO4.CanonicalContactNormalization.normalize
