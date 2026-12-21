import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2
import Mathlib

-- Adapted from Wylie Qian's seven-contact normalization, Apache-2.0.
-- Source: https://github.com/wylie-qian/marcus-de-oliveira-4d/tree/ee24f040189a568bdace4b5bacfee8ff7cd69526
-- The input here is any rank-two matrix. The application is the December H3.

/-! The fixed exceptional vector and the thirteen block indicators describe
normalized rank-two matching gaps. A failing configuration with seven contacts
reduces to at most six positive ordinary coefficients in these coordinates. -/
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2_H3_R1

open scoped BigOperators Matrix

/-- Every strict support failure with seven contacts yields a normalized
rank-two gap and a strict violation of its canonical budget. -/
def H1 : Prop :=
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Equiv.Perm (Fin 4)) : ℝ := if I.image s = J then 1 else 0
  let e (s : Equiv.Perm (Fin 4)) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (s : Equiv.Perm (Fin 4)) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) := ∑ s, e s * w V s
  let cost (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i : Fin 13) :=
    ∑ s : Equiv.Perm (Fin 4), if (blocks i).1.image s = (blocks i).2 then w V s else 0
  ∀ (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M : ℝ),
    A.rank ≤ 2 →
    let h (s : Equiv.Perm (Fin 4)) := (∏ i, A i (s i)).re
    (∀ s, h s ≤ M) → 7 ≤ (Finset.univ.filter (fun s => h s = M)).card →
    M < ∑ s, w U s * h s →
    ∃ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
      A.rank ≤ 2 ∧
      0 < μ ∧
      (∀ i, 0 ≤ x i) ∧
      (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) ∧
      (Finset.univ.filter (fun i => 0 < x i)).card ≤ 6 ∧
      exceptional V < 0 ∧
      (∑ i, x i * cost V i) < -exceptional V

/-- The canonical lower bound for rank-two gaps supported on at most six
ordinary blocks, with the signed weights of an actual unitary. -/
def H2 : Prop :=
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Equiv.Perm (Fin 4)) : ℝ := if I.image s = J then 1 else 0
  let e (s : Equiv.Perm (Fin 4)) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (s : Equiv.Perm (Fin 4)) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) := ∑ s, e s * w V s
  let cost (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i : Fin 13) :=
    ∑ s : Equiv.Perm (Fin 4), if (blocks i).1.image s = (blocks i).2 then w V s else 0
  ∀ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    (Finset.univ.filter (fun i => 0 < x i)).card ≤ 6 →
    exceptional V < 0 →
    -exceptional V ≤ ∑ i, x i * cost V i

/-- This factorization also works when nodes repeat or some sums vanish. -/
theorem rank_additive (a b : Fin 4 → ℂ) :
    (Matrix.of fun i j => a i + b j).rank ≤ 2 := by
  let L : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun i => ![a i, 1]
  let R : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of ![fun _ => 1, b]
  have hfac : (Matrix.of fun i j => a i + b j) = L * R := by
    ext i j
    simp [L, R, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfac]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_width

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2.H3 := by
  classical
  intro normalize bound n _ _ hn U _ s a b w p hmax hseven
  let e : Fin 4 ≃ n := (Fintype.equivFinOfCardEq hn).symm
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => a (e i) + b (e j)
  have hrank : A.rank ≤ 2 := rank_additive (a ∘ e) (b ∘ e)
  let V : unitary (Matrix (Fin 4) (Fin 4) ℂ) := by
    refine ⟨U.val.submatrix e e, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
    change U.val.submatrix e e * (star U.val).submatrix e e = 1
    have hu : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
    rw [Matrix.submatrix_mul_equiv, hu, Matrix.submatrix_one_equiv]
  let m (σ : Equiv.Perm (Fin 4)) :=
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, V.val i (σ i)) * (star V.val).det).re
  let t (r : ℝ) := Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => (∏ i, A i (σ i)).re = r)
  have hw (σ : Equiv.Perm (Fin 4)) : m σ = w (e.permCongr σ) := by
    have hp : (∏ i, U.val (e i) (e (σ i))) = ∏ j, U.val j (e.permCongr σ j) := by
      simpa using Equiv.prod_comp e (fun j => U.val j (e.permCongr σ j))
    change (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val (e i) (e (σ i))) *
      ((star U.val).submatrix e e).det).re = _
    dsimp only [w]
    rw [hp, Matrix.det_submatrix_equiv_self, Equiv.Perm.sign_permCongr]
  have hv (σ : Equiv.Perm (Fin 4)) : (∏ i, A i (σ i)).re = p (e.permCongr σ) := by
    apply congrArg Complex.re
    simpa [A] using Equiv.prod_comp e (fun j => a j + b (e.permCongr σ j))
  have hmax' (σ : Equiv.Perm (Fin 4)) : (∏ i, A i (σ i)).re ≤ p s :=
    (hv σ).le.trans (hmax _)
  have he : (t (p s)).map e.permCongr.toEmbedding =
      Finset.univ.filter (fun σ => p σ = p s) := by
    ext τ
    obtain ⟨σ, rfl⟩ := e.permCongr.surjective τ
    have hmem : e.permCongr σ ∈ (t (p s)).map e.permCongr.toEmbedding ↔
        σ ∈ t (p s) := by simp
    rw [hmem]
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, hv]
  rw [← he, Finset.card_map] at hseven
  have hh : (∑ σ : Equiv.Perm (Fin 4), m σ * (∏ i, A i (σ i)).re) ≤ p s := by
    by_contra! fail
    obtain ⟨W, B, M, μ, x, hB, hμ, hx, hgap, haxes, hneg, hbad⟩ :=
      normalize V A (p s) hrank hmax' hseven fail
    exact (not_lt_of_ge (bound W B M μ x hB hμ hx hgap haxes hneg)) hbad
  simp_rw [hw, hv] at hh
  exact (Equiv.sum_comp e.permCongr (fun σ => w σ * p σ)).symm.le.trans hh

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2_H3_R1
