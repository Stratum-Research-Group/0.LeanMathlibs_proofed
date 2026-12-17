import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives

open Module

theorem exists_det_submatrix_ne_zero_of_linearIndependent {K : Type*} [Field K] {c n : ℕ} (A : Matrix (Fin c) (Fin n) K)
    (h : LinearIndependent K A.row) : ∃ s : Fin c ↪ Fin n, (A.submatrix id s).det ≠ 0 := by
  classical
  have hrank : A.rank = c := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card h, Fintype.card_fin]
  have hspan : Submodule.span K (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_col, hrank, finrank_fin_fun]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b : Basis κ K (Fin c → K) := Basis.mk hli (by rw [hsp, hspan])
  have hcard : Fintype.card κ = c := by
    rw [← finrank_eq_card_basis b, finrank_fin_fun]
  let e : Fin c ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  have hB : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    have : (A.submatrix id (a ∘ e)).col = (A.col ∘ a) ∘ e := by
      funext k j; rfl
    rw [this]; exact hli.comp e e.injective
  rw [Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hB
  exact hB.ne_zero

theorem exists_ne_zero_vecMul_eq_zero_of_det_submatrix_eq_zero {R : Type*} [CommRing R] [IsDomain R] {c n : ℕ} (A : Matrix (Fin c) (Fin n) R)
    (h : ∀ s : Fin c ↪ Fin n, (A.submatrix id s).det = 0) : ∃ v : Fin c → R, v ≠ 0 ∧ Matrix.vecMul v A = 0 := by
  classical
  let K := FractionRing R
  let f := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  let A' := A.map f
  have hdep : ¬ LinearIndependent K A'.row := by
    intro hli
    obtain ⟨s, hs⟩ := exists_det_submatrix_ne_zero_of_linearIndependent A' hli
    apply hs
    have : A'.submatrix id s = (f.mapMatrix (A.submatrix id s)) := rfl
    rw [this, ← RingHom.map_det, h s, map_zero]
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨w, hw, j0, hj0⟩ := hdep
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ w
  choose v hv using fun j => hb j (Finset.mem_univ j)
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have := hv j0
    rw [hv0, Pi.zero_apply, map_zero, Algebra.smul_def] at this
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact hb0 (hf (by rw [h1, map_zero]))
    · exact hj0 h1
  · funext k
    apply hf
    have hk := congrFun hw k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero]
    have : ∀ j, f (v j) * f (A j k) = f b * (w j * A' j k) := by
      intro j
      rw [hv j, Algebra.smul_def]; simp [A', f, mul_assoc]
    simp only [this, ← Finset.mul_sum]
    rw [show ∑ j, w j * A' j k = 0 by simpa [Matrix.row] using hk, mul_zero]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives
