import Mathlib

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
open Matrix

theorem exists_cols_det_ne_zero_of_linearIndependent_rows {K : Type u} [Field K] {m : ℕ} {ιB : Type*} [Fintype ιB] (Q : Matrix (Fin m) (ιB) K)
    (h : LinearIndependent K Q.row) : ∃ β : Fin m → ιB, (Matrix.of fun l k => Q l (β k)).det ≠ 0 := by
  have hrow : Module.finrank K (Submodule.span K (Set.range Q.row)) = m := by
    rw [finrank_span_eq_card h, Fintype.card_fin]
  have hcol : Module.finrank K (Submodule.span K (Set.range Q.col)) = m := by
    rw [Matrix.finrank_span_range_col, Matrix.rank_eq_finrank_span_row, hrow]
  obtain ⟨κ', a, ha, hsp, hli⟩ := exists_linearIndependent' K Q.col
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = m := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hsp, hcol]
  let e : Fin m ≃ κ' := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hli' : LinearIndependent K (Matrix.of fun l k => Q l ((a ∘ e) k)).col := by
    have : (Matrix.of fun l k => Q l ((a ∘ e) k)).col = (Q.col ∘ a) ∘ e := by
      ext k l; rfl
    rw [this]; exact hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hli')).ne_zero

theorem exists_cols_eventually_det_ne_zero_and_cramer {K : Type u} [Field K] {Γ : Type u} (U : Ultrafilter Γ) {m : ℕ} {ιB : Type*} [Fintype ιB]
    (q : Γ → Matrix (Fin m) (ιB) K) (pv : Γ → ιB → K) (A : Γ → Fin m → K)
    (hind : ∀ g, LinearIndependent K (q g).row) (hsol : ∀ g b, ∑ l, A g l * q g l b = pv g b) :
    ∃ β : Fin m → ιB, (∀ᶠ g in (U : Filter Γ), (Matrix.of fun l k => q g l (β k)).det ≠ 0) ∧
      ∀ g, (Matrix.of fun l k => q g l (β k)).det ≠ 0 → ∀ l,
        A g l * (Matrix.of fun l' k => q g l' (β k)).det =
          ((Matrix.of fun l' k => q g l' (β k)).updateRow l (fun k => pv g (β k))).det := by
  classical
  have hall : ∀ᶠ g in (U : Filter Γ), ∃ β : Fin m → ιB,
      (Matrix.of fun l k => q g l (β k)).det ≠ 0 :=
    Filter.Eventually.of_forall fun g => exists_cols_det_ne_zero_of_linearIndependent_rows (q g) (hind g)
  obtain ⟨β, hβ⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hall
  refine ⟨β, hβ, fun g hg l => ?_⟩
  set Mg := Matrix.of fun l k => q g l (β k)
  have hsys : Mgᵀ *ᵥ A g = fun k => pv g (β k) := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Mg, Matrix.of_apply]
    rw [← hsol g (β k)]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hdet : Mgᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hc : Mgᵀ.cramer (fun k => pv g (β k)) = Mg.det • A g := by
    apply Matrix.mulVec_injective_of_det_ne_zero hdet
    rw [Matrix.mulVec_cramer, ← hsys, Matrix.mulVec_smul, Matrix.det_transpose]
  have := congrFun hc l
  rw [Matrix.cramer_transpose_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [mul_comm, ← this]

end Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
