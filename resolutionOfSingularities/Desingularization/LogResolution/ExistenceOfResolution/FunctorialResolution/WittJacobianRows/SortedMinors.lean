import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.UntiltNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.MinorEstimates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.RowRelations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.SortedMinors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.norm_det_submatrix_le_of_strictMono (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {M c : ℕ}
    (X : Matrix (Fin M) (Fin c) (WittVector p O)) (B : NNReal)
    (hB : ∀ f : Fin c → Fin M, StrictMono f → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (X.submatrix f id).det ≤ B) (r : Fin c → Fin M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (X.submatrix r id).det ≤ B := by
  by_cases hr : Function.Injective r
  · obtain ⟨g0, σ, hg0, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.exists_strictMono_comp_perm_of_injective r hr
    have e : X.submatrix (g0 ∘ σ) id = (X.submatrix g0 id).submatrix σ id := rfl
    rw [e, Matrix.det_permute, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.untiltNorm_mul_of_mul_self_eq_one Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sign_mul_self σ)]
    exact hB g0 hg0
  · obtain ⟨a, b, hab, hne⟩ : ∃ a b, r a = r b ∧ a ≠ b := by
      by_contra hcon
      exact hr fun a b h => by_contra fun hne => hcon ⟨a, b, h, hne⟩
    rw [Matrix.det_zero_of_row_eq hne (by ext k; simp [hab]), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_zero Vp hξ]
    exact zero_le

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.SortedMinors
