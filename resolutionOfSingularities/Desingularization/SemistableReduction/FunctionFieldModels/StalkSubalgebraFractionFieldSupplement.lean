import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalk
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionField
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels.Normalization
open Desingularization.SemistableReduction.BallPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem exists_mul_germ_eq_germ {W : S.Opens} (hW : IsAffineOpen W) {x : S} (hx : x ∈ W) (a : S.presheaf.stalk x) :
    ∃ b t : Γ(S, W), IsUnit ((S.presheaf.germ W x hx).hom t) ∧
      a * (S.presheaf.germ W x hx).hom t = (S.presheaf.germ W x hx).hom b := by
  let _ : Algebra Γ(S, W) (S.presheaf.stalk x) := (S.presheaf.germ W x hx).hom.toAlgebra
  have := hW.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl a
  refine ⟨b, t, IsLocalization.map_units (S.presheaf.stalk x) t, ?_⟩
  exact IsLocalization.mk'_spec (S.presheaf.stalk x) b t

end Desingularization.SemistableReduction.SchemeModels.Normalization

