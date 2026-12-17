import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

namespace FlatFromSpecStalk

theorem flat_fromSpecStalk_of_isAffineOpen {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    Flat (hU.fromSpecStalk hx) := by
  dsimp only [IsAffineOpen.fromSpecStalk]
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    rw [Flat.SpecMap_iff]
    let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  infer_instance

end FlatFromSpecStalk

theorem flatFromSpecStalk : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.FlatFromSpecStalk.{u} := by
  intro B t
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.FlatFromSpecStalk.flat_fromSpecStalk_of_isAffineOpen _ _

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
