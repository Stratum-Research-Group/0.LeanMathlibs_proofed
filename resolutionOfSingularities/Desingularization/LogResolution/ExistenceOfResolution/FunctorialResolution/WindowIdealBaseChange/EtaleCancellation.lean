import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.EtaleCancellation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.smooth_of_comp_etale : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothOfCompEtale.{u} := by
  intro X Y Z h g hg hk
  have hΓ : IsOpenImmersion (pullback.lift (𝟙 X) h (by simp) : X ⟶ pullback (h ≫ g) g) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (pullback_lift_diagonal_isPullback h g) inferInstance
  have e : h = pullback.lift (𝟙 X) h (by simp) ≫ pullback.snd (h ≫ g) g :=
    (pullback.lift_snd _ _ _).symm
  rw [e]
  infer_instance

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.EtaleCancellation
