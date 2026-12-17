import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothCancellation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.smooth_cancellation : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothOfCompEtale.{u} := by
  intro X Y Z h g _ _
  have hΓ : IsOpenImmersion (pullback.lift (𝟙 X) h (by simp) : X ⟶ pullback (h ≫ g) g) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (pullback_lift_diagonal_isPullback h g) inferInstance
  rw [show h = pullback.lift (𝟙 X) h (by simp) ≫ pullback.snd (h ≫ g) g from
    (pullback.lift_snd _ _ _).symm]
  infer_instance

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothCancellation
