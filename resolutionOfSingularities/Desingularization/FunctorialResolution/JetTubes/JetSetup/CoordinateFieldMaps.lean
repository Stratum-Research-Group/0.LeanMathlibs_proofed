import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeAndFrameChartAlgebras
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

section

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

private theorem apply_ofInjective_symm_comp_aux {R₀ A₀ B₀ C₀ : Type*} [CommSemiring R₀] [Semiring A₀] [Semiring B₀]
    [Semiring C₀] [Algebra R₀ A₀] [Algebra R₀ B₀] [Algebra R₀ C₀] (f : A₀ →ₐ[R₀] B₀) (hf : Function.Injective f)
    (h : C₀ →ₐ[R₀] f.range) (c : C₀) :
    f (((AlgEquiv.ofInjective f hf).symm : f.range →ₐ[R₀] A₀).comp h c) = h c := by
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  conv_rhs => rw [← (AlgEquiv.ofInjective f hf).apply_symm_apply (h c)]
  rw [AlgEquiv.ofInjective_apply]

theorem awayToFractionField_subalgebraToLocalization [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) (R : Subalgebra k S.AmbientFunctionField) {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0)
    (hR : ∀ x ∈ R, S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm hs).range) (x : R) :
    S.awayToFractionField TA g Jm hs (S.subalgebraToLocalization TA g Jm hu hinj R hs hR x) = S.coordinateFieldMap TA g Jm hu hinj x := by
  unfold subalgebraToLocalization
  exact apply_ofInjective_symm_comp_aux _ _ _ _

theorem coordinateFieldMap_coordinate [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) :
    S.coordinateFieldMap TA g Jm hu hinj (S.ambientCoordinate v) = S.coordinateImage TA g Jm hu v := by
  unfold coordinateFieldMap ambientCoordinate
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  simp [coordinatePolyMap]

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
