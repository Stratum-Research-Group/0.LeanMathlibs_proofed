import Desingularization.FunctorialResolution.JetTubes.JetSetup.CanonicalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.SelfActions
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraFrameChartAlgebra
attribute [local instance high] framePolySelfAction frameChartSelfAction

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

lemma canonicalFrame_eq (hu : S.FrameDenominatorIsUnit TA g Jm) (z : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) :
    S.frameRingLift (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) (S.canonical_denominator_isUnit TA g Jm hu) z = S.frameChartRingLift TA g Jm hu z := by
  have h : S.framePolyEval (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) =
      S.frameChartPolyEval TA g Jm := S.framePolyEval_canonical_eq TA g Jm
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers S.frameDenominatorPoly) ?_) z
  simp only [frameRingLift, IsLocalization.Away.lift_comp, h]
  exact (IsLocalization.Away.lift_comp _ hu).symm

lemma psiCoordinate_inl (hu : S.FrameDenominatorIsUnit TA g Jm) (l' : Fin S.L) :
    S.coordinateImage TA g Jm hu (Sum.inl l') = S.frameRingLift (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm) (S.canonicalScalar TA g Jm) (S.canonical_denominator_isUnit TA g Jm hu)
      (S.coefficientMap (MvPolynomial.X l')) + S.canonicalParameter TA g Jm ^ S.M * S.canonicalOffset TA g Jm l' := by
  have e1 := S.canonicalFrame_eq TA g Jm hu (S.coefficientMap (MvPolynomial.X l'))
  have e2 := S.parameter_pow_mul_offset TA g Jm l'
  change S.frameChartRingLift TA g Jm hu (S.coefficientMap (MvPolynomial.X l')) +
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
      (S.tubeParameter TA g Jm ^ S.M * S.frameVariable TA g Jm (Sum.inr (Sum.inr l'))) = _
  exact congrArg₂ (· + ·) e1.symm e2


end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
