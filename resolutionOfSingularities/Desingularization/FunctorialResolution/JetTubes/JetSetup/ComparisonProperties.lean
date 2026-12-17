import Desingularization.FunctorialResolution.JetTubes.JetSetup.SubchartProperties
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
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

section

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
  [IsDomain (S.FrameChartAlgebra TA g Jm)]

def NormComparisonAt (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) (D : S.PatchAtlas)
    (hG : D.IsAdmissible) (a : Fin D.numPatches) (w : S.FrameChartAlgebra TA g Jm) : Prop :=
  ∀ hD0 : ∀ x ∈ D.blowupChart a, S.coordinateFieldMap TA g Jm hu hinj x ∈ S.chartRing TA g Jm w,
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ y : HahnArc k κ (S.chartRing TA g Jm w) ⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩,
        supNorm y (Ideal.span (Set.range fun j =>
          (⟨S.coordinateFieldMap TA g Jm hu hinj (D.fittingGenerator a j), hD0 _ (hG.fittingGenerator_mem a j)⟩ : S.chartRing TA g Jm w)) : Set (S.chartRing TA g Jm w)) =
        supNorm y (Ideal.span {(⟨S.discriminantInFraction TA g Jm, S.discriminantInFraction_mem TA g Jm w⟩ : S.chartRing TA g Jm w)} : Set (S.chartRing TA g Jm w))) ∧
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ y : HahnArc k κ (S.chartRing TA g Jm w) ⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩,
        supNorm y (Ideal.span (Set.range fun e =>
          (⟨S.coordinateFieldMap TA g Jm hu hinj (D.mixedGenerator a e), hD0 _ (ChartSubalgebras.selected_mem_base D hG a e)⟩ : S.chartRing TA g Jm w)) :
            Set (S.chartRing TA g Jm w)) =
        supNorm y (Ideal.span {(⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩ : S.chartRing TA g Jm w) ^ S.M *
          ⟨S.discriminantInFraction TA g Jm, S.discriminantInFraction_mem TA g Jm w⟩} : Set (S.chartRing TA g Jm w)))

def SubalgebraComparisonAt (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) (D : S.PatchAtlas)
    (a : Fin D.numPatches) (w : S.FrameChartAlgebra TA g Jm) : Prop :=
  ∀ X' : Subalgebra k (S.FrameChartField TA g Jm), S.SubchartProperties TA g Jm D a (S.coordinateFieldMap TA g Jm hu hinj) X' → X' ≤ S.chartRing TA g Jm w →
    ∀ (j₀ : Fin (D.numFittingGenerators a)) (e₀ : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)),
      S.PatchMembership TA g Jm D (Sigma.mk a (j₀, e₀) : D.ChartIndex) (S.coordinateFieldMap TA g Jm hu hinj) X'

end

def ChartNormComparison (D : S.PatchAtlas) : Prop :=
  S.SmoothChartsExist → ∀ hG : D.IsAdmissible, D.AllPatchesStandardOrTrivial → D.IsCovering →
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)},
    S.jetData.degree i = (a' + 1, 0) → S.jetData.degree j = (0, b' + 1) →
    ∀ (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords),
    (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
    ∀ [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
      (a : Fin D.numPatches), S.IsDescentPatch D a → ∀ (w : S.FrameChartAlgebra TA g Jm), w ≠ 0 →
      (S.frameChartToField TA g Jm (S.frameFactor TA g Jm))⁻¹ ∈ S.chartRing TA g Jm w →
      (S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator a))⁻¹ ∈ S.chartRing TA g Jm w →
      (S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator a))⁻¹ ∈ S.chartRing TA g Jm w →
      S.NormComparisonAt TA g Jm hu hinj D hG a w

def ChartSubalgebraComparison (D : S.PatchAtlas) : Prop :=
  S.SmoothChartsExist → ∀ _hG : D.IsAdmissible, D.AllPatchesStandardOrTrivial → D.IsCovering →
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)},
    S.jetData.degree i = (a' + 1, 0) → S.jetData.degree j = (0, b' + 1) →
    ∀ (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords),
    (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
    ∀ [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
      (a : Fin D.numPatches), S.IsDescentPatch D a → ∀ (w : S.FrameChartAlgebra TA g Jm), w ≠ 0 →
      (S.frameChartToField TA g Jm (S.frameFactor TA g Jm))⁻¹ ∈ S.chartRing TA g Jm w →
      (S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator a))⁻¹ ∈ S.chartRing TA g Jm w →
      (S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator a))⁻¹ ∈ S.chartRing TA g Jm w →
      S.SubalgebraComparisonAt TA g Jm hu hinj D a w

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
