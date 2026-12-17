import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealBoundedCharts
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

theorem existsSncResolvingBlowupWithCenter_of_toricResolution (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hE : ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE k n)
    (hTR : GlobalPresentations.ToricResolution k) : ExistsSimpleNormalCrossingsResolvingBlowupWithCenter k := by
  intro X f _ _ _ _ I₀ e hnr hgen he
  let _ : Algebra k X.functionField := (InitialFrames.baseFieldToFunctionField f).toAlgebra
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let M₀ := InitialFrames.modelOfStructureMorphism f
  obtain ⟨n, hn⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.TopologicalKrullDimension.exists_topologicalKrullDim_le_of_quasiCompact f
  obtain ⟨J, hV, hJ, hreg, hsnc, hPr, hone⟩ :=
    existsNormalizedBlowupResolutionOfCenter k n (Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.relativeConditionOfInitialFrame_of_hasRelativeResolution k n (hE n)) hTR X.functionField X M₀ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizationFinite k) I₀
      (InitialFrames.trdeg_functionField_le_of_topologicalKrullDim_le f n hn) hnr hgen
  obtain ⟨a, W, hW, M', π, hbl, hle, hsupp, -, hnbl, hdom, hregW, hprop, hiso⟩ :=
    exists_regular_isBlowupAlongIdealSheaf_le_of_support_subset k (blowupChartPointIsNormalizedBlowupChartPoint k) (conductorContainsPow k) (blowupChartOfLocalRingDescendsToAffine k) (powMulIntegralClosurePowEqSpanAt k) (idealOfPushforwardEqSpanOnAffine_of_sectionsSpan k (idealOfSheafEqSpanSectionsOnAffine k))
      (idealOfSheafEqSpanSectionsOnAffine k) M₀ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizationFinite k) I₀ e hnr hgen he J hV hJ hreg hPr hone
  have hVn : IsNormalSeparatedVariety (normalizedBlowup (NormalizationModels.normalizationModel M₀ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizationFinite k)).space J) :=
    ((Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k).var hV hJ).1
  refine ⟨a, W, π, hbl, hle, hsupp, hW, hregW, hprop, hiso, fun w => ?_⟩
  obtain ⟨A, hA, hRA, -⟩ := ValuationCenters.exists_isAffineChart_mem_spec hVn (hnbl w)
  refine SimpleNormalCrossingsStalks.exists_regularParameters_of_isSimpleNormalCrossingsAt (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartProperties.sncIffRegularMonomialBoundary k) M' w _ ⟨A, hA, hRA⟩ (hsnc _ (hnbl w)) (π ⁻¹ᵁ supportCompl I₀) ?_
  intro w' h g hg hrad
  change π.base w' ∉ I₀.support ↔ _
  have key : π.base w' ∉ I₀.support ↔ (1 : X.functionField) ∈ M₀.idealOfSheaf I₀ (M₀.stalkSubalgebra (π.base w')) :=
    ⟨fun hs => NormalizedBlowupModels.one_mem_idealOfSheaf_of_not_mem_support M₀ hs, fun h1 => notMemSupportOfOneMemIdeal k _ X M₀ I₀ _ h1⟩
  rw [key]
  exact SimpleNormalCrossingsStalks.one_mem_idealOfSheaf_iff_isUnitIn M₀ (modelPointIsLocal k) (modelPointDominatedUnique k) I₀ (h.map π.base.hom.continuous) M' h
    (hdom w) (hdom w') hg hrad

end Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
