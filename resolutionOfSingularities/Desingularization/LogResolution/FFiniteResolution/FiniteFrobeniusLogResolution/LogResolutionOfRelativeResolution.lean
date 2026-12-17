import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.SimpleNormalCrossingsIsoInvariance
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalNormalCrossingsDivisor
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.ToricResolutionTwoBlowups
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.RegularBlowupOfNormalization
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.NormalizedBlowupIdeals
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelContainingSncPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupChartPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.Conductor
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IntegralClosurePowers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealSheafOnAffine
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealOfPushforward
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.AffineCoverCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RelativeResolutionInitialFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.TopologicalKrullDimBound
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.FiniteFrobeniusLogResolution
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFiniteEquivalences
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

open Desingularization.LogResolution.LocallyPrincipalBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

universe u

theorem logResolutionOfFiniteFrobenius_of_relRes (hE : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ), Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE k n) : Desingularization.LogResolution.FFiniteRings.LogResolutionFiniteFrobenius.FiniteFrobenius.LogResolutionOfFiniteFrobenius.{u} := by
  intro k _ p _ _ hk X f _ _ _ _ D hD hDne
  have : Desingularization.LogResolution.FFiniteCharPos k := Desingularization.LogResolution.FFiniteRings.FFiniteFrobeniusFinite.fFiniteCharPos_of_isFFinite k p hk
  obtain ⟨n, hn⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.TopologicalKrullDimension.exists_topologicalKrullDim_le_of_quasiCompact f
  let _ : Algebra k X.functionField := (InitialFrames.baseFieldToFunctionField f).toAlgebra
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let M₀ := InitialFrames.modelOfStructureMorphism f
  let R : X.Opens := ⟨{x | IsRegularLocalRing (X.presheaf.stalk x)},
    isOpenRegularLocus_of_dimensionFormula k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.dimensionFormula k) _ X M₀⟩
  let U : X.Opens := ⟨Dᶜ ∩ (R : Set X), hD.isOpen_compl.inter R.isOpen⟩
  have hU : ∀ x : X, x ∈ U ↔ x ∉ D ∧ IsRegularLocalRing (X.presheaf.stalk x) := fun x => Iff.rfl
  let Z : Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  let I₀ : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hmem : ∀ x, x ∈ I₀.support ↔ x ∉ U := fun x => by
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl
  have hI₀ : ∀ x, x ∈ I₀.support ↔ x ∈ D ∨ ¬ IsRegularLocalRing (X.presheaf.stalk x) := fun x => by
    rw [hmem, hU]; tauto
  have hnr : ∀ x, ¬ IsRegularLocalRing (X.presheaf.stalk x) → x ∈ I₀.support :=
    fun x hx => (hI₀ x).2 (Or.inr hx)
  have hgen : genericPoint X ∉ I₀.support := by
    rw [hmem, not_not, hU]
    refine ⟨fun h => hDne ?_, by show IsRegularLocalRing X.functionField; infer_instance⟩
    ext z
    simp only [Set.mem_univ, iff_true]
    exact ((genericPoint_spec X).specializes (Set.mem_univ z)).mem_closed hD h
  have hrad : I₀ = Scheme.IdealSheafData.vanishingIdeal I₀.support := by
    show Scheme.IdealSheafData.vanishingIdeal Z = Scheme.IdealSheafData.vanishingIdeal
      (Scheme.IdealSheafData.vanishingIdeal Z).support
    congr 1
  have hSK := existsTwoBlowupsRegularSncContainingSncPoints_of_toricResolution k n (existsLogRegularModelContainingSncPoints_of_hasRelativeResolution k p n (hE k p)) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupIsVariety k)
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.globalToricResolution k) (isRegularLocalRingOfSnc_of_sncIffRegularMonomialBoundary k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartProperties.sncIffRegularMonomialBoundary k))
  obtain ⟨J, hV, hJ, hreg, hsnc, hPr, hone, hkeep⟩ :=
    existsRegularSncBlowupOfNormalization_of_twoBlowups k n hSK X.functionField X M₀ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizationFinite k) I₀ (InitialFrames.trdeg_functionField_le_of_topologicalKrullDim_le f n hn) hnr hgen
  let Gm : Set X := {x | StrictLogResolution.IsSimpleNormalCrossingsAt X D x}
  have hGm : ∀ x ∈ Gm, IsRegularLocalRing (X.presheaf.stalk x) ∧ IsPrincipalAt (M₀.idealOfSheaf I₀) (M₀.stalkSubalgebra x) ∧
      M₀.stalkSubalgebra x ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizationFinite k)).space J := by
    intro x hx
    obtain ⟨hr, hp, hs⟩ := isRegular_principal_snc_of_isSimpleNormalCrossingsAt M₀ D I₀ hI₀ hrad x hx
    exact ⟨hr, hp, hkeep x hr hp hs⟩
  obtain ⟨a, W, hW, M', π, hbl, hsupp, -, hnbl, hdom, hregW, hprop, -, hisoG, hGsub⟩ :=
    exists_regular_blowup_into_normalizedBlowup k (NormalizedBlowupResolution.blowupChartPointIsNormalizedBlowupChartPoint k) (NormalizedBlowupResolution.conductorContainsPow k) (NormalizedBlowupResolution.blowupChartOfLocalRingDescendsToAffine k) (NormalizedBlowupResolution.powMulIntegralClosurePowEqSpanAt k)
      (NormalizedBlowupResolution.idealOfPushforwardEqSpanOnAffine_of_sectionsSpan k (NormalizedBlowupResolution.idealOfSheafEqSpanSectionsOnAffine k)) (NormalizedBlowupResolution.idealOfSheafEqSpanSectionsOnAffine k) M₀ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizationFinite k) I₀ hnr hgen J hV hJ
      hreg hPr hone Gm hGm
  have hVn : IsNormalSeparatedVariety (normalizedBlowup (NormalizationModels.normalizationModel M₀ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizationFinite k)).space J) :=
    ((Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k).var hV hJ).1
  have hsncW : Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (π ⁻¹ᵁ U) := by
    intro w
    obtain ⟨A, hA, hRA, -⟩ := ValuationCenters.exists_isAffineChart_mem_spec hVn (hnbl w)
    refine SimpleNormalCrossingsStalks.exists_regularParameters_of_isSimpleNormalCrossingsAt (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartProperties.sncIffRegularMonomialBoundary k) M' w _ ⟨A, hA, hRA⟩ (hsnc _ (hnbl w)) (π ⁻¹ᵁ U) ?_
    intro w' h g hg hrad'
    change π.base w' ∈ U ↔ _
    have key : π.base w' ∈ U ↔ (1 : X.functionField) ∈ M₀.idealOfSheaf I₀ (M₀.stalkSubalgebra (π.base w')) :=
      ⟨fun hu => NormalizedBlowupModels.one_mem_idealOfSheaf_of_not_mem_support M₀ (fun hs => (hmem _).1 hs hu),
        fun h1 => by_contra fun hn => notMemSupportOfOneMemIdeal k _ X M₀ I₀ _ h1 ((hmem _).2 hn)⟩
    rw [key]
    exact SimpleNormalCrossingsStalks.one_mem_idealOfSheaf_iff_isUnitIn M₀ (modelPointIsLocal k) (modelPointDominatedUnique k) I₀ (h.map π.base.hom.continuous) M' h
      (hdom w) (hdom w') hg hrad'
  have : IsIso (π ∣_ effectiveCartierLocus a) := hisoG
  refine ⟨a, W, π, U, effectiveCartierLocus a, hbl, fun x hx => (hI₀ x).1 (hsupp hx), hW, hregW, hprop, hU, hsncW,
    fun x => ⟨fun hx => isSimpleNormalCrossingsAt_of_isIso_restrict π D U (effectiveCartierLocus a) hU hsncW x hx, fun hx => hGsub hx⟩, hisoG⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
