import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartWithMonomialHull
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrameOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorsorBlowupDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.WeightIdealMonomialOfToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorsorBlowupLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.MinimalExpansionMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.MonomialNormDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorsorMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.MonomialHull
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TubeLifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorCover
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrobeniusLiftBaseDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
universe u
variable (k : Type u) [CommRing k] [IsLocalRing k]

structure ToricChartAssumptions : Prop where
  ex : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal k
  base : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange k
  good : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular k
  mono : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k
  face : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartFaceIdealIsPrime k
  gauss : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartGaussNormSupermultiplicative k
  minExp : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsMinimalMonomialExpansion k t
  persist : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MinimalExpansionPersists k t
  monoExp : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPersistentMinimalExpansion k t
  torsion_good : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorIsLogRegular k t

theorem existsChartWithMonomialHullGenerators_of_finiteNormalization (hFN : FiniteNormalization k) (hT : ToricChartAssumptions k) : ForallFrobeniusLiftBase k fun _ t => ExistsChartWithMonomialHullGenerators k t :=
  fun p _ κ _ _ red ee mt sb t ph hW0 hpu =>
    forallFrobeniusLiftBase_existsChartWithMonomialHull k (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hW0) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hW0) (BlowupFoundationsOfFrobeniusLift.modelProperties k hW0 hFN) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hW0 hFN)
      hT.ex hT.mono hT.face hT.minExp hT.persist p κ red ee mt sb t ph hW0 hpu

theorem monomialNormDescendsFromSliceTorsor_of_finiteNormalization (hFN : FiniteNormalization k) (hT : ToricChartAssumptions k) : ForallFrobeniusLiftBase k fun _ t => MonomialNormDescendsFromSliceTorsor k t :=
  fun p _ κ _ _ red ee mt sb t ph hW0 hpu => by
  have := hW0.charZero
  have := hW0.isNoetherianRing_of_frobeniusLiftBase
  have := hW0.isDomain
  have hb := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hW0
  have hTT := radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty k hb (BlowupFoundationsOfFrobeniusLift.krullDomainProperty k hW0)
  exact TorsorMonomialNormDescent.monomialNormDescendsFromSliceTorsor_of_factorization k t hb (BlowupFoundationsOfFrobeniusLift.varietyProperties k hW0) (BlowupFoundationsOfFrobeniusLift.modelProperties k hW0 hFN) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hW0) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hW0)
    (BlowupFoundationsOfFrobeniusLift.gradingProperties k hW0) (BlowupFoundationsOfFrobeniusLift.normalizationInvariant k hW0 hFN) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hW0 hFN)
    (RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties hb (BlowupFoundationsOfFrobeniusLift.gradingProperties k hW0)) hTT
    (hT.torsion_good p κ red ee mt sb t ph hW0 hpu) (BlowupFoundationsOfFrobeniusLift.blowupBlowupEqBlowupMul_of_frobeniusLiftBase k hW0 hFN)
    (TorsorMonomialNormDescent.pushforwardProductIdealMonomial_of_minimalExpansion k t hb (BlowupFoundationsOfFrobeniusLift.varietyProperties k hW0) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hW0) (hT.monoExp p κ red ee mt sb t ph hW0 hpu))
    (BlowupFoundationsOfFrobeniusLift.extensionByClosure k hW0) (BlowupFoundationsOfFrobeniusLift.existsPosNormOfCenter k hW0 hFN)
    (TorsorMonomialFactorization.existsMonomialHull_of_existsChartWithMonomialHullGenerators k hb (BlowupFoundationsOfFrobeniusLift.varietyProperties k hW0) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hW0) (BlowupFoundationsOfFrobeniusLift.modelProperties k hW0 hFN) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hW0) hT.ex hT.mono
      hT.gauss (existsChartWithMonomialHullGenerators_of_finiteNormalization k hFN hT) p κ red ee mt sb t ph hW0 hpu)
    (TorsorMonomialFactorization.torsorMonomialFactorization_of_toricChartIsLogRegular k hb hTT hT.ex hT.good hT.base p κ red ee mt sb t ph hW0 hpu)

theorem sliceTorsorBlowupDescends_of_modelsDescend (hFN : FiniteNormalization k) (hT : ToricChartAssumptions k) (hD1 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ModelsDescendToTorusQuotient k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorBlowupDescendsToLogBlowup k :=
  fun p₀ _ κ₀ _ _ red₀ ee₀ mt₀ sb₀ t₀ ph₀ h₀ hpu₀ =>
  torsorBlowupDescendsToLogBlowup_of_weightIdealMonomial k (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k h₀) (BlowupFoundationsOfFrobeniusLift.gradingProperties k h₀) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k h₀) (BlowupFoundationsOfFrobeniusLift.varietyProperties k h₀) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k h₀ hFN) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus k h₀ hFN)
    (BlowupFoundationsOfFrobeniusLift.integralClosureProperties k h₀) (BlowupFoundationsOfFrobeniusLift.integralClosureInvariant k h₀ hFN) (BlowupFoundationsOfFrobeniusLift.iteratedBlowupIsBlowup_of_frobeniusLiftBase k h₀ hFN) hD1 (BlowupFoundationsOfFrobeniusLift.eqIntegralClosureOfEqIdealNorm k h₀ hFN)
    (fun p _ κ _ _ red ee mt sb t ph hW0 hpu =>
      IntegralClosureMonomialIdeal.integralClosureMonomialIdealIsMonomial_of_expansion k t (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k h₀) (BlowupFoundationsOfFrobeniusLift.varietyProperties k h₀) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k h₀) (BlowupFoundationsOfFrobeniusLift.integralClosureProperties k h₀) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k h₀ hFN)
        (hT.monoExp p κ red ee mt sb t ph hW0 hpu))
    (WeightIdealMonomiality.weightIdealMonomialOnTorsorBlowup_of_localToricForm k (BlowupFoundationsOfFrobeniusLift.varietyProperties k h₀) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k h₀) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k h₀ hFN)
      (LocalToricForm.torsorBlowupHasLocalToricForm_of_toricChart k (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k h₀ hFN) hT.ex hT.base hT.good hT.mono)
      (LocalToricForm.monomialEqUnitMulHomogeneous_of_minimalExpansion k (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k h₀ hFN) hT.minExp hT.persist))
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.TorsorBlowupLifting.tubeLiftsToTorsor k (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k h₀) (BlowupFoundationsOfFrobeniusLift.varietyProperties k h₀) (BlowupFoundationsOfFrobeniusLift.modelProperties k h₀ hFN) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties k h₀)
      (RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k h₀) (BlowupFoundationsOfFrobeniusLift.gradingProperties k h₀)))
    (monomialNormDescendsFromSliceTorsor_of_finiteNormalization k hFN hT) p₀ κ₀ red₀ ee₀ mt₀ sb₀ t₀ ph₀ h₀ hpu₀

theorem torsorBlowupDescendsToLogBlowup_of_slice (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorBlowupDescendsToLogBlowup k) : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorBlowupDescendsToLogBlowup k t := by
  intro p _ κ _ _ red ee mt sb t ph hW0 hpu K K' _ _ _ _ _ _ _ _ j F hsc hpr W Vt Nn Dd r T F' Vp mp hW hVt hne
    hinv hsnc hr htors hisT h1 h2 h3 h4 h5 h6
  have hFp : F.p = p := by
    by_contra hne'
    exact F.p_nonunit (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.isUnit_natCast_of_prime_ne hW0 F.p F.p_prime hne')
  exact h p κ red ee mt sb t ph hW0 hpu K K' j ⟨F, hFp, hsc, hpr⟩ W Vt Nn Dd r T F' Vp mp hW hVt hne hinv
    (fun R hR => ⟨⟨(hsnc R hR).1.choose⟩, (hsnc R hR).2⟩) hr htors hisT h1 h2 h3 h4 h5 h6

theorem torsorBlowupDescendsToLogBlowup_of_modelsDescend (hFN : FiniteNormalization k) (hT : ToricChartAssumptions k) (hD1 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ModelsDescendToTorusQuotient k) :
    ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorBlowupDescendsToLogBlowup k t :=
  torsorBlowupDescendsToLogBlowup_of_slice k (sliceTorsorBlowupDescends_of_modelsDescend k hFN hT hD1)

theorem torsorBlowupDescendsToLogBlowup_of_finiteNormalization (hFN : FiniteNormalization k) (hT : ToricChartAssumptions k) : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorBlowupDescendsToLogBlowup k t :=
  fun p _ κ _ _ red ee mt sb t ph hW0 hpu =>
    torsorBlowupDescendsToLogBlowup_of_modelsDescend k hFN hT (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.baseDescent_of_frobeniusLiftBase k hW0 hFN) p κ red ee mt sb t ph hW0 hpu

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
