import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogCoordinateHull
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToroidalWeightIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.WittVectorInstances
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces
universe u

theorem forallFrobeniusLiftBase_existsChartWithMonomialHull (k : Type u) [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVar : VarietyProperties k) (hM : ModelProperties k) (hN : NormalizedBlowupProperties k)
    (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal k) (hMo : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) (hFa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartFaceIdealIsPrime k)
    (hMin : EquivariantSlice.ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsMinimalMonomialExpansion k t) (hPer : EquivariantSlice.ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MinimalExpansionPersists k t) :
    EquivariantSlice.ForallFrobeniusLiftBase k fun _ t => EquivariantSlice.ExistsChartWithMonomialHullGenerators k t := by
  intro p _ κ _ _ red ee mt sb t ph hW0 hpu K _ _ _ j F hsc W V Jb hW hVW hgood hJ hcos R hR
  have hFp : F.p = p := by
    by_contra hne
    exact F.p_nonunit (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.isUnit_natCast_of_prime_ne hW0 F.p F.p_prime hne)
  have hpX : ∀ R ∈ F.X, (p : K) ∈ F.π R := fun R hR => hFp ▸ F.pπ R hR
  have hmv := hM.var hW
  have hWvar : IsNormalVariety W := hmv.1
  have hover : LiesOver W F.X := hmv.2.2.1.1
  have hπW : IsCoherentIdeal W (pullback F.X F.π) := hmv.2.2.2.1.1
  have hV : IsNormalVariety V := hVar.openVar K V W hWvar hVW ⟨R, hR⟩
  have hG : IsGoodOverBase F.X F.π V :=
    ⟨F.var, F.idl, hV, fun R₀ hR₀ => hover R₀ (hVW.1 hR₀), fun R₀ hR₀ => (hgood R₀ hR₀).1⟩
  have hpπ : ∀ R' ∈ W, (p : K) ∈ pullback F.X F.π R' := fun R' hR' => by
    obtain ⟨R1, hR1, hd⟩ := hover R' hR'
    exact Submodule.subset_span ⟨R1, hR1, hd, hpX R1 hR1⟩
  have htπ : ∀ R' ∈ W, ∀ i, algebraMap k K (t i) ∈ pullback F.X F.π R' := fun R' hR' i => by
    obtain ⟨R1, hR1, hd⟩ := hover R' hR'
    exact Submodule.subset_span ⟨R1, hR1, hd, hsc R1 hR1 i⟩
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hVW.2 R hR
  obtain ⟨SI, hSIfin, hSIA, -, hSI⟩ := hJ A₀ hA₀ hA₀V
  obtain ⟨Sπ, hSπfin, hSπA, -, hSπ⟩ := hπW A₀ hA₀ (hA₀V.trans hVW.1)
  by_cases h1 : (1 : K) ∈ pullback F.X F.π R
  · exact exists_finite_monomial_generators_of_one_mem_pullback hB F.var F.idl hcos hA₀ hRA₀ hA₀V hSIA hSI hSπ h1
  · obtain ⟨⟨C⟩, hprR⟩ := hgood R hR
    obtain ⟨s, hsA, hsU, α, ⟨T1, -⟩, hpr⟩ := hE p κ red ee mt sb t ph hW0 K (pullback F.X F.π) A₀ R Sπ hpu
      hA₀ hRA₀ hSπfin ⟨hSπA, hSπ⟩ (fun R' h => hpπ R' (hVW.1 (hA₀V h)))
      (fun R' h => htπ R' (hVW.1 (hA₀V h))) h1 hprR C
    obtain ⟨-, hspec1⟩ := hB.away_chart hA₀ hsA hsU.2.1
    have hRA1 : R ∈ spec (away A₀ s) := by
      rw [hspec1]
      exact ⟨hRA₀, hsU⟩
    exact exists_chart_monomialHullGenerators_of_logCoordinates hB hMo hFa (hMin p κ red ee mt sb t ph hW0 hpu) (hPer p κ red ee mt sb t ph hW0 hpu)
      hN hW0 hpu hpX hsc hG hA₀ hA₀V hR hSIfin hSIA hSI C hsA hsU T1 hpr hRA1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
