import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
import Desingularization.SemistableReduction.LevelModels.StableIdeals.Strata.StratumCut
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.ChartPresentations.VerticalResolution.StabilityAndChainProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.StableClosureSnc.StratumGenericPoint
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings
open Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings
open Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.StableClosureSnc
universe u

variable {k : Type u} [Field k]

theorem uniformizer_mem_nonUnits (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) (A : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame k) {ξ : Subalgebra k A.K} (hξX : ξ ∈ A.space)
    (C : Desingularization.LogRegularModels.LogCoordinates ξ (A.F.π ξ)) (hsnc : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C) (i : Fin C.r) : A.ϖ ∈ Desingularization.LogRegularModels.nonUnits ξ := by
  classical
  have hπξ : A.F.π ξ ⊆ ξ := Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.subset_of_mem_space hV hI A A.F.idl hξX
  have hϖπ : A.ϖ ∈ A.F.π ξ := by
    rw [A.hπ]; exact Submodule.subset_span (Set.mem_singleton _)
  have hϖ : A.ϖ ∈ ξ := hπξ hϖπ
  obtain ⟨he, -, -, hN, hrad⟩ := hS.mem C (Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.isEssentiallyFiniteType_of_mem_space hV A hξX) hsnc
  have h1 : A.ϖ ∈ Desingularization.LogRegularModels.radical ξ (A.F.π ξ) := ⟨hϖ, 1, by rw [pow_one]; exact Submodule.subset_span hϖπ⟩
  rw [hrad] at h1
  obtain ⟨-, n, hn⟩ := h1
  have hprod : (∏ j, (C.e j : A.K)) ∈ Desingularization.LogRegularModels.nonUnits ξ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
    exact Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mul_mem_nonUnits (Subalgebra.prod_mem _ fun j _ => (he j).1) (he i)
  have hsub : Desingularization.LogRegularModels.spanIn ξ {∏ j, (C.e j : A.K)} ⊆ Desingularization.LogRegularModels.nonUnits ξ := by
    have hp := hprod
    rw [hN] at hp ⊢
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hp)
  exact ⟨hϖ, fun hu => (hsub hn).2 (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.isUnitIn_pow hu n)⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.StableClosureSnc.StratumGenericPoint

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings
universe u

def UniformizerUnitMulSncProductOfIsSemistableAt (kk : Type u) [Field kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (R : Subalgebra kk B.K), R ∈ B.space → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt B.ϖ R → ∀ C : Desingularization.LogRegularModels.LogCoordinates R (B.F.π R), Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C →
    Desingularization.LogRegularModels.IsUnitIn R (B.ϖ * (∏ i, (C.e i : B.K))⁻¹)

theorem stratumClosureCut_of_uniformizerUnitMulSncProduct (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (hSemistableStratumUniform : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UniformizerUnitMulSncProductOfIsSemistableAt kk) :
    Desingularization.SemistableReduction.LevelSubrings.StratumClosureCut kk := by
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hB := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties kk p 0 hE
  have hV := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.varietyProperties kk p 0 hE
  have hI := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties kk p 0 hE
  have hS := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties kk p 0 hE
  have hSt := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.strictStabilityProperties kk p 0 hE
  intro B φ N E ξ r hG hξ hr
  obtain ⟨hsst, hst⟩ := Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.isStrictlyStable_closureIdeal_of_isStratumGenericPoint hB hV hI hS hSt B hG.set.1 hξ hr
  obtain ⟨C2, β, hsnc2, hc2, hCr, -, -⟩ := Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.exists_isSncLogCoord_of_isStratumGenericPoint hB hV hI hS B hG.set.1 hξ
  obtain ⟨α, hα⟩ := Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.exists_cutWithBoundaryIdeals_of_isStratumGenericPoint hB hV hI hS B hG.set.1 hξ
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.StableClosureSnc.StratumGenericPoint.uniformizer_mem_nonUnits hV hI hS B hξ.1 C2 hsnc2 ⟨0, by omega⟩, hsst, hst,
    fun R hR hsR => Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.isMonomialIdeal_closureIdeal hB hV hI hS B hξ.1 C2 hsnc2 hc2 hR hsR, α, ?_⟩
  intro R hR hRξ h1 hdeep
  obtain ⟨C, b, h, hsnc, hcl, hEq⟩ := hα R hR hRξ h1 hdeep
  have h0 : Set.range (fun l : Fin 0 => C.y (b l)) = ∅ := Set.range_eq_empty _
  refine ⟨C, h, hsnc, ?_, hEq, hSemistableStratumUniform B R hR (hG.ss R hR h1) C hsnc⟩
  rw [hcl, h0, Set.union_empty]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
