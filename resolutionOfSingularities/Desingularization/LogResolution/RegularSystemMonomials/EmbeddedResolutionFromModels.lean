import Desingularization.LogResolution.RegularSystemMonomials.RegularSystemsOfTransverseCuts
import Desingularization.LogResolution.RegularSystemMonomials.PreimagesUnderIsomorphicRestrictions
import Desingularization.LogResolution.RegularSystemMonomials.GenericPointStalks.GenericPointStalks
import Desingularization.LogResolution.RegularSystemMonomials.RegularQuotients.TransverseCutOfRegularQuotient
import Desingularization.SemistableReduction.RegularSncBlowups.RegularSncBlowupOfNormalizationIdeal
import Desingularization.LogResolution.RegularSystemMonomials.ModelsOverVarieties.ModelsOverVarieties
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.LocalRefinement.DimensionBounds.KrullDimensionOfProjectiveVarieties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.SingularLocusIdeals
universe u

theorem existsEmbeddedResolution_of_model (hG : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ), Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel k n) : Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.ExistsEmbeddedResolution.{u} := by
  intro k _ _ p _ _ Y f _ _ _ _ hreg I _
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  obtain ⟨n, hn⟩ :=
    Desingularization.SemistableReduction.LocalRefinement.DimensionBounds.exists_topologicalKrullDim_le f
  have hsub : Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I ⊆
      (I.support : Set Y) := by
    rintro _ ⟨x, -, rfl⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  by_cases hI : I = ⊥
  · subst hI
    have hsing : Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus
        (⊥ : Y.IdealSheafData) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨x, hx, rfl⟩
      apply hx
      have : IsIso (Scheme.Hom.stalkMap (⊥ : Y.IdealSheafData).subschemeι x) :=
        Desingularization.SemistableReduction.RegularSncBlowups.ComponentsOfReduced.isIso_stalkMap_subschemeι_of_subset_support
          (⊥ : Y.IdealSheafData) ⊤ (by simp) x trivial
      have := hreg ((⊥ : Y.IdealSheafData).subschemeι x)
      exact IsRegularLocalRing.of_ringEquiv
        (asIso (Scheme.Hom.stalkMap (⊥ : Y.IdealSheafData).subschemeι x)).commRingCatIsoToRingEquiv
    have htop : ((⊤ : Y.IdealSheafData).support : Set Y) = ∅ := by
      simp [Scheme.IdealSheafData.support_top]
    obtain ⟨a, W, π, hbl, ha, hW, hWreg, hprop, hiso, hst⟩ :=
      Desingularization.LogResolution.RegularSystemMonomials.ModelsOverVarieties.exists_blowup_of_embeddedResolutionOfModel
        k n (hG k p n) Y f hn hreg ⊤ (by rw [← SetLike.mem_coe, htop]; exact Set.notMem_empty _)
        (h := 0) Fin.elim0 ∅ (fun y => by simp) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
        (fun _ i => i.elim0) (fun i => i.elim0)
    refine ⟨a, W, π, Desingularization.SemistableReduction.RegularSncBlowups.supportCompl ⊤, hbl, ?_, hW, hWreg,
      hprop, ?_, hiso, ?_⟩
    · intro y hy
      have := ha hy
      rw [htop] at this
      exact absurd this (Set.notMem_empty y)
    · intro y
      rw [hsing]
      change y ∈ ((⊤ : Y.IdealSheafData).support : Set Y)ᶜ ↔ _
      rw [htop]
      simp
    · intro w
      obtain ⟨m, z, S, _S', hspan, hdim, _hdisj, hU, _hT⟩ := hst w
      refine ⟨m, z, S, ∅, hspan, hdim, Finset.disjoint_empty_right S, hU, ?_⟩
      intro _ w' _
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
      rw [hsing, Scheme.IdealSheafData.support_bot]
      simp
  · obtain ⟨h, η, ISg, hT, hηinj, hISg, hηS, hηgen, htwo, hq⟩ :=
      Desingularization.LogResolution.RegularSystemMonomials.exists_generic_points_of_reduced_ideal
        k Y f hreg I hI
    have hgen : genericPoint Y ∉ ISg.support := by
      intro hmem
      obtain ⟨i, hi⟩ := (hT _).1 (hsub ((hISg _).1 hmem))
      exact hηgen i (hi.antisymm (genericPoint_specializes _)).eq
    obtain ⟨a, W, π, hbl, ha, hW, hWreg, hprop, hiso, hst⟩ :=
      Desingularization.LogResolution.RegularSystemMonomials.ModelsOverVarieties.exists_blowup_of_embeddedResolutionOfModel
        k n (hG k p n) Y f hn hreg ISg hgen η (I.support : Set Y) hT hηinj
        (fun i hi => hηS i ((hISg _).1 hi)) hηgen
        (fun y i j hij hi hj => (hISg y).2 (htwo y i j hij hi hj))
        (fun i y hy hyS => hq i y hy (fun hs => hyS ((hISg y).2 hs)))
    have hset : (I.support : Set Y) ∩
        (Desingularization.SemistableReduction.RegularSncBlowups.supportCompl ISg : Set Y) =
        (I.support : Set Y) \ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I := by
      ext y
      change y ∈ (I.support : Set Y) ∧ y ∉ (ISg.support : Set Y) ↔ _
      simp only [SetLike.mem_coe, hISg y, Set.mem_sdiff]
    refine ⟨a, W, π, Desingularization.SemistableReduction.RegularSncBlowups.supportCompl ISg, hbl, ?_, hW, hWreg,
      hprop, ?_, hiso, ?_⟩
    · intro y hy
      exact (hISg y).1 (ha hy)
    · intro y
      change y ∉ (ISg.support : Set Y) ↔ _
      simp only [SetLike.mem_coe, hISg y]
    · intro w
      obtain ⟨m, z, S, S', hspan, hdim, hdisj, hU, hTT⟩ := hst w
      refine ⟨m, z, S, S', hspan, hdim, hdisj, hU, ?_⟩
      rw [← hset]
      exact hTT

end Desingularization.LogResolution.RegularSystemMonomials
