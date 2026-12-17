import Desingularization.FunctorialResolution.NormalizedBlowupCharts.SmoothOff
import Desingularization.FunctorialResolution.SetupOverBase.TowerConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Functorial Desingularization.FunctorialResolution

universe u

namespace Desingularization.FunctorialResolution

theorem finiteType_global_sections {k : Type u} [Field k] (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] :
    @Algebra.FiniteType k Γ(W.scheme, ⊤) _ _ (globalSectionsAlgebra W) := by
  have hf : LocallyOfFiniteType W.structureMap := W.5
  have h₁ : W.structureMap.appTop.hom.FiniteType :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) W.structureMap hf
  have hs : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := fun x =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x, by simp⟩
  have h₂ : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ hs
  exact h₁.comp h₂

theorem normalized_blowup_smooth_off_singular_ideal : Desingularization.FunctorialResolution.SetupOverBase.TowerNormalizedBlowupSmoothOff.{u} := by
  unfold Desingularization.FunctorialResolution.SetupOverBase.TowerNormalizedBlowupSmoothOff
  intro k _ _ p _ _ j R W hW 𝔞 h𝔞
  letI := globalSectionsAlgebra W
  haveI := finiteType_global_sections W
  exact NormalizedBlowupCharts.normalizedBlowup_smooth_off R W 𝔞 h𝔞

theorem exists_nonZeroDivisors_in_tower_ideals : Desingularization.FunctorialResolution.SetupOverBase.TowerIdealsHaveNonZeroDivisors.{u} := by
  unfold Desingularization.FunctorialResolution.SetupOverBase.TowerIdealsHaveNonZeroDivisors
  intro k _ _ p _ _ j R W hW 𝔞 h𝔞
  exact ⟨NormalizedBlowupCharts.exists_nonZeroDivisor_mem_ideal R W 𝔞 h𝔞,
    NormalizedBlowupCharts.exists_nonZeroDivisor_mem_singularIdeal R W 𝔞 h𝔞⟩

theorem good_setup_smooth_off_and_nonZeroDivisors : Desingularization.FunctorialResolution.TowerSetupHypotheses.{u} := by
  unfold Desingularization.FunctorialResolution.TowerSetupHypotheses
  intro k _ _ p _ _ j R W w G
  exact ⟨normalized_blowup_smooth_off_singular_ideal k p j R W G.1 G.towerIdeal G.4,
    exists_nonZeroDivisors_in_tower_ideals k p j R W G.1 G.towerIdeal G.4⟩

end Desingularization.FunctorialResolution
