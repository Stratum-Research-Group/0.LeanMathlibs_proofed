import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBoundAndGaussPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace GaussPointOpenSubspace
theorem isOpenSubspace_self {K : Type u} [Field K] [Algebra k K] {X : ModelSpace vk K} (hX : IsSeparatedVariety X) : IsOpenSubspace X X := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  refine ⟨le_rfl, fun R hR => ?_⟩
  rw [hXs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  refine ⟨A, hch A hA, hRA, ?_⟩
  rw [hXs]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
end GaussPointOpenSubspace

theorem RhoCharacterization.existsGaussPoint_of_existsUniqueGaussPoint (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hVarietyIsAdmissibleBlowup : ValuationSpaceFamilies.StableBlowupConditions.VarietyIsAdmissibleBlowup vk) : RhoCharacterization.ExistsGaussPoint vk := by
  intro A w hw
  have key := hExistsUniqueGaussPoint A.K A.j A.F A.variety A.variety A.c (hVarietyIsAdmissibleBlowup A.K A.j A.F) (GaussPointOpenSubspace.isOpenSubspace_self vk A.F.var) A.F.inv w hw
  exact key.1.exists

theorem RhoCharacterization.gaussPointMemTube_of_existsUniqueGaussPoint (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hVarietyIsAdmissibleBlowup : ValuationSpaceFamilies.StableBlowupConditions.VarietyIsAdmissibleBlowup vk) : RhoCharacterization.GaussPointMemTube vk := by
  intro A w u hw hu
  have key := hExistsUniqueGaussPoint A.K A.j A.F A.variety A.variety A.c (hVarietyIsAdmissibleBlowup A.K A.j A.F) (GaussPointOpenSubspace.isOpenSubspace_self vk A.F.var) A.F.inv w hw
  exact (key.2 u hu).1

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
