import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableRadicalClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

theorem existsGaussPointInClass {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hM : CommutativeAlgebra.ModelProperties vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk)
    (hStableIdealBasicProperties : GlobalPrincipalization.StableIdealBasicProperties vk) (hGam : BallFamilies.GaussPointProperties vk) (hSt : StrictlyStablePropertiesCoherentRadicalClosure vk) : ExistsGaussPointInClass vk := by
  intro A w hw
  have hmod : A.F.IsAdmissibleBlowup A.F.X := (hM.self A.F).1
  have hOX : IsOpenSubspace A.variety A.variety := ModelProperties.isOpenSubspace_self_of_isSeparatedVariety A.F.var
  have hwt : w ∈ A.F.tube A.F.X := hw.1
  obtain ⟨⟨η, hη, -⟩, hall⟩ := hExistsUniqueGaussPoint A.K A.j A.F A.F.X A.F.X A.c hmod hOX A.F.inv w hwt
  obtain ⟨hηt, hnorm, -⟩ := hall η hη
  refine ⟨η, hη, ⟨⟨hηt, hnorm.trans hw.2⟩, fun J hJ => ?_⟩, hηt.1, hηt.2.1, ?_⟩
  · exact (((hStableIdealBasicProperties A.K A.j A.F A.F.X A.F.X A.c hmod hOX A.F.inv).2.2.2 J hJ.1).mp hJ w hwt η hη).symm
  · exact (hSt A).2.2.2.2.2.2.1 η.R hηt.1 (hGam.inv A.c hmod hOX A.F.inv w hwt η hη).1
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
