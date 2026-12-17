import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupChains
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem blowupOfBlowupIsStableBlowup_of_modelProperties (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hId : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hN : NormalizedBlowupProperties vk) (hN2 : NormalizedBlowupUniversalProperty vk)
    (hCG : ExtendByClosureProperties vk) (hBC : NormalizedBlowupCompEq vk) (hM : ModelProperties vk) (hS : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BlowupOfBlowupIsStableBlowup vk := by
  intro K _ _ j F c J c' J' hc hF2 hc'
  have hX := F.var
  have hJ : IsCoherentIdealSheaf F.X J := hc.1.1
  have hW := (hN.var hX hJ).1
  have hJ' : IsCoherentIdealSheaf (normalizedBlowup F.X J) J' := hc'.1.1
  obtain ⟨d₀, hd⟩ := hBC hX hJ hJ'
  obtain ⟨hpull, hnbl⟩ := hd (d₀ + 1) (Nat.le_succ d₀)
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup F.X J) (idealMul (idealPow (pullback F.X J) (d₀ + 1)) J'), d₀ + 1, ⟨?_, ?_⟩, hnbl, hpull⟩
  · have hmod : F.IsAdmissibleBlowup (normalizedBlowup F.X J) := hM.isModel_normalizedBlowup (hM.self F).1 hc.1
    have hopen : IsOpenSubspace (normalizedBlowup F.X J) (normalizedBlowup F.X J) := ⟨subset_rfl, fun R hR => by
      obtain ⟨A, hA, hRA, hsub⟩ := hV.pt hW hR
      exact ⟨A, hA, hRA, hsub⟩⟩
    have hq1 : F.IsAdmissibleIdeal (normalizedBlowup F.X J) (pullback F.X J) := hM.pullbackIdealQuasiCoherent K j F _ _ _ hmod hopen hc.1
    have hq2 := (hM.qops hmod hopen hq1 hc'.1).2.2.1 (d₀ + 1)
    have hq3 := (hM.qops hmod hopen hq2 hc'.1).1
    obtain ⟨h1, -, h3, h4⟩ := hCG hX hW hq3.1
    exact ⟨h1, h4 F.G F.inv (hM.var hmod).2.1 hq3.2.1, fun R hR => by
      rw [hId.pull_self hX F.idl hR]; exact h3 F.π F.idl hq3.2.2 R hR⟩
  · exact stabilizesIdeal_of_normalizedBlowup_chain hB hV hId hIc hN hN2 hS c c' d₀ hJ hc.2 hF2 hc'.2 hpull

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
