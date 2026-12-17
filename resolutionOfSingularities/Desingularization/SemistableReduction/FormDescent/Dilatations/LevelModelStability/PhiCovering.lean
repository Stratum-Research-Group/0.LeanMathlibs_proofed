import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ExceptionalIdealCover
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PhiPrincipalCharts
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GeneratedOnChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RadicalsOfSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
open Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem phiCovers_of_varietyProperties [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hB : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation)
    (hN : NormalizedBlowupAtEveryLevel g) : ExistsPhiPrincipalChartCover g := by
  intro X D hD hX
  have hB' := hB X.L.toDiscreteSubfieldOver
  have hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (levelModel X.A X.L X.𝔰) := ((hN X.L).var hX.set.ok.var hX.set.mod.idl).1
  let ι := {R : Subalgebra X.L.valuation.integer X.L.FormField // R ∈ X.Y ∧ R ≤ X.ξ}
  have hex : ∀ i : ι, ∃ O : Subalgebra X.L.valuation.integer X.L.FormField, ∃ f : X.L.FormField,
      IsPhiPrincipalChart X O f ∧ i.1 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O := by
    intro i
    obtain ⟨A, hA, hRA, hAY⟩ := hX.set.op.2 i.1 i.2.1
    obtain ⟨b, hbA, hbU, t, htA, ht⟩ :=
      exists_unit_span_singleton_of_principal hB' hX.set.phiI hA hAY hRA (hX.set.phiP i.1 i.2.1)
    obtain ⟨hc, hsp⟩ := hB'.away_chart hA hbA hbU.2.1
    have hmem : i.1 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A b) := by
      rw [hsp]
      exact ⟨hRA, hbU⟩
    refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A b, t, ⟨hc, ?_, ?_, Algebra.subset_adjoin (Or.inl htA), ?_⟩, hmem⟩
    · intro R' hR'
      rw [hsp] at hR'
      exact hAY hR'.1
    · exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hmem).trans i.2.2
    · intro R' hR'
      rw [hsp] at hR'
      exact ht R' hR'.1 hR'.2
  choose Cof tof hPC hmemC using hex
  obtain ⟨s, hsf, hs⟩ := (hV X.L.toDiscreteSubfieldOver).subcover (U := fun i : ι => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Cof i)) hW
    (fun i => ⟨fun R hR => hX.set.op.1 ((hPC i).sub hR), fun R hR => ⟨Cof i, (hPC i).ch, hR, le_rfl⟩⟩)
  let l := hsf.toFinset.toList
  refine ⟨l.length, fun k => Cof (l.get k), fun k => tof (l.get k), fun k => hPC _, fun R hR hRξ => ?_⟩
  have h1 : R ∈ ⋃ i : ι, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Cof i) := Set.mem_iUnion.2 ⟨⟨R, hR, hRξ⟩, hmemC _⟩
  rw [hs] at h1
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h1
  obtain ⟨his, hRi⟩ := Set.mem_iUnion.1 hi
  have hil : i ∈ l := Finset.mem_toList.2 (hsf.mem_toFinset.2 his)
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hil
  exact ⟨k, by simp only [hk]; exact hRi⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
