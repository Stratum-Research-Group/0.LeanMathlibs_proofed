import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadOutAtLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DefinedOverMonotone
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem eventuallySpreadingOutExists_of_spreadOutExistsAtLevel (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SpreadOutExistsAtLevel.{u}) : Desingularization.SemistableReduction.LevelSubrings.EventuallySpreadingOutExists.{u} := by
  classical
  intro kk _ _ g K _ _ X hX ⟨L₀⟩
  obtain ⟨⟨s, hfin, _, hch, hcov⟩, _⟩ := id hX
  have key : ∀ t : Finset (Subalgebra g.vE.integer K), (∀ A ∈ t, A.FG) →
      ∃ L₁ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, ∀ A ∈ t, Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L₁ A := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨L₀, fun A hA => absurd hA (Finset.notMem_empty A)⟩
    | insert a t _ ih =>
      intro hfg
      obtain ⟨L₁, h1⟩ := ih fun A hA => hfg A (Finset.mem_insert_of_mem hA)
      obtain ⟨L, hL, hLa, -⟩ :=
        Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₁ a (hfg a (Finset.mem_insert_self a t)) 0
      refine ⟨L, fun A hA => ?_⟩
      rcases Finset.mem_insert.1 hA with rfl | hA
      · exact hLa
      · exact (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K L₁ L hL).1 A (h1 A hA)
  obtain ⟨L₁, h1⟩ := key hfin.toFinset fun A hA => (hch A (hfin.mem_toFinset.1 hA)).1
  exact ⟨L₁, fun L hL => h kk g K L X hX
    ⟨s, hfin, fun A hA => ⟨hch A hA,
      (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K L₁ L hL).1 A (h1 A (hfin.mem_toFinset.2 hA))⟩, hcov⟩⟩

theorem eventuallySpreadingOutExists : Desingularization.SemistableReduction.LevelSubrings.EventuallySpreadingOutExists.{u} := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallySpreadingOutExists_of_spreadOutExistsAtLevel Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spreadOutExistsAtLevel

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
