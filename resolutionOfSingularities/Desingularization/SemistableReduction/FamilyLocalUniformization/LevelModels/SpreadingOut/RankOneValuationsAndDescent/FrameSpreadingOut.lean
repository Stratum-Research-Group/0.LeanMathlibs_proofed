import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TorusInvariantSpreadingOut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem eventuallyFrameSpreadsOut_of_eventuallyGoodAtHorizontalPoints (hH : Desingularization.SemistableReduction.LevelSubrings.EventuallyGoodAtHorizontalPoints.{u}) : Desingularization.SemistableReduction.LevelSubrings.EventuallyFrameSpreadsOut.{u} := by
  classical
  intro kk _ _ g K _ _ j F hπ hne
  obtain ⟨L₀⟩ := hne
  obtain ⟨s, hfin, hs, hcov⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.varietyProperties_valuation g).inv_cover F.var F.inv
  have hgen : ∀ A : Subalgebra g.vE.integer K, ∃ T : Finset K, A ∈ s →
      ((∀ f ∈ T, ∃ l, f ∈ F.G.pc l) ∧ A = Algebra.adjoin g.vE.integer (T : Set K)) := by
    intro A
    by_cases hA : A ∈ s
    · obtain ⟨T, hTf, hTh, hTA⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_grading g).gens (hs A hA).2 (hs A hA).1.1
      exact ⟨hTf.toFinset, fun _ => ⟨fun f hf => hTh f (hTf.mem_toFinset.1 hf), by rw [hTf.coe_toFinset]; exact hTA⟩⟩
    · exact ⟨∅, fun h => absurd h hA⟩
  choose T hT using hgen
  obtain ⟨L₁, _, hL₁⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ (hfin.toFinset.biUnion T)
  obtain ⟨L₂, hL₂⟩ := hH kk g K j F hπ ⟨L₀⟩
  obtain ⟨L₃, h13, h23⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).1 L₁ L₂
  refine ⟨L₃, fun L hL => ?_⟩
  have h1L : L₁ ≤ L := le_trans h13 hL
  have hpre : ∀ x : K, ∃ y : L.formField, x ∈ hfin.toFinset.biUnion T → L.incl y = x := by
    intro x
    by_cases hx : x ∈ hfin.toFinset.biUnion T
    · obtain ⟨y₁, hy₁⟩ := hL₁ x hx
      have h2 : x ∈ L.incl.fieldRange := h1L.2 (RingHom.mem_fieldRange.2 ⟨y₁, hy₁⟩)
      obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 h2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose pre hpre using hpre
  have hmem : ∀ A ∈ s, ∀ x ∈ T A, L.incl (pre x) = x := fun A hA x hx =>
    hpre x (Finset.mem_biUnion.2 ⟨A, hfin.mem_toFinset.2 hA, hx⟩)
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_spreadingOut_torusInvariantPair_of_isLogRegular F L s hfin (fun A hA => (hs A hA).1) hcov (fun A => (T A).image pre) ?_ ?_ (hL₂ L (le_trans h23 hL))
  · intro A hA
    have : L.incl '' (((T A).image pre : Finset L.formField) : Set L.formField) = (T A : Set K) := by
      rw [Finset.coe_image, Set.image_image]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        show L.incl (pre y) ∈ _
        rw [hmem A hA y hy]; exact hy
      · intro hx
        exact ⟨x, hx, hmem A hA x hx⟩
    rw [this]
    exact (hT A hA).2
  · intro A hA x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [hmem A hA y hy]
    exact (hT A hA).1 y hy

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
