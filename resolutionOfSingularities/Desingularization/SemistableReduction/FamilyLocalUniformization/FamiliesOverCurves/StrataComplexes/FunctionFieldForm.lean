import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.SimultaneousSemistableReductionDefs
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DefinedOverMonotone
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def changeLevelOfEqField (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (L' : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (h : L.E = L'.E) : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K where
  toDiscretelyValuedSubfield := L'
  formField := L.formField
  instFieldFormField := L.instFieldFormField
  instAlgebraFormField := L.instAlgebraFormField
  incl := L.incl
  compat := L.compat
  base := fun x hx => L.base x (h ▸ hx)
  fg := L.fg
  ld := fun n f c hs hc => by
    obtain ⟨e, he, he0, hes⟩ := L.ld n f c hs hc
    exact ⟨e, fun i => h ▸ he i, he0, hes⟩
  gen := L.gen

theorem le_changeLevelOfEqField (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (L' : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (h : L.E = L'.E) : L ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.changeLevelOfEqField L L' h :=
  ⟨h.le, le_rfl⟩

theorem exists_le_functionFieldForm_of_subfield_le (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (L' : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (h : L.E ≤ L'.E) : ∃ L'' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L''.toDiscretelyValuedSubfield = L' ∧ L ≤ L'' := by
  obtain ⟨M, hM, hLM⟩ := L.exists_le_subfield_eq L' h
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.changeLevelOfEqField M L' hM, rfl, le_trans hLM (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.le_changeLevelOfEqField M L' hM)⟩

theorem range_embedding_subset_of_le {L L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (h : L ≤ L') : Set.range L.incl ⊆ Set.range L'.incl := by
  rintro _ ⟨y, rfl⟩
  exact RingHom.mem_fieldRange.1 (h.2 (RingHom.mem_fieldRange.2 ⟨y, rfl⟩))

theorem spaceIsOfLevel_mono {L L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (h : L ≤ L') {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hV : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L V) : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L' V := by
  obtain ⟨s, hs, hA, hc⟩ := hV
  exact ⟨s, hs, fun A hAs => ⟨(hA A hAs).1, (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K L L' h).1 A (hA A hAs).2⟩, hc⟩

theorem hasLogCoordinatesAtLevel_mono {L L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (h : L ≤ L') {R : Subalgebra g.vE.integer K} (hR : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L' R := by
  obtain ⟨C, h1, h2, h3, h4⟩ := hR
  exact ⟨C, fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.range_embedding_subset_of_le h (h1 a), fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.range_embedding_subset_of_le h (h2 a), fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.range_embedding_subset_of_le h (h3 a), fun s a => h.1 (h4 s a)⟩
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
