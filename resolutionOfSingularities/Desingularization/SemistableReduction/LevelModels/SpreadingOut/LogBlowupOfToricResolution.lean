import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
open scoped NNReal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.embedding_formUniformizer_eq_uniformizer (L : FunctionFieldForm g K) : L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ := (L.base L.ϖ L.mem).choose_spec

theorem FunctionFieldForm.formUniformizer_ne_zero_of_form (L : FunctionFieldForm g K) : L.formUniformizer ≠ 0 := by
  intro h
  have h1 := L.embedding_formUniformizer_eq_uniformizer
  rw [h, map_zero] at h1
  exact L.ne ((map_eq_zero (algebraMap g.Eb K)).1 h1.symm)

theorem isUnitIn_formUniformizer_of_one_mem_uniformizerIdeal (L : FunctionFieldForm g K) {R : Subalgebra kk L.formField} (hp : L.formUniformizer ∈ R) (h1 : (1 : L.formField) ∈ L.uniformizerIdeal R) :
    Desingularization.LogRegularModels.IsUnitIn R L.formUniformizer := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  refine ⟨hp, L.formUniformizer_ne_zero_of_form, ?_⟩
  have h2 : (a : L.formField) * L.formUniformizer = 1 := ha
  rw [← eq_inv_of_mul_eq_one_left h2]
  exact a.2

theorem SpreadingOut.formUniformizer_mem_of_spec_subset_model {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (s : SpreadingOut L X)
    {A : Subalgebra kk L.formField} (hA : Desingularization.LogRegularModels.spec A ⊆ s.𝒳) : L.formUniformizer ∈ A :=
  hB.mem_local.2 fun R hR => s.pin R (hA hR)

noncomputable def SpreadingOut.toTorusInvariantPair {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (s : SpreadingOut L X)
    (hH : s.IsLogRegularOffSpecialFiber) : Desingularization.LogRegularModels.TorusInvariantPair kk L.formField 0 where
  X := s.𝒳
  G := Desingularization.SemistableReduction.SchemeModels.trivialGrading
  π := L.uniformizerIdeal
  var := s.var
  inv := by
    intro R hR
    obtain ⟨t, -, -, hch, hW⟩ := s.var.1
    have hR' : R ∈ ⋃ A ∈ t, Desingularization.LogRegularModels.spec A := hW ▸ hR
    simp only [Set.mem_iUnion] at hR'
    obtain ⟨A, hA, hRA⟩ := hR'
    refine ⟨A, hch A hA, ?_, hRA, ?_⟩
    · intro x hx
      exact Submodule.mem_iSup_of_mem (0 : Fin 0 → ℤ) (Submodule.mem_inf.2 ⟨Submodule.mem_top, hx⟩)
    · rw [hW]
      exact Set.subset_biUnion_of_mem (u := Desingularization.LogRegularModels.spec) hA
  idl := by
    intro A _ hsub
    exact ⟨{L.formUniformizer}, Set.finite_singleton _, Set.singleton_subset_iff.2 (s.formUniformizer_mem_of_spec_subset_model hB hsub),
      ⟨L.formUniformizer, rfl, L.formUniformizer_ne_zero_of_form⟩, fun _ _ => rfl⟩
  πinv := by
    intro A _ _ hsub
    exact ⟨{L.formUniformizer}, Set.singleton_subset_iff.2 (s.formUniformizer_mem_of_spec_subset_model hB hsub), fun _ _ => ⟨0, Submodule.mem_top⟩, fun _ _ => rfl⟩
  reg := by
    intro R hR h1
    exact hH R hR (isUnitIn_formUniformizer_of_one_mem_uniformizerIdeal L (s.pin R hR) h1)

theorem exists_frame_trivialGrading_of_isGoodOffSpecialFiber (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : SpreadingOut L X)
    (hH : s.IsLogRegularOffSpecialFiber) : ∃ F' : Desingularization.LogRegularModels.TorusInvariantPair kk L.formField 0, F'.X = s.𝒳 ∧ F'.π = L.uniformizerIdeal ∧ F'.G = Desingularization.SemistableReduction.SchemeModels.trivialGrading :=
  ⟨s.toTorusInvariantPair hB hH, rfl, rfl, rfl⟩

end

end Desingularization.SemistableReduction.LevelSubrings
