import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.FiniteChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

namespace FiniteChartCover
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_le_forall_mem_range_inclusion (L₁ : FunctionFieldForm g K) (t : Finset K) : ∃ L₂ : FunctionFieldForm g K, L₁ ≤ L₂ ∧ ∀ x ∈ t, x ∈ Set.range L₂.incl := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨L₁, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₂, h12, h2⟩ := ih
    obtain ⟨L₃, h23, y, hy⟩ := (fieldFormsDirected kk g K).2.1 L₂ a
    refine ⟨L₃, h12.trans h23, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨y, hy⟩
    · obtain ⟨y', hy'⟩ := h2 x hx
      obtain ⟨z, hz⟩ := FormsOverSubfield.exists_inclusion_eq_of_le h23 y'
      exact ⟨z, hz.trans hy'⟩

theorem mem_spec_of_isSeparatedVariety {X : ModelSpace g.vE K} (hV : IsSeparatedVariety X) {A R : Subalgebra g.vE.integer K} (hAX : spec A ⊆ X) (hR : R ∈ X)
    (hAR : A ≤ R) : R ∈ spec A := by
  obtain ⟨⟨cs, -, -, -, hXeq⟩, hsep⟩ := hV
  have hR' := hR
  rw [hXeq] at hR'
  obtain ⟨C, -, hRC⟩ := Set.mem_iUnion₂.1 hR'
  have hloc : IsLocalSubalgebra R := (LocalSubalgebras.mem_spec_iff.1 hRC).1
  obtain ⟨R0, ⟨hR0, hd⟩, -⟩ := LocalSubalgebras.existsUnique_mem_spec_dominates hloc hAR
  obtain ⟨O, hO, hOd⟩ := UniformizerPowers.exists_isValuationSubalgebra_dominates hloc
  rw [hsep R hR R0 (hAX hR0) O hO hOd (LocalSubalgebras.dominates_trans hOd hd)]
  exact hR0

end FiniteChartCover

end Desingularization.SemistableReduction.LevelIdeals
