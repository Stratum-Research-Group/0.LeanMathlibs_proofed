import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem isDiscreteAlgebraicBase_baseSubfield {kk : Type u} [Field kk] (g : RankOneBase kk) : IsDiscreteAlgebraicBase g g.F₀ :=
  ⟨g.π_mem, g.algc, g.exists_eq_uniformizer_mul_of_mem_baseSubfield⟩

end Desingularization.SemistableReduction.LevelIdeals
