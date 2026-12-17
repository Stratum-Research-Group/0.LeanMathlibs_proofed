import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

abbrev FiniteUniformizedExtension {kk : Type u} [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) := DiscreteSubfieldOver g B
abbrev FiniteUniformizedExtensionInField {kk : Type u} [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] := FunctionFieldFormOver g B K

def FiniteUniformizedExtension.base {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (hB : IsDiscreteAlgebraicBase g B) : FiniteUniformizedExtension g B where
  E := B
  le := le_rfl
  fin := ⟨∅, by simp⟩
  pim := hB.1
  ϖ := g.π
  mem := hB.1
  ne := g.π_ne
  lt := g.π_lt
  unif := hB.2.2

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
