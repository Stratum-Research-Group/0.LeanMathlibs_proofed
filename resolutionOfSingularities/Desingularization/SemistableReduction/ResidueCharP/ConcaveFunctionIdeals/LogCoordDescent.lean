import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def SameLogCoord {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R)) (C' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R))) : Prop :=
  ∃ (hr : C'.r = C.r) (hm : C'.m = C.m) (hc : C'.c = C.c) (hd : C'.d = C.d),
    (∀ i, L.incl (C'.e i : L.FormField) = (C.e (Fin.cast hr i) : K)) ∧
    (∀ s i, (((C'.t s i : L.Eˣ) : L.E) : g.Eb) = (C.t (Fin.cast hm s) (Fin.cast hr i) : g.Eb)) ∧
    (∀ i, L.incl (C'.y i) = C.y (Fin.cast hc i)) ∧ (∀ i, L.incl (C'.W i) = C.W (Fin.cast hd i))

end Desingularization.SemistableReduction.LevelIdeals
