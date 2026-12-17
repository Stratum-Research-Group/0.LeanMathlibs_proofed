import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def levelStratumIdeal (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Ideal (L.restrictSubalgebra R) :=
  Ideal.span {y : L.restrictSubalgebra R | (y : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal (L.restrictSubalgebra R) ∧ ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) (y : L.FormField)}

def NonUnitMonomialMemSpan (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Prop :=
  ∀ x : R, (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g K) R → ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x : K) →
    (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R ((fun y : L.restrictSubalgebra R => L.incl (y : L.FormField)) '' (levelStratumIdeal L R : Set (L.restrictSubalgebra R)) ∪
      {z | ∃ c : g.Eb, g.vE c < 1 ∧ z = algebraMap g.Eb K c})

def LevelStratumIdealIsPrime (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Prop := (levelStratumIdeal L R).IsPrime

def StratumDescends (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Prop :=
  ∃ η : Subalgebra L.valuation.integer L.FormField, η ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra R) ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.IsStratum L.uniformizerIdeal η ∧
    (∀ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal (L.restrictSubalgebra R), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn η m ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) m) ∧
    stratum g R = L.baseChangePoint η ∧ L.restrictSubalgebra (stratum g R) = η ∧ IsVertical g (stratum g R)

theorem units_stratum_restrictSubalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hP : LevelStratumIdealIsPrime L R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra R) (levelStratumIdeal L R) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra R) ∧
    ∀ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal (L.restrictSubalgebra R),
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra R) (levelStratumIdeal L R)) m ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) m :=
  ⟨⟨_, hP, rfl⟩, fun _ hm => isUnitIn_localizationAt_iff L.uniformizerIdeal (L.restrictSubalgebra R) _ hP
    (fun y hy hn => Ideal.subset_span ⟨hy, hn⟩) hm⟩
end

end Desingularization.SemistableReduction.LevelIdeals
