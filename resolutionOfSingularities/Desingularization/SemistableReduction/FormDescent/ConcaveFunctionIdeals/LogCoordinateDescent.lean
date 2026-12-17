import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def LogCoordDescends : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K), IsFunctionField g K → IsVertical g R → IsPointDefinedOverForm L R →
    ∀ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R), (∀ a, (C.e a : K) ∈ Set.range L.incl) → (∀ a, C.y a ∈ Set.range L.incl) →
      (∀ a, C.W a ∈ Set.range L.incl) → (∀ s a, ((C.t s a : g.Eb)) ∈ L.E) →
      ∃ C' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R)), SameLogCoord L C C'

def LogCoordAscends : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K), IsFunctionField g K → IsVertical g R → IsPointDefinedOverForm L R →
    (∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) →
    ∀ C' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R)), 0 < C'.m → ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R), SameLogCoord L C C'

def ExistsCommonLevelWithLogCoord : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk)
    (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) → ∀ L₁ : ∀ i, FunctionFieldForm g (K i),
    ∃ (L₂₀ : DiscreteSubfield g) (L₂ : ∀ i, FunctionFieldForm g (K i)), (∀ i, L₁ i ≤ L₂ i) ∧ (∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) ∧
      ∀ i, IsCoveredByFormCharts (L₂ i) (V i) ∧ ∀ R ∈ V i, IsVertical g R → HasLogCoordOfLevel (L₂ i) R

def UniformizerSpanRadicalOfSemistable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (S : Subalgebra L.valuation.integer L.FormField), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint S → IsSemistableForm L S → ∀ (y : L.FormField) (m : ℕ), y ∈ S → y ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {L.uniformizerForm} → 0 < m →
      y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {L.uniformizerForm}

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
