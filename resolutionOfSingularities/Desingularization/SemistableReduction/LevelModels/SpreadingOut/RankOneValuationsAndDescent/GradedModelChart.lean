import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def FunctionFieldForm.gradedPiece (L : FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) (l : Fin j → ℤ) : Submodule kk L.formField where
  carrier := {x | L.incl x ∈ G.pc l}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add] at *; exact (G.pc l).add_mem ha hb
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact (G.pc l).zero_mem
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, L.compat] at *
    rw [← Algebra.smul_def]; exact (G.pc l).smul_mem _ hx

def FunctionFieldForm.PointedAffineCurve.modelChart {L : FunctionFieldForm g K} (c : L.PointedAffineCurve) (T : Finset L.formField) : Subalgebra kk L.formField :=
  Desingularization.LogRegularModels.normalization (c.Oc ⊔ Algebra.adjoin kk (T : Set L.formField))
end

def GradingDescendsToLevelField : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (j : ℕ)
    (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) (A : Subalgebra g.vE.integer K) (T : Finset L.formField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A →
    A = Algebra.adjoin g.vE.integer (L.incl '' (T : Set L.formField)) → (∀ x ∈ T, ∃ l, L.incl x ∈ G.pc l) →
    ∃ G' : Desingularization.LogRegularModels.TorusGrading kk L.formField j, ∀ l, G'.pc l = L.gradedPiece G l

def ModelChartAwayIsInvariant : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (j : ℕ)
    (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) (G' : Desingularization.LogRegularModels.TorusGrading kk L.formField j), (∀ l, G'.pc l = L.gradedPiece G l) →
    ∀ (c : L.PointedAffineCurve) (T : Finset L.formField), (∀ x ∈ T, ∃ l, L.incl x ∈ G.pc l) → Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (c.Oc ⊔ Algebra.adjoin kk (T : Set L.formField)) →
    ∀ t ∈ c.Oc, G'.IsInvariant (Desingularization.SemistableReduction.BirationalAlgebra.away (c.modelChart T) t)

def EventuallyGoodAtHorizontalPoints : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (j : ℕ)
    (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j), (∀ R ∈ F.X, F.π R = uniformizerIdeal g K R) → Nonempty (FunctionFieldForm g K) →
    ForAllLargeForms fun L : FunctionFieldForm g K => ∀ R ∈ F.X, ¬ IsVertical g R → Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal (L.comapSubalgebra R)

def ExistsShrinkingOfCurveGood : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (c : L.PointedAffineCurve)
    (A' : Subalgebra kk L.formField), Desingularization.LogRegularModels.IsAffineChart A' → c.Oc ≤ A' →
    (∀ S ∈ Desingularization.LogRegularModels.spec A', (∀ w ∈ c.Oc, w ≠ 0 → Desingularization.LogRegularModels.IsUnitIn S w) → Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal S) →
    ∃ t ∈ c.Oc, t ≠ 0 ∧ t⁻¹ ∈ L.subfieldIntegers ∧ ∀ S ∈ Desingularization.LogRegularModels.spec A', Desingularization.LogRegularModels.IsUnitIn S t → Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer → Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal S

end Desingularization.SemistableReduction.LevelSubrings
