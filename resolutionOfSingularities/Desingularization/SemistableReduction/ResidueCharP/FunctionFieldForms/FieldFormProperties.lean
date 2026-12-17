import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def colon {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    (R : Subalgebra vk.integer K) (I J : Set K) : Set K := {x | x ∈ R ∧ ∀ j ∈ J, x * j ∈ I}

def FieldFormExists : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K],
    Algebra.EssFiniteType g.Eb K → Nonempty (FunctionFieldForm g K)

def FieldFormsDirected : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K],
    (∀ L L' : FunctionFieldForm g K, ∃ L'' : FunctionFieldForm g K, L ≤ L'' ∧ L' ≤ L'') ∧
    (∀ (L : FunctionFieldForm g K) (x : K), ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∃ y : L'.FormField, L'.incl y = x) ∧
    (∀ (L : FunctionFieldForm g K) (c : g.Eb), ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ c ∈ L'.E)

def HasFormMonotone : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L L' : FunctionFieldForm g K), L ≤ L' →
    (∀ A : Subalgebra g.vE.integer K, IsChartDefinedOverForm L A → IsChartDefinedOverForm L' A) ∧
    (∀ R : Subalgebra g.vE.integer K, IsVertical g R → IsPointDefinedOverForm L R → IsPointDefinedOverForm L' R) ∧
    (∀ (R : Subalgebra g.vE.integer K) (I : Set K), IsIdealDefinedOverForm L R I → IsIdealDefinedOverForm L' R I)

def AdjoinHasForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (s : Finset L.FormField),
    IsChartDefinedOverForm L (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField))) ∧
    L.restrictSubalgebra (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField))) = Algebra.adjoin L.valuation.integer ((s : Set L.FormField))

def FormOfVerticalLocalization : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (p : Ideal A), p.IsPrime → IsChartDefinedOverForm L A → IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) →
    IsPointDefinedOverForm L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧
    L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))

def FormOfExtendedSubmoduleEq : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), (IsChartDefinedOverForm L R ∨ (IsVertical g R ∧ IsPointDefinedOverForm L R)) →
    ∀ I' : Set L.FormField, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) I' = I' → L.restrictSet (L.extendIdeal R I') = I'

def QuotientPowUniformizerEqForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), IsVertical g R → IsPointDefinedOverForm L R → ∀ n : ℕ,
    (∀ x ∈ R, ∃ y ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R), x - y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ n)}) ∧
    (∀ y ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R), y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ n)} →
      y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.baseChangeSubalgebra (L.restrictSubalgebra R)) {algebraMap g.Eb K (L.ϖ ^ n)})

def IdealFormStableInterColonComap : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A A' : Subalgebra g.vE.integer K), IsChartDefinedOverForm L A → IsChartDefinedOverForm L A' → A ≤ A' →
    (∀ I J : Set K, I ⊆ A → J ⊆ A → IsIdealDefinedOverForm L A I → IsIdealDefinedOverForm L A J →
      IsIdealDefinedOverForm L A (I ∩ J) ∧ ((∃ s : Finset L.FormField, J = L.extendIdeal A (s : Set L.FormField)) → IsIdealDefinedOverForm L A (colon A I J))) ∧
    (∀ I' : Set K, I' ⊆ A' → IsIdealDefinedOverForm L A' I' → IsIdealDefinedOverForm L A (I' ∩ A))

def KernelHasForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K K' : Type u) [Field K] [Algebra g.Eb K] [Field K'] [Algebra g.Eb K']
    (L : FunctionFieldForm g K) (L' : FunctionFieldForm g K'), L.E = L'.E →
    ∀ (A : Subalgebra g.vE.integer K) (A' : Subalgebra g.vE.integer K') (φ : A →ₐ[g.vE.integer] A'),
      IsChartDefinedOverForm L A → (∀ x : L.restrictSubalgebra A, ∃ y : L'.FormField, L'.incl y = (φ (L.restrictSubalgebraHom A x) : K')) →
      IsIdealDefinedOverForm L A {x | ∃ h : x ∈ A, φ ⟨x, h⟩ = 0}

def IdealFormStableAtVerticalPoint : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), IsVertical g R → IsPointDefinedOverForm L R →
    ∀ I J : Set K, IsIdealDefinedOverForm L R I → IsIdealDefinedOverForm L R J →
      IsIdealDefinedOverForm L R (I ∩ J) ∧ IsIdealDefinedOverForm L R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (I ∪ J)) ∧
      IsIdealDefinedOverForm L R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {x | ∃ i ∈ I, ∃ j ∈ J, x = i * j}) ∧
      ((∃ s : Finset L.FormField, J = L.extendIdeal R (s : Set L.FormField)) → IsIdealDefinedOverForm L R (colon R I J))

def IdealFormComapOfPowUniformizerMem : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R R' : Subalgebra g.vE.integer K), IsVertical g R → IsVertical g R' → IsPointDefinedOverForm L R → IsPointDefinedOverForm L R' → R ≤ R' →
    ∀ (I' : Set K) (n : ℕ), I' ⊆ R' → IsIdealDefinedOverForm L R' I' → algebraMap g.Eb K (L.ϖ ^ n) ∈ I' → IsIdealDefinedOverForm L R (I' ∩ R)

end Desingularization.SemistableReduction.LevelIdeals
