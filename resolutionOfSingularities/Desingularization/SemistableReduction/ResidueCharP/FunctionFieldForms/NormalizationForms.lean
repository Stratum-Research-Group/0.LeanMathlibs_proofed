import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.PresentationsOverForms
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def fractionalColon {K : Type u} [Field K] (I J : Set K) : Set K := {x | ∀ j ∈ J, x * j ∈ I}

def FractionalColonHasForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), (IsChartDefinedOverForm L R ∨ (IsVertical g R ∧ IsPointDefinedOverForm L R)) →
    ∀ (I : Set K) (s : Finset L.FormField), IsIdealDefinedOverForm L R I → IsIdealDefinedOverForm L R (fractionalColon I (L.extendIdeal R (s : Set L.FormField)))

def FormOfHorizontalLocalization : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L₀ : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (p : Ideal A), A.FG → p.IsPrime →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap g.Eb K g.π) →
    ∃ L₁ : FunctionFieldForm g K, L₀ ≤ L₁ ∧ ∀ L : FunctionFieldForm g K, L₁ ≤ L → IsChartDefinedOverForm L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧
      L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))

def PrincipalDescentAtLocalForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), IsVertical g R → IsPointDefinedOverForm L R →
    (∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R), ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R), a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R)) →
    ∀ (s : Finset L.FormField) (f : K), L.extendIdeal R (s : Set L.FormField) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f} →
    ∃ f' : L.FormField, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) (s : Set L.FormField) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) {f'}

def IntegrallyClosedOfReducedFiber : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (_L₀ : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K), A.FG →
    (∀ (b : K) (m : ℕ), b ∈ A → 0 < m →
      (∃ c : g.Eb, g.vE c < 1 ∧ b ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K c}) →
      ∃ c : g.Eb, g.vE c < 1 ∧ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K c}) →
    (∀ x : K, IsIntegral A x → ∃ n : ℕ, algebraMap g.Eb K (g.π ^ n) * x ∈ A) →
    ∀ x : K, IsIntegral A x → x ∈ A

def FormOfNormalizationEqIntegralClosure : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K), IsChartDefinedOverForm L A → IsChartDefinedOverForm L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) →
    ∀ y : L.FormField, y ∈ L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) ↔ IsIntegral (L.restrictSubalgebra A) y

def ModuleFiniteIffFormFinite : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A B : Subalgebra g.vE.integer K), IsChartDefinedOverForm L A → IsChartDefinedOverForm L B → A ≤ B →
    ((∃ s : Finset K, (B : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (s : Set K)) ↔
      ∃ s : Finset L.FormField, (L.restrictSubalgebra B : Set L.FormField) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A) (s : Set L.FormField))

def FieldFormOfResidueQuotient : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K TargetResidueField : Type u) [Field K] [Algebra g.Eb K] [Field TargetResidueField] [Algebra g.Eb TargetResidueField]
    (L₀ : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (p : Ideal A), A.FG → p.IsPrime →
    ∀ ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] TargetResidueField, Function.Surjective ρ →
    ∃ L₁ : FunctionFieldForm g K, L₀ ≤ L₁ ∧ ∀ L : FunctionFieldForm g K, L₁ ≤ L → ∃ LT : FunctionFieldForm g TargetResidueField, LT.E = L.E ∧ LT.ϖ = L.ϖ ∧
      ∀ z : TargetResidueField, z ∈ Set.range LT.incl ↔ ∃ y : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), ρ (L.restrictSubalgebraHom _ y) = z

end Desingularization.SemistableReduction.LevelIdeals
