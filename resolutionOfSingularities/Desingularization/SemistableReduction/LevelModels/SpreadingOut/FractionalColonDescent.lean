import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LevelPresentations
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

def fractionalColon {K : Type u} [Field K] (I J : Set K) : Set K := {x | ∀ j ∈ J, x * j ∈ I}

def FractionalColonDefinedOver : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), (IsChartDefinedOver L R ∨ (IsVertical g R ∧ IsPointDefinedOver L R)) →
    ∀ (I : Set K) (s : Finset L.formField), IsIdealDefinedOver L R I → IsIdealDefinedOver L R (fractionalColon I (L.spanImage R (s : Set L.formField)))

def IdealStableIffFormStable : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField) (R : Subalgebra g.vE.integer K) (I : Set K),
    IsLevelFormPresentation L p p' → (IsChartDefinedOver L R ∨ (IsVertical g R ∧ IsPointDefinedOver L R)) → p.PreservesSubalgebra R → IsIdealDefinedOver L R I →
    ((∀ f ∈ I, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn I (p.τ f)) ↔ ∀ f ∈ L.comapSet I, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (L.comapSet I) (p'.τ f))

def HorizontalLocalizationEventuallyChart : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L₀ : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (p : Ideal A), A.FG → p.IsPrime →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap g.Eb K g.π) →
    ∃ L₁ : FunctionFieldForm g K, L₀ ≤ L₁ ∧ ∀ L : FunctionFieldForm g K, L₁ ≤ L → IsChartDefinedOver L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧
      L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra A) (p.comap (L.comapSubalgebraHom A))

def PrincipalDescent : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), IsVertical g R → IsPointDefinedOver L R →
    (∀ a ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R), ∀ b ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R), a + b ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R)) →
    ∀ (s : Finset L.formField) (f : K), L.spanImage R (s : Set L.formField) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f} →
    ∃ f' : L.formField, Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) (s : Set L.formField) = Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) {f'}

def IntegrallyClosedOfReducedFiber : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (_L₀ : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K), A.FG →
    (∀ (b : K) (m : ℕ), b ∈ A → 0 < m →
      (∃ c : g.Eb, g.vE c < 1 ∧ b ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K c}) →
      ∃ c : g.Eb, g.vE c < 1 ∧ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K c}) →
    (∀ x : K, IsIntegral A x → ∃ n : ℕ, algebraMap g.Eb K (g.π ^ n) * x ∈ A) →
    ∀ x : K, IsIntegral A x → x ∈ A

def NormalizationFormEqIntegralClosure : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K), IsChartDefinedOver L A → IsChartDefinedOver L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) →
    ∀ y : L.formField, y ∈ L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) ↔ IsIntegral (L.comapSubalgebra A) y

def ModuleFiniteIffFormModuleFinite : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A B : Subalgebra g.vE.integer K), IsChartDefinedOver L A → IsChartDefinedOver L B → A ≤ B →
    ((∃ s : Finset K, (B : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (s : Set K)) ↔
      ∃ s : Finset L.formField, (L.comapSubalgebra B : Set L.formField) = Desingularization.LogRegularModels.spanIn (L.comapSubalgebra A) (s : Set L.formField))

def ExistsFormOfResidueField : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K ResField : Type u) [Field K] [Algebra g.Eb K] [Field ResField] [Algebra g.Eb ResField]
    (L₀ : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (p : Ideal A), A.FG → p.IsPrime →
    ∀ ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField, Function.Surjective ρ →
    ∃ L₁ : FunctionFieldForm g K, L₀ ≤ L₁ ∧ ∀ L : FunctionFieldForm g K, L₁ ≤ L → ∃ LT : FunctionFieldForm g ResField, LT.E = L.E ∧ LT.ϖ = L.ϖ ∧
      ∀ z : ResField, z ∈ Set.range LT.incl ↔ ∃ y : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), ρ (L.comapSubalgebraHom _ y) = z

end Desingularization.SemistableReduction.LevelSubrings
