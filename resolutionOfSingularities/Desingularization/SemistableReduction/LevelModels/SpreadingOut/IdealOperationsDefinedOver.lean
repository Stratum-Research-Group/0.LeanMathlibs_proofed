import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

def colonIn {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    (R : Subalgebra vk.integer K) (I J : Set K) : Set K := {x | x ∈ R ∧ ∀ j ∈ J, x * j ∈ I}

def ExistsForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K],
    Algebra.EssFiniteType g.Eb K → Nonempty (FunctionFieldForm g K)

def FormsDirected : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K],
    (∀ L L' : FunctionFieldForm g K, ∃ L'' : FunctionFieldForm g K, L ≤ L'' ∧ L' ≤ L'') ∧
    (∀ (L : FunctionFieldForm g K) (x : K), ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∃ y : L'.formField, L'.incl y = x) ∧
    (∀ (L : FunctionFieldForm g K) (c : g.Eb), ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ c ∈ L'.E)

def DefinedOverMono : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L L' : FunctionFieldForm g K), L ≤ L' →
    (∀ A : Subalgebra g.vE.integer K, IsChartDefinedOver L A → IsChartDefinedOver L' A) ∧
    (∀ R : Subalgebra g.vE.integer K, IsVertical g R → IsPointDefinedOver L R → IsPointDefinedOver L' R) ∧
    (∀ (R : Subalgebra g.vE.integer K) (I : Set K), IsIdealDefinedOver L R I → IsIdealDefinedOver L' R I)

def AdjoinFinsetChartDefinedOver : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (s : Finset L.formField),
    IsChartDefinedOver L (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.formField))) ∧
    L.comapSubalgebra (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.formField))) = Algebra.adjoin kk (L.subfieldIntegers ∪ (s : Set L.formField))

def VerticalLocalizationPointDefinedOver : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (p : Ideal A), p.IsPrime → IsChartDefinedOver L A → IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) →
    IsPointDefinedOver L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧
    L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra A) (p.comap (L.comapSubalgebraHom A))

def FaithfullyFlatOverForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), (IsChartDefinedOver L R ∨ (IsVertical g R ∧ IsPointDefinedOver L R)) →
    ∀ I' : Set L.formField, Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) I' = I' → L.comapSet (L.spanImage R I') = I'

def QuotientPowUniformizerBaseChange : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), IsVertical g R → IsPointDefinedOver L R → ∀ n : ℕ,
    (∀ x ∈ R, ∃ y ∈ L.baseChangeSubalgebra (L.comapSubalgebra R), x - y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ n)}) ∧
    (∀ y ∈ L.baseChangeSubalgebra (L.comapSubalgebra R), y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ n)} →
      y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.baseChangeSubalgebra (L.comapSubalgebra R)) {algebraMap g.Eb K (L.ϖ ^ n)})

def ChartIdealOperationsDefinedOver : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A A' : Subalgebra g.vE.integer K), IsChartDefinedOver L A → IsChartDefinedOver L A' → A ≤ A' →
    (∀ I J : Set K, I ⊆ A → J ⊆ A → IsIdealDefinedOver L A I → IsIdealDefinedOver L A J →
      IsIdealDefinedOver L A (I ∩ J) ∧ ((∃ s : Finset L.formField, J = L.spanImage A (s : Set L.formField)) → IsIdealDefinedOver L A (colonIn A I J))) ∧
    (∀ I' : Set K, I' ⊆ A' → IsIdealDefinedOver L A' I' → IsIdealDefinedOver L A (I' ∩ A))

def KernelIdealDefinedOver : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K K' : Type u) [Field K] [Algebra g.Eb K] [Field K'] [Algebra g.Eb K']
    (L : FunctionFieldForm g K) (L' : FunctionFieldForm g K'), L.E = L'.E →
    ∀ (A : Subalgebra g.vE.integer K) (A' : Subalgebra g.vE.integer K') (φ : A →ₐ[g.vE.integer] A'),
      IsChartDefinedOver L A → (∀ x : L.comapSubalgebra A, ∃ y : L'.formField, L'.incl y = (φ (L.comapSubalgebraHom A x) : K')) →
      IsIdealDefinedOver L A {x | ∃ h : x ∈ A, φ ⟨x, h⟩ = 0}

def PointFlatIdealOperationsDefinedOver : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), IsVertical g R → IsPointDefinedOver L R →
    ∀ I J : Set K, IsIdealDefinedOver L R I → IsIdealDefinedOver L R J →
      IsIdealDefinedOver L R (I ∩ J) ∧ IsIdealDefinedOver L R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (I ∪ J)) ∧
      IsIdealDefinedOver L R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {x | ∃ i ∈ I, ∃ j ∈ J, x = i * j}) ∧
      ((∃ s : Finset L.formField, J = L.spanImage R (s : Set L.formField)) → IsIdealDefinedOver L R (colonIn R I J))

def PointPreimageIdealDefinedOverOfPowMem : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R R' : Subalgebra g.vE.integer K), IsVertical g R → IsVertical g R' → IsPointDefinedOver L R → IsPointDefinedOver L R' → R ≤ R' →
    ∀ (I' : Set K) (n : ℕ), I' ⊆ R' → IsIdealDefinedOver L R' I' → algebraMap g.Eb K (L.ϖ ^ n) ∈ I' → IsIdealDefinedOver L R (I' ∩ R)

end Desingularization.SemistableReduction.LevelSubrings
