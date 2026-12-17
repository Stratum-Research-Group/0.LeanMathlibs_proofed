import Desingularization.SemistableReduction.LevelModels.SpreadingOut.ValuedGround
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

noncomputable instance instDiscretelyValuedBaseSubfieldVE {kk : Type u} [Field kk] (g : ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield g.vE where
  E₀ := g.E₀.toSubfield
  alg := fun x => g.algc x
  ϖ₀ := g.π
  mem := g.π_mem
  ne := g.π_ne
  lt := g.π_lt
  unif := g.unif

structure DiscretelyValuedSubfield {kk : Type u} [Field kk] (g : ValuedGround kk) where
  E : IntermediateField kk g.Eb
  le : g.E₀ ≤ E
  fin : ∃ s : Finset g.Eb, E = IntermediateField.adjoin kk ((g.E₀ : Set g.Eb) ∪ (s : Set g.Eb))
  ϖ : g.Eb
  mem : ϖ ∈ E
  ne : ϖ ≠ 0
  lt : g.vE ϖ < 1
  unif : ∀ x ∈ E, g.vE x < 1 → ∃ y ∈ E, g.vE y ≤ 1 ∧ x = ϖ * y

instance instPreorderDiscretelyValuedSubfield {kk : Type u} [Field kk] (g : ValuedGround kk) : Preorder (DiscretelyValuedSubfield g) :=
  Preorder.lift DiscretelyValuedSubfield.E

def DiscretelyValuedSubfield.bot {kk : Type u} [Field kk] (g : ValuedGround kk) : DiscretelyValuedSubfield g where
  E := g.E₀
  le := le_rfl
  fin := ⟨∅, by simp⟩
  ϖ := g.π
  mem := g.π_mem
  ne := g.π_ne
  lt := g.π_lt
  unif := g.unif

structure FunctionFieldForm {kk : Type u} [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] extends DiscretelyValuedSubfield g where
  formField : Type u
  [instFieldFormField : Field formField]
  [instAlgebraFormField : Algebra kk formField]
  incl : formField →+* K
  compat : ∀ c : kk, incl (algebraMap kk formField c) = algebraMap g.Eb K (algebraMap kk g.Eb c)
  base : ∀ x ∈ E, ∃ y : formField, incl y = algebraMap g.Eb K x
  fg : ∃ s : Finset formField, IntermediateField.adjoin kk (s : Set formField) = ⊤
  ld : ∀ (n : ℕ) (f : Fin n → formField) (c : Fin n → g.Eb),
    ∑ i, algebraMap g.Eb K (c i) * incl (f i) = 0 → (∃ i, c i ≠ 0) →
    ∃ e : Fin n → g.Eb, (∀ i, e i ∈ E) ∧ (∃ i, e i ≠ 0) ∧ ∑ i, algebraMap g.Eb K (e i) * incl (f i) = 0
  gen : ∀ x : K, ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → formField), x = ∑ i, algebraMap g.Eb K (c i) * incl (f i)

attribute [instance] FunctionFieldForm.instFieldFormField FunctionFieldForm.instAlgebraFormField

instance instPreorderFunctionFieldForm {kk : Type u} [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] :
    Preorder (FunctionFieldForm g K) :=
  Preorder.lift fun L => (L.E, L.incl.fieldRange)

def ForAllLargeForms {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
    (P : FunctionFieldForm g K → Prop) : Prop := ∃ L₀, ∀ L, L₀ ≤ L → P L

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def FunctionFieldForm.comapSet (L : FunctionFieldForm g K) (M : Set K) : Set L.formField := L.incl ⁻¹' M

def FunctionFieldForm.comapSubalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Subalgebra kk L.formField where
  carrier := {x | L.incl x ∈ R}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_mul] at *; exact R.mul_mem ha hb
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add] at *; exact R.add_mem ha hb
  algebraMap_mem' := fun c => by
    simp only [Set.mem_ofPred_eq, L.compat]
    exact R.algebraMap_mem (⟨algebraMap kk g.Eb c, g.valuation_algebraMap_le_one c⟩ : g.vE.integer)

def FunctionFieldForm.comapSubalgebraHom (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.comapSubalgebra R →+* R where
  toFun x := ⟨L.incl x, x.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

def FunctionFieldForm.subfieldIntegers (L : FunctionFieldForm g K) : Set L.formField := {y | ∃ x ∈ L.E, g.vE x ≤ 1 ∧ L.incl y = algebraMap g.Eb K x}

noncomputable def FunctionFieldForm.formUniformizer (L : FunctionFieldForm g K) : L.formField := (L.base L.ϖ L.mem).choose

noncomputable def FunctionFieldForm.baseChangeSubalgebra (L : FunctionFieldForm g K) (A' : Subalgebra kk L.formField) : Subalgebra g.vE.integer K :=
  Algebra.adjoin g.vE.integer (L.incl '' (A' : Set L.formField))

noncomputable def FunctionFieldForm.extendedMaximalIdeal (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) : Ideal (L.baseChangeSubalgebra S) :=
  Ideal.span {x | (x : K) ∈ L.incl '' Desingularization.LogRegularModels.nonUnits S ∨ ∃ c : g.Eb, g.vE c < 1 ∧ (x : K) = algebraMap g.Eb K c}

noncomputable def FunctionFieldForm.baseChangeLocalization (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) : Subalgebra g.vE.integer K :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra S) (L.extendedMaximalIdeal S)

noncomputable def FunctionFieldForm.spanImage (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (I' : Set L.formField) : Set K :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' I')

def IsChartDefinedOver (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) : Prop := A = L.baseChangeSubalgebra (L.comapSubalgebra A)

def IsPointDefinedOver (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Prop := R = L.baseChangeLocalization (L.comapSubalgebra R)

def IsIdealDefinedOver (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (I : Set K) : Prop := I = L.spanImage R (L.comapSet I)

def IsVertical (g : ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) : Prop :=
  algebraMap g.Eb K g.π ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R
end

end Desingularization.SemistableReduction.LevelSubrings
