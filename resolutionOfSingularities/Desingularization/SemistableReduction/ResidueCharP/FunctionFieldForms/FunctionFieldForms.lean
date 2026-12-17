import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.RankOneBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

noncomputable instance instDiscretelyValuedBaseSubfieldVE {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield g.vE where
  E₀ := g.E₀
  alg := fun x => g.isAlgebraic_discreteSubfield x
  ϖ₀ := g.π
  mem := g.uniformizer_mem_discreteSubfield
  ne := g.π_ne
  lt := g.π_lt
  unif := g.unif

structure DiscreteSubfieldOver {kk : Type u} [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) where
  E : Subfield g.Eb
  le : B ≤ E
  fin : ∃ s : Finset g.Eb, E = Subfield.closure ((B : Set g.Eb) ∪ (s : Set g.Eb))
  pim : g.π ∈ E
  ϖ : g.Eb
  mem : ϖ ∈ E
  ne : ϖ ≠ 0
  lt : g.vE ϖ < 1
  unif : ∀ x ∈ E, g.vE x < 1 → ∃ y ∈ E, g.vE y ≤ 1 ∧ x = ϖ * y

abbrev DiscreteSubfield {kk : Type u} [Field kk] (g : RankOneBase kk) := DiscreteSubfieldOver g g.E₀

abbrev DiscreteSubfieldOverFracField {kk : Type u} [Field kk] (g : RankOneBase kk) := DiscreteSubfieldOver g g.F₀

instance instPreorderDiscreteSubfieldOver {kk : Type u} [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) :
    Preorder (DiscreteSubfieldOver g B) := Preorder.lift DiscreteSubfieldOver.E

def DiscreteSubfield.bot {kk : Type u} [Field kk] (g : RankOneBase kk) : DiscreteSubfield g where
  E := g.E₀
  le := le_rfl
  fin := ⟨∅, by simp⟩
  pim := g.uniformizer_mem_discreteSubfield
  ϖ := g.π
  mem := g.uniformizer_mem_discreteSubfield
  ne := g.π_ne
  lt := g.π_lt
  unif := g.unif

noncomputable def DiscreteSubfieldOver.valuation {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) : Valuation L.E ℝ≥0 :=
  g.vE.comap L.E.subtype

def DiscreteSubfieldOver.subfieldUniformizer {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) : L.E := ⟨L.ϖ, L.mem⟩

def DiscreteSubfieldOver.groundConstant {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) : L.E := ⟨g.π, L.pim⟩

noncomputable instance DiscreteSubfieldOver.instLevBase {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) :
    Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield L.valuation where
  E₀ := ⊤
  alg := fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : Subfield L.E))
  ϖ₀ := L.subfieldUniformizer
  mem := trivial
  ne := fun h => L.ne (congrArg Subtype.val h)
  lt := L.lt
  unif := fun x _ hx => by
    obtain ⟨y, hy, hy1, hxy⟩ := L.unif x.1 x.2 hx
    exact ⟨⟨y, hy⟩, trivial, hy1, Subtype.ext hxy⟩

structure FunctionFieldFormOver {kk : Type u} [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K]
    extends DiscreteSubfieldOver g B where
  FormField : Type u
  [instFieldFormField : Field FormField]
  [instAlgebraSubfieldFormField : Algebra E FormField]
  incl : FormField →+* K
  compat : ∀ c : E, incl (algebraMap E FormField c) = algebraMap g.Eb K (c : g.Eb)
  fg : ∃ s : Finset FormField, IntermediateField.adjoin E (s : Set FormField) = ⊤
  ld : ∀ (n : ℕ) (f : Fin n → FormField) (c : Fin n → g.Eb),
    ∑ i, algebraMap g.Eb K (c i) * incl (f i) = 0 → (∃ i, c i ≠ 0) →
    ∃ e : Fin n → g.Eb, (∀ i, e i ∈ E) ∧ (∃ i, e i ≠ 0) ∧ ∑ i, algebraMap g.Eb K (e i) * incl (f i) = 0
  gen : ∀ x : K, ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → FormField), x = ∑ i, algebraMap g.Eb K (c i) * incl (f i)

attribute [instance] FunctionFieldFormOver.instFieldFormField FunctionFieldFormOver.instAlgebraSubfieldFormField

abbrev FunctionFieldForm {kk : Type u} [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] := FunctionFieldFormOver g g.E₀ K

abbrev FunctionFieldFormOverFracField {kk : Type u} [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] := FunctionFieldFormOver g g.F₀ K

instance instPreorderFunctionFieldFormOver {kk : Type u} [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K]
    [Algebra g.Eb K] :
    Preorder (FunctionFieldFormOver g B K) := Preorder.lift fun L => (L.E, L.incl.fieldRange)

def EventuallyLarge {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    (P : FunctionFieldFormOver g B K → Prop) : Prop := ∃ L₀, ∀ L, L₀ ≤ L → P L

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

def FunctionFieldFormOver.restrictSet (L : FunctionFieldFormOver g B K) (M : Set K) : Set L.FormField := L.incl ⁻¹' M

def FunctionFieldFormOver.restrictSubalgebra (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) : Subalgebra L.valuation.integer L.FormField where
  carrier := {x | L.incl x ∈ R}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_mul] at *; exact R.mul_mem ha hb
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add] at *; exact R.add_mem ha hb
  algebraMap_mem' := fun c => by
    have h : L.incl (algebraMap L.valuation.integer L.FormField c) = algebraMap g.Eb K ((c : L.E) : g.Eb) := L.compat (c : L.E)
    simp only [Set.mem_ofPred_eq, h]
    exact R.algebraMap_mem (⟨((c : L.E) : g.Eb), c.2⟩ : g.vE.integer)

def FunctionFieldFormOver.restrictSubalgebraHom (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) : L.restrictSubalgebra R →+* R where
  toFun x := ⟨L.incl x, x.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

noncomputable def FunctionFieldFormOver.uniformizerForm (L : FunctionFieldFormOver g B K) : L.FormField := algebraMap L.E L.FormField L.subfieldUniformizer

noncomputable def FunctionFieldFormOver.baseChangeSubalgebra (L : FunctionFieldFormOver g B K) (A' : Subalgebra L.valuation.integer L.FormField) : Subalgebra g.vE.integer K :=
  Algebra.adjoin g.vE.integer (L.incl '' (A' : Set L.FormField))

noncomputable def FunctionFieldFormOver.extendedMaxIdeal (L : FunctionFieldFormOver g B K) (S : Subalgebra L.valuation.integer L.FormField) : Ideal (L.baseChangeSubalgebra S) :=
  Ideal.span {x | (x : K) ∈ L.incl '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S ∨ ∃ c : g.Eb, g.vE c < 1 ∧ (x : K) = algebraMap g.Eb K c}

noncomputable def FunctionFieldFormOver.baseChangePoint (L : FunctionFieldFormOver g B K) (S : Subalgebra L.valuation.integer L.FormField) : Subalgebra g.vE.integer K :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra S) (L.extendedMaxIdeal S)

noncomputable def FunctionFieldFormOver.extendIdeal (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) (I' : Set L.FormField) : Set K :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' I')

def IsChartDefinedOverForm (L : FunctionFieldFormOver g B K) (A : Subalgebra g.vE.integer K) : Prop := A = L.baseChangeSubalgebra (L.restrictSubalgebra A)

def IsPointDefinedOverForm (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) : Prop := R = L.baseChangePoint (L.restrictSubalgebra R)

def IsIdealDefinedOverForm (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) (I : Set K) : Prop := I = L.extendIdeal R (L.restrictSet I)

def IsVertical (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) : Prop :=
  algebraMap g.Eb K g.π ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R

noncomputable def groundConstantIdealOnBase (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K :=
  fun R => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K g.π}

noncomputable def FunctionFieldFormOver.uniformizerIdeal (L : FunctionFieldFormOver g B K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField := fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {L.uniformizerForm}

noncomputable def FunctionFieldFormOver.groundConstantForm (L : FunctionFieldFormOver g B K) : L.FormField := algebraMap L.E L.FormField L.groundConstant

noncomputable def FunctionFieldFormOver.groundConstantIdeal (L : FunctionFieldFormOver g B K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField := fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {L.groundConstantForm}
end

end Desingularization.SemistableReduction.LevelIdeals
