import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModel
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

noncomputable def FunctionFieldForm.uniformizerIdeal {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) :
    Desingularization.LogRegularModels.IdealSheaf kk L.formField := fun R => Desingularization.LogRegularModels.spanIn R {L.formUniformizer}

noncomputable def uniformizerIdeal {kk : Type u} [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K := fun R => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K g.π}

def SpaceIsOfLevel {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) : Prop :=
  ∃ s : Set (Subalgebra g.vE.integer K), s.Finite ∧ (∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ IsChartDefinedOver L A) ∧
    V = ⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A

def IdealIsOfLevelOn {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) : Prop :=
  ∀ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsChartDefinedOver L A → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ V →
    ∃ S : Set L.formField, S.Finite ∧ S ⊆ (L.comapSubalgebra A : Set L.formField) ∧ ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' S)

structure SpreadingOut {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
    (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) where
  𝒳 : Desingularization.LogRegularModels.Model kk L.formField
  var : Desingularization.LogRegularModels.IsNormalVariety 𝒳
  pin : ∀ S ∈ 𝒳, L.formUniformizer ∈ S
  sub : ∀ R ∈ X, L.comapSubalgebra R ∈ 𝒳
  lev : ∀ R ∈ X, IsVertical g R → IsPointDefinedOver L R
  cov : SpaceIsOfLevel L X
  vert : ∀ S ∈ 𝒳, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → ∃ R ∈ X, IsVertical g R ∧ S = L.comapSubalgebra R
  loc : ∀ S ∈ 𝒳, L.subfieldIntegers ⊆ (S : Set L.formField) → ∃ R ∈ X, S = L.comapSubalgebra R
  chart : ∀ A : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X → IsChartDefinedOver L A →
    ∃ A' : Subalgebra kk L.formField, Desingularization.LogRegularModels.IsAffineChart A' ∧ Desingularization.LogRegularModels.spec A' ⊆ 𝒳 ∧
      ∀ x : L.formField, x ∈ L.comapSubalgebra A ↔ ∃ a ∈ A', ∃ u ∈ A', u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u

def SpreadingOut.IsLogRegularOffSpecialFiber {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
    {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : SpreadingOut L X) : Prop :=
  ∀ S ∈ s.𝒳, Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer → Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal S

def EventuallySpreadingOutExists : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Nonempty (FunctionFieldForm g K) →
    ForAllLargeForms fun L : FunctionFieldForm g K => Nonempty (SpreadingOut L X)

def EventuallyFrameSpreadsOut : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (j : ℕ)
    (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j), (∀ R ∈ F.X, F.π R = uniformizerIdeal g K R) → Nonempty (FunctionFieldForm g K) →
    ForAllLargeForms fun L : FunctionFieldForm g K => ∃ (s : SpreadingOut L F.X) (F' : Desingularization.LogRegularModels.TorusInvariantPair kk L.formField j),
      s.IsLogRegularOffSpecialFiber ∧ F'.X = s.𝒳 ∧ F'.π = L.uniformizerIdeal ∧ ∀ l x, x ∈ F'.G.pc l ↔ L.incl x ∈ F.G.pc l

def FrameOfSpreadingOutTrivialGrading : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : SpreadingOut L X), s.IsLogRegularOffSpecialFiber →
    ∃ F' : Desingularization.LogRegularModels.TorusInvariantPair kk L.formField 0, F'.X = s.𝒳 ∧ F'.π = L.uniformizerIdeal ∧ F'.G = Desingularization.SemistableReduction.SchemeModels.trivialGrading

end Desingularization.SemistableReduction.LevelSubrings
