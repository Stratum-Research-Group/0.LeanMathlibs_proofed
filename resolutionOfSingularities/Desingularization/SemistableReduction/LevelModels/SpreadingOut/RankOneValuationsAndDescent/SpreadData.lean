import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.PointedAffineCurve
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

structure SpreadData (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) where
  c : L.PointedAffineCurve
  s : Set (Subalgebra g.vE.integer K)
  fin : s.Finite
  ne : s.Nonempty
  ch : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ IsChartDefinedOver L A
  cov : X = ⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A
  m : Subalgebra g.vE.integer K → Subalgebra kk L.formField
  mch : ∀ A ∈ s, Desingularization.LogRegularModels.IsAffineChart (m A)
  mO : ∀ A ∈ s, c.Oc ≤ m A
  mod : ∀ A ∈ s, IsLocalizationAtUnits L (L.comapSubalgebra A) (m A)
  sep : ∀ A ∈ s, ∀ B ∈ s, ∀ R ∈ Desingularization.LogRegularModels.spec (m A), ∀ R' ∈ Desingularization.LogRegularModels.spec (m B), ∀ O : Subalgebra kk L.formField,
    (∀ x : L.formField, x ∈ O ∨ x⁻¹ ∈ O) → Desingularization.LogRegularModels.Dominates O R → Desingularization.LogRegularModels.Dominates O R' → R = R'

def SpreadData.modelSpace {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (d : SpreadData L X) : Desingularization.LogRegularModels.Model kk L.formField :=
  ⋃ A ∈ d.s, Desingularization.LogRegularModels.spec (d.m A)
end

def ExistsModelChartOverCurve : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (c : L.PointedAffineCurve)
    (A : Subalgebra g.vE.integer K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsChartDefinedOver L A →
    ∃ A' : Subalgebra kk L.formField, Desingularization.LogRegularModels.IsAffineChart A' ∧ c.Oc ≤ A' ∧ IsLocalizationAtUnits L (L.comapSubalgebra A) A'

def SpreadingDataExists : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → SpaceIsOfLevel L X → Nonempty (SpreadData L X)

def ModelSpaceIsVariety : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (d : SpreadData L X), Desingularization.LogRegularModels.IsNormalVariety d.modelSpace

def UniformizerMemModelSpacePoints : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (d : SpreadData L X), ∀ S ∈ d.modelSpace, L.formUniformizer ∈ S

def LevelFormsMemModelSpace : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (d : SpreadData L X), ∀ R ∈ X, L.comapSubalgebra R ∈ d.modelSpace

def VerticalPointsHaveLevel : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (_ : SpreadData L X), ∀ R ∈ X, IsVertical g R → IsPointDefinedOver L R

def ModelSpacePointsAreLevelForms : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (d : SpreadData L X), ∀ S ∈ d.modelSpace, L.subfieldIntegers ⊆ (S : Set L.formField) → ∃ R ∈ X, S = L.comapSubalgebra R

def NonUnitUniformizerPointsAreVertical : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (d : SpreadData L X), ∀ S ∈ d.modelSpace, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → ∃ R ∈ X, IsVertical g R ∧ S = L.comapSubalgebra R

def ExistsModelChartInModelSpace : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (d : SpreadData L X),
    ∀ A : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X → IsChartDefinedOver L A →
    ∃ A' : Subalgebra kk L.formField, Desingularization.LogRegularModels.IsAffineChart A' ∧ Desingularization.LogRegularModels.spec A' ⊆ d.modelSpace ∧ IsLocalizationAtUnits L (L.comapSubalgebra A) A'

theorem nonempty_spreadingOut (hEx : SpreadingDataExists.{u}) (hVar : ModelSpaceIsVariety.{u}) (hPin : UniformizerMemModelSpacePoints.{u}) (hSub : LevelFormsMemModelSpace.{u}) (hLev : VerticalPointsHaveLevel.{u}) (hLoc : ModelSpacePointsAreLevelForms.{u})
    (hVert : NonUnitUniformizerPointsAreVertical.{u}) (hChart : ExistsModelChartInModelSpace.{u}) :
    ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → SpaceIsOfLevel L X → Nonempty (SpreadingOut L X) := by
  intro kk _ _ g K _ _ L X hX hS
  obtain ⟨d⟩ := hEx kk g K L X hX hS
  exact ⟨{ 𝒳 := d.modelSpace, var := hVar kk g K L X d, pin := hPin kk g K L X d, sub := hSub kk g K L X d, lev := hLev kk g K L X d,
           cov := hS, vert := hVert kk g K L X d, loc := hLoc kk g K L X d, chart := hChart kk g K L X d }⟩

end Desingularization.SemistableReduction.LevelSubrings
