import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.PointwiseToGerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies
universe u v
structure FamilyOfValuationSpaces where
  Fr : Type v
  n : Fr → ℕ
  j : Fr → ℕ
  cod : Fr → ℕ → Prop
  cod_dim : ∀ X, cod X (n X + j X)
  G : Fr → PointwiseModelSystem.{u}
  noPrinc : ∀ X s a b q, ¬ (G X).Princ s a b q
namespace FamilyOfValuationSpaces
variable (Ω : FamilyOfValuationSpaces)
def RelativeExtensionProperty (X : Ω.Fr) : Prop := ∀ (J a b : (Ω.G X).LogFunctionIndex ∅) (x' x : ℝ) (s₀ : (Ω.G X).Mod ∅), x' < x →
  (∀ w, (Ω.G X).lg a w - (Ω.G X).lg b w ≤ x →
    w ∈ interior ((Ω.G X).PS s₀ J ∩ (Ω.G X).PS s₀ a ∩ (Ω.G X).PS s₀ b)) →
  ∃ s : (Ω.G X).Mod ∅, (Ω.G X).PS s J = Set.univ ∧
    ∀ w, (Ω.G X).lg a w - (Ω.G X).lg b w ≤ x' → w ∈ interior (PointwiseModelSystem.equivalenceLocus s s₀)
def ExtensionInLowerCodim (X : Ω.Fr) (m : ℕ) : Prop := ∀ Y m', Ω.n Y = Ω.n X → m' + 1 = m → Ω.cod Y m' → Ω.RelativeExtensionProperty Y
def ExtensionForSmallerInvariants (X : Ω.Fr) (m : ℕ) : Prop :=
  ∀ Y, (Ω.n Y < Ω.n X ∨ (Ω.n Y = Ω.n X ∧ Ω.j Y < Ω.j X ∧ Ω.cod Y m)) → Ω.RelativeExtensionProperty Y
def GluingSliceAndRankBound : Prop := ∀ X, (Ω.G X).GluingProperty ∧ (Ω.G X).SlicingProperty ∧ (Ω.G X).RationalRankLE (Ω.n X + Ω.j X + 1)
def FamiliesOfExtensionInLowerCodim : Prop := ∀ X m, Ω.cod X m → Ω.ExtensionInLowerCodim X m → ∀ i, (Ω.G X).toGerm.HasCompatibleDominations i
def SerreConditionOfExtensionInLowerCodim : Prop := ∀ X m, Ω.cod X m → Ω.ExtensionInLowerCodim X m → (Ω.G X).ExistsExtensionToAddedVariable
def ChartsOfExtensionForSmaller : Prop := ∀ X m, Ω.cod X m → Ω.ExtensionForSmallerInvariants X m → (Ω.G X).toGerm.HasLocalCharts
def StrictOfExtensionForSmaller : Prop := ∀ X m, Ω.cod X m → Ω.ExtensionForSmallerInvariants X m → (Ω.G X).RefinesOnHighRankLocus
def RelativeExtensionOfInduction : Prop := Ω.GluingSliceAndRankBound → (∀ X, (Ω.G X).LocallyCoversCube) → Ω.FamiliesOfExtensionInLowerCodim → Ω.SerreConditionOfExtensionInLowerCodim → Ω.ChartsOfExtensionForSmaller → Ω.StrictOfExtensionForSmaller → ∀ X, Ω.RelativeExtensionProperty X
end FamilyOfValuationSpaces
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies
