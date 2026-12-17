import Desingularization.CubePatching.PointwiseToGerm
namespace Desingularization.SemistableReduction.GermFamilies
universe u v
structure GermFamily where
  Fr : Type v
  n : Fr → ℕ
  j : Fr → ℕ
  cod : Fr → ℕ → Prop
  cod_dim : ∀ X, cod X (n X + j X)
  G : Fr → Desingularization.Patching.PointwiseModelSystem.{u}
  noPrinc : ∀ X s a b q, ¬ (G X).Princ s a b q
namespace GermFamily
variable (Ω : GermFamily)
def WeakRelativeExtension (X : Ω.Fr) : Prop := ∀ (J a b : (Ω.G X).LogFunctionIndex ∅) (x' x : ℝ) (s₀ : (Ω.G X).Mod ∅), x' < x →
  (∀ w, (Ω.G X).lg a w - (Ω.G X).lg b w ≤ x →
    w ∈ interior ((Ω.G X).PS s₀ J ∩ (Ω.G X).PS s₀ a ∩ (Ω.G X).PS s₀ b)) →
  ∃ s : (Ω.G X).Mod ∅, (Ω.G X).PS s J = Set.univ ∧
    ∀ w, (Ω.G X).lg a w - (Ω.G X).lg b w ≤ x' → w ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus s s₀)
def WeakRelativeExtensionBelowCodim (X : Ω.Fr) (m : ℕ) : Prop := ∀ Y m', Ω.n Y = Ω.n X → m' + 1 = m → Ω.cod Y m' → Ω.WeakRelativeExtension Y
def WeakRelativeExtensionLexSmaller (X : Ω.Fr) (m : ℕ) : Prop :=
  ∀ Y, (Ω.n Y < Ω.n X ∨ (Ω.n Y = Ω.n X ∧ Ω.j Y < Ω.j X ∧ Ω.cod Y m)) → Ω.WeakRelativeExtension Y
def HasGluingSliceAndRankLe : Prop := ∀ X, (Ω.G X).GluingProperty ∧ (Ω.G X).SliceGluingProperty ∧ (Ω.G X).RationalRankLE (Ω.n X + Ω.j X)
def FamiliesOfBelowCodim : Prop := ∀ X m, Ω.cod X m → Ω.WeakRelativeExtensionBelowCodim X m → ∀ i, (Ω.G X).toGerm.PrincipalizesFamily i
def SerreSTwoOfBelowCodim : Prop := ∀ X m, Ω.cod X m → Ω.WeakRelativeExtensionBelowCodim X m → (Ω.G X).ExtensionByVariable
def ChartsOfLexSmaller : Prop := ∀ X m, Ω.cod X m → Ω.WeakRelativeExtensionLexSmaller X m → (Ω.G X).toGerm.HasLocalCharts
def StrictOfLexSmaller : Prop := ∀ X m, Ω.cod X m → Ω.WeakRelativeExtensionLexSmaller X m → (Ω.G X).IndependentValuesInterior
def WeakRelativeExtensionOfInduction : Prop := Ω.HasGluingSliceAndRankLe → (∀ X, (Ω.G X).LocalCubeCondition) → Ω.FamiliesOfBelowCodim → Ω.SerreSTwoOfBelowCodim → Ω.ChartsOfLexSmaller → Ω.StrictOfLexSmaller → ∀ X, Ω.WeakRelativeExtension X
end GermFamily
end Desingularization.SemistableReduction.GermFamilies
