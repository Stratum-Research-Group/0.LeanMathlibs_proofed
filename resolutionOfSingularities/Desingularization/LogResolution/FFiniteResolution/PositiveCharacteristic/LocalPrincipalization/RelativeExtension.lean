import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.PointwiseTowerGerms
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables
universe u v
structure FrameFamily where
  Fr : Type v
  n : Fr → ℕ
  j : Fr → ℕ
  cod : Fr → ℕ → Prop
  cod_dim : ∀ X, cod X (n X + j X)
  G : Fr → PointwiseTower.{u}
  noPrinc : ∀ X s a b q, ¬ (G X).Princ s a b q
  adm : Fr → Prop
namespace FrameFamily
variable (Ω : FrameFamily)
def HasRelativeExtension (X : Ω.Fr) : Prop := ∀ (J a b : (Ω.G X).LogFunctionIndex ∅) (x' x : ℝ) (s₀ : (Ω.G X).Mod ∅), x' < x →
  (∀ w, (Ω.G X).lg a w - (Ω.G X).lg b w ≤ x →
    w ∈ interior ((Ω.G X).PS s₀ J ∩ (Ω.G X).PS s₀ a ∩ (Ω.G X).PS s₀ b)) →
  ∃ s : (Ω.G X).Mod ∅, (Ω.G X).PS s J = Set.univ ∧
    ∀ w, (Ω.G X).lg a w - (Ω.G X).lg b w ≤ x' → w ∈ interior (PointwiseTower.equivalenceLocus s s₀)
def HasRelativeExtensionOnIrrationalWall (X : Ω.Fr) : Prop := ∀ (a₀ b₀ : (Ω.G X).LogFunctionIndex ∅) (x₀ : ℝ), Irrational x₀ →
  ∀ (J a b : (Ω.G X).LogFunctionIndex ∅) (x' x : ℝ) (s₀ : (Ω.G X).Mod ∅), x' < x →
  (∀ w, (Ω.G X).lg a₀ w - (Ω.G X).lg b₀ w = x₀ → (Ω.G X).lg a w - (Ω.G X).lg b w ≤ x →
    w ∈ interior ((Ω.G X).PS s₀ J ∩ (Ω.G X).PS s₀ a ∩ (Ω.G X).PS s₀ b)) →
  ∃ s : (Ω.G X).Mod ∅, ∀ w, (Ω.G X).lg a₀ w - (Ω.G X).lg b₀ w = x₀ → w ∈ interior ((Ω.G X).PS s J) ∧
    ((Ω.G X).lg a w - (Ω.G X).lg b w ≤ x' → w ∈ interior (PointwiseTower.equivalenceLocus s s₀))
def RelativeExtensionInLowerCodim (X : Ω.Fr) (m : ℕ) : Prop := ∀ Y m', Ω.n Y = Ω.n X → m' + 1 = m → Ω.cod Y m' → Ω.HasRelativeExtension Y
def RelativeExtensionForSmallerInvariants (X : Ω.Fr) (m : ℕ) : Prop :=
  ∀ Y, (Ω.n Y < Ω.n X ∨ (Ω.n Y = Ω.n X ∧ Ω.j Y + 1 < Ω.j X ∧ Ω.cod Y m)) → Ω.HasRelativeExtension Y
def SatisfiesGluingSlicingRank : Prop := ∀ X, (Ω.G X).GluingProperty ∧ (Ω.G X).SliceGluing ∧ (Ω.G X).RationalRankLe (Ω.n X + Ω.j X)
def FamilyOfRelativeExtensionInLowerCodim : Prop := ∀ X m, Ω.cod X m → Ω.RelativeExtensionInLowerCodim X m → ∀ i, (Ω.G X).toGerm.ResolutionFamilyProperty i
def SerreConditionTwoOfRelativeExtensionInLowerCodim : Prop := ∀ X m, Ω.cod X m → Ω.RelativeExtensionInLowerCodim X m → (Ω.G X).InterpolationAlongAdjoinedVariable
def ChartsOfRelativeExtensionForSmaller : Prop := ∀ X m, Ω.adm X → Ω.cod X m → Ω.RelativeExtensionForSmallerInvariants X m → (Ω.G X).toGerm.HasChartsAtIrrationalPoints
def StrictOfRelativeExtensionForSmaller : Prop := ∀ X m, Ω.cod X m → Ω.RelativeExtensionForSmallerInvariants X m → (Ω.G X).InteriorModelOfIndependentValues
def RelativeExtensionOfIrrationalWall : Prop := ∀ X m, Ω.cod X m →
  (∀ Y, Ω.adm Y → Ω.n Y = Ω.n X → Ω.j Y = Ω.j X + 1 → Ω.cod Y m → Ω.HasRelativeExtensionOnIrrationalWall Y) → Ω.HasRelativeExtension X
def RelativeExtensionInductionPrinciple : Prop := Ω.SatisfiesGluingSlicingRank → (∀ X, Ω.adm X → (Ω.G X).LocalCubeCharts) → Ω.FamilyOfRelativeExtensionInLowerCodim → Ω.SerreConditionTwoOfRelativeExtensionInLowerCodim → Ω.ChartsOfRelativeExtensionForSmaller → Ω.StrictOfRelativeExtensionForSmaller →
  Ω.RelativeExtensionOfIrrationalWall → ∀ X, Ω.HasRelativeExtension X
end FrameFamily
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables
