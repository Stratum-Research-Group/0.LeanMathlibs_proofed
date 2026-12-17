import Desingularization.FunctorialResolution.TowerSetupHypotheses
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SetupOverBase

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

attribute [local instance] globalSectionsAlgebra in
def TowerNormalizedBlowupSmoothOff : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k), IsAffine W.scheme → ∀ 𝔞 : Ideal Γ(W.scheme, ⊤), IsNormalizedTowerCenter R W 𝔞 →
    NormalizedBlowupSmoothAway k (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 (singularLocusIdeal R W)

attribute [local instance] globalSectionsAlgebra in
def TowerIdealsHaveNonZeroDivisors : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k), IsAffine W.scheme → ∀ 𝔞 : Ideal Γ(W.scheme, ⊤), IsNormalizedTowerCenter R W 𝔞 →
    (∃ s ∈ 𝔞, s ∈ nonZeroDivisors Γ(W.scheme, ⊤)) ∧ (∃ s ∈ singularLocusIdeal R W, s ∈ nonZeroDivisors Γ(W.scheme, ⊤))

end Desingularization.FunctorialResolution.SetupOverBase
