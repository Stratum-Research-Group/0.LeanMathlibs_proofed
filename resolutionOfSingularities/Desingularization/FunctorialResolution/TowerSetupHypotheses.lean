import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

attribute [local instance] globalSectionsAlgebra

def TowerSetupHypotheses : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k) (w : W.scheme) (G : TowerSetup R W w),
    NormalizedBlowupSmoothAway k (K := FractionRing Γ(W.scheme, ⊤)) G.towerIdeal (singularLocusIdeal R W) ∧
    (∃ s ∈ G.towerIdeal, s ∈ nonZeroDivisors Γ(W.scheme, ⊤)) ∧ (∃ s ∈ singularLocusIdeal R W, s ∈ nonZeroDivisors Γ(W.scheme, ⊤))

end Desingularization.FunctorialResolution
