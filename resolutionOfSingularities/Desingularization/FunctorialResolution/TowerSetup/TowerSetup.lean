import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
import Desingularization.FunctorialResolution.ProofSteps.LocalChainIngredients
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover.FrameVariables
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

noncomputable section

@[reducible] noncomputable def globalSectionsAlgebra {k : Type u} [Field k] (W : Desingularization.Functorial.Variety k) : Algebra k Γ(W.scheme, ⊤) :=
  (W.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra

attribute [local instance] globalSectionsAlgebra

set_option maxHeartbeats 1600000 in
structure TowerSetup {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) where
  isAffine : IsAffine W.scheme
  isGeneric : R.IsGenericSingularPoint W w
  towerIdeal : Ideal Γ(W.scheme, ⊤)
  towerIdeal_normalizes : IsNormalizedTowerCenter R W towerIdeal
  towerIdeal_canonical : ∀ Y : Desingularization.Functorial.Variety k, IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W, towerIdeal.map b₁.f.appTop.hom = towerIdeal.map b₂.f.appTop.hom
  idealExponent : ℕ
  singularExponent : ℕ
  one_le_idealExponent : 1 ≤ idealExponent
  one_le_singularExponent : 1 ≤ singularExponent
  reesData : BigradedData Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤))
  isRees : IsReesData reesData (towerIdeal ^ idealExponent * singularLocusIdeal R W ^ singularExponent) (singularLocusIdeal R W)
  frobeniusPower : ℕ
  jetOrder : ℕ
  isDomain_powerSubring : IsDomain (powerSubalgebra k reesData.baseIdeal frobeniusPower)
  jetSetup : @Desingularization.FunctorialResolution.JetTubes.JetSetup k _ Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) _ _ _ _ reesData frobeniusPower jetOrder isDomain_powerSubring
  jetTube : @Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeCover k _ Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) _ _ _ _ reesData frobeniusPower jetOrder isDomain_powerSubring jetSetup
  singularIdeal_eq_prime : singularLocusIdeal R W = (primeOfPoint W isAffine w).asIdeal
  jetIdeal_eq : jetSetup.groupoidIdeal = jetSetup.jetData.basisChangeIdeal k

def TowerSetupExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (V : Desingularization.Functorial.Variety k) (ξ : V.scheme), R.IsGenericSingularPoint V ξ →
    ∃ (W : Desingularization.Functorial.Variety k) (a : SmoothMorphism W V) (w : W.scheme) (_ : a.f w = ξ), Nonempty (TowerSetup R W w)

def ChainExistsOfTowerSetup : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k) (w : W.scheme) (G : TowerSetup R W w), IsCanonicalChainAt R W G.isAffine w G.towerIdeal

theorem localCanonicalChain_of_setup (hS : TowerSetupExists.{u}) (hC : ChainExistsOfTowerSetup.{u}) : LocalCanonicalChainsExist.{u} := by
  intro k _ _ p _ _ j R V ξ hξ
  obtain ⟨W, a, w, hw, ⟨G⟩⟩ := hS k p j R V ξ hξ
  exact ⟨W, G.isAffine, a, w, hw, G.towerIdeal, hC k p j R W w G⟩

theorem chains_from_ingredients_of_setup_and_chain (hS : Desingularization.FunctorialResolution.ProofSteps.LocalChainIngredients.{u} → TowerSetupExists.{u}) (hC : Desingularization.FunctorialResolution.ProofSteps.LocalChainIngredients.{u} → ChainExistsOfTowerSetup.{u}) :
    Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  intro hI
  exact localCanonicalChain_of_setup (hS hI) (hC hI)

end

end Desingularization.FunctorialResolution
