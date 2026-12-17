import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.HomogeneityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit {W : Scheme.{u}} (τ : Γ(W, ⊤)ˣ) (O : W.Opens) : Γ(W, O)ˣ :=
  Units.map ((W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom : Γ(W, ⊤) →* Γ(W, O)) τ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf {X W : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (pr act : W ⟶ X) (τ : Γ(W, ⊤)ˣ) : Prop :=
  ∀ U ∈ c.charts, ∃ h : act ⁻¹ᵁ U.1 = pr ⁻¹ᵁ U.1, IsAffineOpen (pr ⁻¹ᵁ U.1) ∧
    Function.Bijective (LaurentPolynomial.eval₂ (pr.app U.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ (pr ⁻¹ᵁ U.1))) ∧
    ∀ f : Γ(X, U.1), W.presheaf.map (homOfLE h.ge).op (act.app U.1 f) =
      LaurentPolynomial.eval₂ (pr.app U.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ (pr ⁻¹ᵁ U.1)) (c.coaction U f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.InvariantIdealsAreHomogeneous : Prop :=
  ∀ {X W : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (pr act : W ⟶ X) (τ : Γ(W, ⊤)ˣ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ →
    ∀ I : X.IdealSheafData, I.comap act = I.comap pr → c.IsHomogeneousIdeal I

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerAdmitsTorusAction (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr →
  ∀ (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {Y0 : Scheme.{u}} (q : Er.EE ⟶ Y0) (s0 : ℕ) (X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) (f : X0.V ⟶ Er.EE)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X0.V), c.IsAdmissible → c.IsWeightedOver Er q f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata X0 c →
    (∃ n : ℕ, (∀ x : X0.V, ringKrullDim (X0.V.presheaf.stalk x) ≤ n) ∧ 2 * (n + 1) + 1 ≤ X0.r0) →
  ∀ (I : X0.V.IdealSheafData), c.IsHomogeneousIdeal I →
  ∀ (L : ℕ) (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (J K : ∀ j, (T.level j).2.V.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K →
  ∀ (cs : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (T.level k).2.V) (j : ℕ), j < L → cs 0 = c →
    (∀ k ≤ j, (cs k).IsAdmissible ∧ (cs k).IsWeightedOver Er q (T.toBase k ≫ f) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata (T.level k).2 (cs k)) →
    (∀ k < j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant (cs k) (cs (k + 1)) (T.ν k)) →
    ∃ (W : Scheme.{u}) (pr act : W ⟶ (T.level j).2.V) (τ : Γ(W, ⊤)ˣ),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf (cs j) pr act τ ∧ (K j).comap act = (K j).comap pr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.centres_homogeneous_of_action {p : ℕ} [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerAdmitsTorusAction.{u} p) (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.InvariantIdealsAreHomogeneous.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerCentresAreHomogeneous.{u} p := by
  intro Tr hTr Er Y0 q s0 X0 f c hc hcu hcw hroom I hI L Θ D T J K hT cs j hj h0 hg hh
  obtain ⟨W, pr, act, τ, hact, hK⟩ :=
    hA Tr hTr Er q s0 X0 f c hc hcu hcw hroom I hI L Θ D T J K hT cs j hj h0 hg hh
  exact hH (cs j) pr act τ hact (K j) hK

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
