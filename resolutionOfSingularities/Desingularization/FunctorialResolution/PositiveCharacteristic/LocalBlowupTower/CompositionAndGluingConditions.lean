import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InvariantLocalIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.CompositionAndGluingConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsGluedChartTower {A : Type u} [CommRing A] (n : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing A))
    (par : ℕ → ℕ → ℕ × ℕ) (C : ℕ → ℕ → Subalgebra A (FractionRing A)) (X : ℕ → Scheme.{u})
    (πs : ∀ t, X (t + 1) ⟶ X t) (nn : ∀ t, (X t).IdealSheafData)
    (e : ∀ t i, i < mc t → (Spec (CommRingCat.of (C t i)) ⟶ X t)) (q : ∀ t, X t ⟶ Spec (CommRingCat.of A)) :
    Prop :=
  _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (q 1) (_root_.Desingularization.FunctorialResolution.Ingredients.specIdealSheafOfIdeal (Ideal.span {a : A | algebraMap A (FractionRing A) a ∈ gens 0 0})) ∧
  (∀ t, 0 < t → t ≤ n →
    (∀ i (hi : i < mc t), IsOpenImmersion (e t i hi)) ∧
    (∀ x : X t, ∃ i, ∃ hi : i < mc t, x ∈ Set.range (e t i hi).base) ∧
    ∀ i (hi : i < mc t), e t i hi ≫ q t = Spec.map (CommRingCat.ofHom (algebraMap A (C t i)))) ∧
  ∀ t, 0 < t → t < n →
    _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (πs t) (nn t) ∧ πs t ≫ q t = q (t + 1) ∧
    (∀ i (hi : i < mc t), (nn t).comap (e t i hi) =
      _root_.Desingularization.FunctorialResolution.Ingredients.specIdealSheafOfIdeal (Ideal.span (((↑) : C t i → FractionRing A) ⁻¹' {g | g ∈ gens t i}))) ∧
    ∀ i (hi : i < mc (t + 1)), ∃ (h : C t (par t i).1 ≤ C (t + 1) i) (hp : (par t i).1 < mc t),
      e (t + 1) i hi ≫ πs t = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h)) ≫ e t (par t i).1 hp

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount (n : ℕ) (mc : ℕ → ℕ) : ℕ → ℕ := fun t => if t ≤ n then mc t else 0

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite {N : Scheme.{u}} (X : ℕ → Scheme.{u}) (πs : ∀ t, X (t + 1) ⟶ X t) (ρ1 : X 1 ⟶ N) :
    ∀ t, X (t + 1) ⟶ N
  | 0 => ρ1
  | t + 1 => πs (t + 1) ≫ towerComposite X πs ρ1 t

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal {N : Scheme.{u}} (X : ℕ → Scheme.{u}) (πs : ∀ t, X (t + 1) ⟶ X t) (ρ1 : X 1 ⟶ N)
    (B : N.IdealSheafData) (nn : ∀ t, (X t).IdealSheafData) (d : ℕ → ℕ) : ℕ → N.IdealSheafData
  | 0 => B
  | t + 1 => _root_.Desingularization.FunctorialResolution.Composition.composedIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t) (towerPushforwardIdeal X πs ρ1 B nn d t) (nn (t + 1)) (d t)

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ChartTowerGluingExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [IsReduced A] [Algebra k A]
    [Algebra.FiniteType k A] (n : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ)
    (C : ℕ → ℕ → Subalgebra A (FractionRing A)),
    (∀ i, C 0 i = ⊥) →
    (∀ t i, C (t + 1) i = _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C t (par t i).1 : Set (FractionRing A)) {g | g ∈ gens t (par t i).1}
      ((gens t (par t i).1).getD (par t i).2 1)) →
    0 < n → mc 0 = 1 →
    (∀ t < n, ∀ i < mc (t + 1), (par t i).1 < mc t ∧ (par t i).2 < (gens t (par t i).1).length) →
    (∀ t < n, ∀ i < mc t, ∀ l < (gens t i).length, ∃ i' < mc (t + 1), par t i' = (i, l)) →
    (∀ t < n, ∀ i < mc t, gens t i ≠ [] ∧ ∀ g ∈ gens t i, g ∈ C t i ∧ g ∈ nonZeroDivisors (FractionRing A)) →
    (∀ g ∈ gens 0 0, ∃ a : A, algebraMap A (FractionRing A) a = g) →
    (∀ t < n, ∀ i < mc t, ∀ i' < mc t,
      Submodule.span (Algebra.adjoin A ((C t i : Set (FractionRing A)) ∪ C t i')) {g | g ∈ gens t i} =
        Submodule.span (Algebra.adjoin A ((C t i : Set (FractionRing A)) ∪ C t i')) {g | g ∈ gens t i'}) →
    ∃ (X : ℕ → Scheme.{u}) (πs : ∀ t, X (t + 1) ⟶ X t) (nn : ∀ t, (X t).IdealSheafData)
      (e : ∀ t i, i < _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc t → (Spec (CommRingCat.of (C t i)) ⟶ X t))
      (q : ∀ t, X t ⟶ Spec (CommRingCat.of A)),
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsGluedChartTower n (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc) gens par C X πs nn e q

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.NormalizedBlowupsCompose : Prop :=
  ∀ (N : Scheme.{u}) [IsNoetherian N] (L B IS B0 : N.IdealSheafData) (M n : ℕ) (X : ℕ → Scheme.{u})
    (πs : ∀ t, X (t + 1) ⟶ X t) (nn : ∀ t, (X t).IdealSheafData) (ρ1 : X 1 ⟶ N) (eS : ℕ),
    _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalScheme N → _root_.Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor L → B ≤ IS → IsNowhereDense (B.support : Set N) →
    B = L ^ M * B0 → (B0.support : Set N) ⊆ IS.support → _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup ρ1 B → 0 < n →
    (∀ t, t + 1 < n → _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (πs (t + 1)) (nn (t + 1)) ∧ (IS.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t)) ^ eS ≤ nn (t + 1)) →
    ∃ d : ℕ → ℕ, _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 (n - 1)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d (n - 1)) ∧
      ∃ (n' : ℕ) (KK₀ : N.IdealSheafData), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d (n - 1) = L ^ n' * KK₀ ∧ (0 < n' → 0 < M) ∧
        (KK₀.support : Set N) ⊆ IS.support

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.PushforwardIdealInvariant : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X) (𝔞 : Ideal Γ(W.variety.X, ⊤)) (n : ℕ)
    (mc : ℕ → ℕ)
    (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ)),
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsChartChain R W hW w 𝔞 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W) n mc gens par col NC →
    ∀ (X : ℕ → Scheme.{u}) (πs : ∀ t, X (t + 1) ⟶ X t) (nn : ∀ t, (X t).IdealSheafData)
      (e : ∀ t i, i < _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc t → (Spec (CommRingCat.of (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par t i)) ⟶ X t))
      (q : ∀ t, X t ⟶ Spec (CommRingCat.of Γ(W.variety.X, ⊤))),
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsGluedChartTower n (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc) gens par (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) X πs nn e q →
    ∀ (Nj : Scheme.{u}) (ν : Nj ⟶ (R.tower W).Y j), IsFinite ν → _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalScheme Nj →
      _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ν ≫ (R.tower W).p j) (Scheme.IdealSheafData.ofIdealTop 𝔞) →
    ∀ ρ1 : X 1 ⟶ Nj, ρ1 ≫ ν ≫ (R.tower W).p j ≫ (@Scheme.isoSpec W.variety.X hW).hom = q 1 →
    ∀ (d : ℕ → ℕ) (t : ℕ), _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localizedPushforwardIdeal R W w ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {a : Γ(W.variety.X, ⊤) |
        algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a ∈ gens 0 0})).comap (ν ≫ (R.tower W).p j)) nn d (n - 1)) t)

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.CompositionAndGluingConditions
