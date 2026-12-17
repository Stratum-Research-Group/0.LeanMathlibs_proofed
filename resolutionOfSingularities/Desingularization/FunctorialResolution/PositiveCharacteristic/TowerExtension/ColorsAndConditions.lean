import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColorImage (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {Bl : Scheme.{u}} (π : Bl ⟶ (R.tower V).Y j)
    (m : ℕ) : Set Bl :=
  {b | ∃ (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ) (e : (J V ξ h).blowupScheme) (φ : (J V ξ h).blowupScheme ⟶ Bl),
    φ ≫ π = (J V ξ h).proj ≫ R.localStageToStage V ξ ∧ e ∈ (J V ξ h).exceptional m ∧ φ e = b}

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {Bl : Scheme.{u}} (π : Bl ⟶ (R.tower V).Y j)
    (m : ℕ) : Set Bl :=
  closure (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColorImage R J V π m)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.residualColor (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {Bl : Scheme.{u}} (π : Bl ⟶ (R.tower V).Y j) :
    Set Bl :=
  closure (π ⁻¹' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) \ ⋃ m, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J V π m)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {Bl : Scheme.{u}} (π : Bl ⟶ (R.tower V).Y j)
    (n : ℕ) : Set Bl :=
  if s ≤ n ∧ (Nat.unpair (n - s)).1 = j then
    (if (Nat.unpair (n - s)).2 = 0 then _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.residualColor R J V π else _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J V π ((Nat.unpair (n - s)).2 - 1))
  else _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet π ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) ((R.tower V).B j n)

section
variable (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {Bl : Scheme.{u}} (π : Bl ⟶ (R.tower V).Y j)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_residual : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j 0) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.residualColor R J V π := by
  simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_exceptional (m : ℕ) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j (m + 1)) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J V π m := by
  simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_strictTransform (n : ℕ) (hn : ∀ m, n ≠ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π n = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet π ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) ((R.tower V).B j n) := by
  have : ¬ (s ≤ n ∧ (Nat.unpair (n - s)).1 = j) := by
    rintro ⟨h1, h2⟩
    apply hn (Nat.unpair (n - s)).2
    unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex
    rw [← h2, Nat.pair_unpair]
    omega
  simp only [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors, if_neg this]

end

section

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.GlobalCenterLocalizes : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ)
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R), J.IsCanonical → J.IsAdmissible → ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ),
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ h).center

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.GlobalCenterSmoothPullback : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ)
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R), J.IsCanonical → J.IsAdmissible → ∀ (V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V),
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.stageMap a j)

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.ExceptionalColorsPullback : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ)
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R), J.IsCanonical → J.IsAdmissible → ∀ (V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V)
    (BV BW : Scheme.{u}) (πV : BV ⟶ (R.tower V).Y j) (πW : BW ⟶ (R.tower W).Y j) (g : BW ⟶ BV),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong πV (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong πW (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W) → IsPullback g πW πV (R.stageMap a j) →
    ∀ m, g ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J V πV m = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J W πW m

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.NormalCrossingsOverGenericPoints : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ)
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R), J.IsCanonical → J.IsAdmissible → ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (Bl : Scheme.{u})
    (π : Bl ⟶ (R.tower V).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V) → ∀ (ξ : V.variety.X) (_ : R.IsGenericUnresolvedPoint V ξ) (b : Bl),
    (R.tower V).p j (π b) = ξ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt Bl (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π) (V.ideal.comap (π ≫ (R.tower V).p j)) b

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.SingularImageSubsetNonNormalCrossings : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ)
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), R.unresolvedLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.NonNormalCrossingsSubsetBoundary : Prop :=
  ∀ (k : Type u) [Field k] (s : ℕ) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
