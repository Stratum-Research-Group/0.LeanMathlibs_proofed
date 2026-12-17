import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.NormalizedBlowupComposition.ProperSupport
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.CompositionAndGluingConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupComposition.CompositionStep
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.NormalizedBlowupsCompose
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal_congr {N : Scheme.{u}} (X : ℕ → Scheme.{u}) (πs : ∀ t, X (t + 1) ⟶ X t) (ρ1 : X 1 ⟶ N)
    (B : N.IdealSheafData) (nn : ∀ t, (X t).IdealSheafData) (d d' : ℕ → ℕ) :
    ∀ m, (∀ t < m, d t = d' t) → _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d m = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d' m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    show _root_.Desingularization.FunctorialResolution.Composition.composedIdeal _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d m) _ (d m) = _root_.Desingularization.FunctorialResolution.Composition.composedIdeal _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d' m) _ (d' m)
    rw [ih (fun t ht => h t (by omega)), h m (by omega)]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalized_blowups_compose_of_factorization (N : Scheme.{u}) [IsNoetherian N] (L B IS B0 : N.IdealSheafData) (M n : ℕ)
    (X : ℕ → Scheme.{u}) (πs : ∀ t, X (t + 1) ⟶ X t) (nn : ∀ t, (X t).IdealSheafData) (ρ1 : X 1 ⟶ N) (eS : ℕ)
    (hnor : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalScheme N) (hL : _root_.Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor L) (hBIS : B ≤ IS)
    (hBnd : IsNowhereDense (B.support : Set N)) (hB : B = L ^ M * B0) (hB0 : (B0.support : Set N) ⊆ IS.support)
    (hρ1 : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup ρ1 B)
    (hstep : ∀ t, t + 1 < n → _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (πs (t + 1)) (nn (t + 1)) ∧ (IS.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t)) ^ eS ≤ nn (t + 1)) :
    ∀ m, m < n → ∃ d : ℕ → ℕ, _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 m) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d m) ∧
      IsNowhereDense ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d m).support : Set N) ∧
      (∃ (a : ℕ) (K0 : N.IdealSheafData), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d m = L ^ a * K0 ∧ (0 < a → 0 < M) ∧
        (K0.support : Set N) ⊆ IS.support) ∧
      ∀ z : X (m + 1), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 m z ∈ (IS.support : Set N) →
        _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 m z ∈ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d m).support : Set N) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun _ => 0, hρ1, hBnd, ⟨M, B0, hB, id, hB0⟩, fun z hz => _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_of_le hBIS hz⟩
  | succ m ih =>
    intro hm
    obtain ⟨d, h1, h2, ⟨a, K0, h3, h4, h5⟩, h6⟩ := ih (by omega)
    obtain ⟨hπ, hJ⟩ := hstep m hm
    obtain ⟨D₀, hD₀⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupComposition.composition_step L IS _ K0 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 m) (πs (m + 1)) (nn (m + 1)) a eS
      hnor hL h1 h2 h3 h5 h6 hπ hJ
    obtain ⟨hD0, k1, k2, ⟨K0', k3, k4⟩, k5⟩ := hD₀ D₀ le_rfl
    let d' : ℕ → ℕ := fun t => if t = m then D₀ else d t
    have hc : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d' m = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d m :=
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal_congr X πs ρ1 B nn d' d m (fun t ht => by simp only [d']; exact if_neg (by omega))
    have hK : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d' (m + 1) =
        _root_.Desingularization.FunctorialResolution.Composition.composedIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 m) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d m) (nn (m + 1)) D₀ := by
      show _root_.Desingularization.FunctorialResolution.Composition.composedIdeal _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d' m) _ (d' m) = _
      rw [hc]
      simp [d']
    have hr : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 (m + 1) = πs (m + 1) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 m := rfl
    refine ⟨d', ?_, ?_, ⟨a * D₀, K0', ?_, ?_, k4⟩, ?_⟩
    · rw [hK, hr]; exact k1
    · rw [hK]; exact k2
    · rw [hK]; exact k3
    · intro h
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · simp [h0] at h
      · exact h4 h0
    · intro z hz
      rw [hr, Scheme.Hom.comp_apply] at hz ⊢
      rw [hK]
      exact k5 z hz

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalized_blowups_compose : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.NormalizedBlowupsCompose.{u} := by
  intro N _ L B IS B0 M n X πs nn ρ1 eS hnor hL hBIS hBnd hB hB0 hρ1 hn hstep
  obtain ⟨d, h1, -, ⟨a, K0, h3, h4, h5⟩, -⟩ :=
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalized_blowups_compose_of_factorization N L B IS B0 M n X πs nn ρ1 eS hnor hL hBIS hBnd hB hB0 hρ1 hstep (n - 1) (by omega)
  exact ⟨d, h1, a, K0, h3, h4, h5⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.NormalizedBlowupsCompose
