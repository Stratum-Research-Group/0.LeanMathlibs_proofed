import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.CompositionAndGluingConditions
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.TruncatedCounts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite_comp {N B : Scheme.{u}} (X : ℕ → Scheme.{u}) (πs : ∀ t, X (t + 1) ⟶ X t) (ρ1 : X 1 ⟶ N)
    (F : N ⟶ B) (g : ∀ t, X t ⟶ B) (n : ℕ) (h1 : ρ1 ≫ F = g 1)
    (hs : ∀ t, 0 < t → t < n → πs t ≫ g t = g (t + 1)) : ∀ t, t < n → _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t ≫ F = g (t + 1)
  | 0, _ => h1
  | t + 1, ht => by
    change (πs (t + 1) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t) ≫ F = g (t + 1 + 1)
    rw [Category.assoc, towerComposite_comp X πs ρ1 F g n h1 hs t (by omega)]
    exact hs (t + 1) (by omega) ht

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.lt_of_lt_truncatedCount {n t i : ℕ} {mc : ℕ → ℕ} (h : i < _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc t) : i < mc t := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount at h
  split_ifs at h
  · exact h
  · exact absurd h (Nat.not_lt_zero _)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.lt_truncatedCount {n t i : ℕ} {mc : ℕ → ℕ} (ht : t ≤ n) (h : i < mc t) : i < _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc t := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount
  rw [if_pos ht]
  exact h

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exists_principal_of_localization_subalgebra {Y : Scheme.{u}} (S : Subalgebra Γ(Y, ⊤) (FractionRing Γ(Y, ⊤)))
    (Q : PrimeSpectrum (CommRingCat.of S)) {R' : CommRingCat.{u}} (g : Γ(Y, ⊤) ⟶ R')
    (ψ : Localization.AtPrime Q.asIdeal ≃+* R')
    (hψ : ∀ a, ψ (algebraMap (CommRingCat.of S) _ ((CommRingCat.ofHom (algebraMap Γ(Y, ⊤) S)).hom a)) = g.hom a)
    (I : Ideal Γ(Y, ⊤))
    (h : ∃ t ∈ nonZeroDivisors (Localization.AtPrime Q.asIdeal),
      I.map (algebraMap Γ(Y, ⊤) (Localization.AtPrime Q.asIdeal)) = Ideal.span {t}) :
    ∃ t' ∈ nonZeroDivisors R', I.map g.hom = Ideal.span {t'} := by
  have hc : (algebraMap (CommRingCat.of S) (Localization.AtPrime Q.asIdeal)).comp
      (CommRingCat.ofHom (algebraMap Γ(Y, ⊤) S)).hom = algebraMap Γ(Y, ⊤) (Localization.AtPrime Q.asIdeal) :=
    RingHom.ext fun a => (IsScalarTower.algebraMap_apply Γ(Y, ⊤) S (Localization.AtPrime Q.asIdeal) a).symm
  obtain ⟨t, ht1, ht2⟩ := h
  refine _root_.Desingularization.FunctorialResolution.LocalBlowupTower.principal_of_localization _ Q g ψ hψ I ht1 ?_
  rw [hc]
  exact ht2

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.TruncatedCounts
