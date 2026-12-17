import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ComplementVanishingIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.GlobalExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.IdealNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.RealizationOfRecovery
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineRecovery
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData NNReal

universe u

section

variable {X : Scheme.{u}} {φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex X → ℝ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_finset_sup_lt_one (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (hbot : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊥ = 0) (t : Finset X.affineOpens)
    (h : ∀ U ∈ t, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1) < 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (t.sup fun U => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1) < 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sup_empty, hbot]; norm_num
  | insert a s ha ih =>
    rw [Finset.sup_insert, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_sup hφ]
    exact max_lt (h a (Finset.mem_insert_self _ _)) (ih fun U hU => h U (Finset.mem_insert_of_mem hU))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.finset_sup_complementVanishingIdeal_eq_top (t : Finset X.affineOpens) (ht : ⨆ i : t, (i.1 : X.affineOpens).1 = ⊤) :
    (t.sup fun U => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1) = ⊤ := by
  set S := t.sup fun U => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1 with hSdef
  have hsupp : ∀ x : X, x ∉ (S.support : Set X) := by
    intro x hx
    have hx' : x ∈ (⊤ : X.Opens) := trivial
    rw [← ht] at hx'
    obtain ⟨⟨U, hUt⟩, hxU⟩ := TopologicalSpace.Opens.mem_iSup.1 hx'
    have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1 ≤ S := Finset.le_sup (f := fun U : X.affineOpens => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1) hUt
    have h1 : x ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1).support : Set X) := support_antitone hle hx
    have h2 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1).support : Set X) = (U.1 : Set X)ᶜ := coe_support_vanishingIdeal _
    rw [h2] at h1
    exact h1 hxU
  have : S.support = ⊥ := by
    ext x
    exact ⟨fun h => absurd h (hsupp x), fun h => h.elim⟩
  exact (support_eq_bot_iff S).1 this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_affine_with_idealNorm_complement_one [CompactSpace X] (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (htop : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊤ = 1)
    (hbot : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊥ = 0) : ∃ U : X.affineOpens, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1) = 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_finset_affineOpens_iSup_eq_top (X := X)
  have hS : (t.sup fun U => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1) = ⊤ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.finset_sup_complementVanishingIdeal_eq_top t ht
  have hlt := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_finset_sup_lt_one hφ hbot t fun U _ => lt_of_le_of_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_le_one hφ _) (hcon U)
  rw [hS, htop] at hlt
  exact lt_irrefl _ hlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_pow_eq_one (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (htop : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊤ = 1) {N : X.IdealSheafData}
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ N = 1) (k : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (N ^ k) = 1 := by
  induction k with
  | zero => rw [pow_zero]; exact htop
  | succ k ih => rw [pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_mul hφ, ih, hN, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_le_of_le_on_affine [CompactSpace X] (hN : ∀ V : X.affineOpens, IsNoetherianRing Γ(X, V))
    (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (htop : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊤ = 1) {U : X.affineOpens} (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1) = 1)
    {A B : X.IdealSheafData} (h : A.ideal U ≤ B.ideal U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ B := by
  obtain ⟨k, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_pow_mul_le_of_le_on_affine_global hN U h
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_mono hφ hk
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_mul hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_pow_eq_one hφ htop hU k, one_mul] at this
  exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineRecovery
