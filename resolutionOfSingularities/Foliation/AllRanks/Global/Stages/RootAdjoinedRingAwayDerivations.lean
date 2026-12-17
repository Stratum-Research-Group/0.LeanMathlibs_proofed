import Foliation.AllRanks.Global.Stages.MoveTransformsByKind
import Foliation.AllRanks.Global.Stages.AdjoinRootBaseChange
import Foliation.AllRanks.Global.Stages.StageDatumRestriction
import ResolutionCharZero.ForMathlib.Derivation

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway

open Foliation.AllRanks.Resolution Foliation.AllRanks.Global.Stages Polynomial

universe u

section tools

theorem leibniz_eq_zero_of_isLocalization {A L B : Type*} [CommRing A] [CommRing L] [CommRing B] [Algebra A L]
    (S : Submonoid A) [IsLocalization S L] (φ : L →+* B) (d : L → B)
    (hmul : ∀ a b, d (a * b) = φ a * d b + φ b * d a) (hA : ∀ a, d (algebraMap A L a) = 0) (y : L) :
    d y = 0 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S y
  have key := IsLocalization.mk'_spec L a s
  have hl := hmul (IsLocalization.mk' L a s) (algebraMap A L (s : A))
  rw [key, hA a, hA (s : A), mul_zero, zero_add] at hl
  have hs : IsUnit (φ (algebraMap A L s)) := (IsLocalization.map_units L s).map φ
  exact (hs.mul_right_eq_zero).mp hl.symm

theorem adjoinRoot_ringHom_ext {R B : Type*} [CommRing R] [CommRing B] {f : R[X]} (g1 g2 : AdjoinRoot f →+* B)
    (h1 : ∀ a, g1 (AdjoinRoot.of f a) = g2 (AdjoinRoot.of f a))
    (h2 : g1 (AdjoinRoot.root f) = g2 (AdjoinRoot.root f)) : g1 = g2 := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    exact h1 a
  · exact h2

theorem ringHom_ext_of_base {A : Type*} [CommRing A] (h : A) (n : ℕ) (F : Localization.Away h) {B : Type*} [CommRing B]
    (g1 g2 : RootAdjoinedRing n F →+* B)
    (hA : ∀ a, g1 (algebraMap _ (RootAdjoinedRing n F) (algebraMap A (Localization.Away h) a)) =
      g2 (algebraMap _ (RootAdjoinedRing n F) (algebraMap A (Localization.Away h) a)))
    (hs : g1 (adjoinedRoot n F) = g2 (adjoinedRoot n F)) : g1 = g2 := by
  have hL : (g1.comp (AdjoinRoot.of _)) = (g2.comp (AdjoinRoot.of _)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    ext a
    exact hA a
  exact Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway.adjoinRoot_ringHom_ext g1 g2 (fun a => by
    have := congrArg (fun k : Localization.Away h →+* B => k a) hL
    exact this) hs

theorem leibniz_eq_zero {A : Type*} [CommRing A] (h : A) (n : ℕ) (hn : 1 ≤ n) (F : Localization.Away h)
    {B : Type*} [CommRing B] (φ : RootAdjoinedRing n F →+* B) (d : RootAdjoinedRing n F → B)
    (hadd : ∀ a b, d (a + b) = d a + d b) (hmul : ∀ a b, d (a * b) = φ a * d b + φ b * d a)
    (hA : ∀ a, d (algebraMap _ (RootAdjoinedRing n F) (algebraMap A (Localization.Away h) a)) = 0)
    (hu : IsUnit ((n : B) * φ (adjoinedRoot n F) ^ (n - 1))) : ∀ m, d m = 0 :=
  Foliation.AllRanks.Global.Stages.rootAdjoinedRing_leibniz_eq_zero n F hn φ d hadd hmul (fun f => Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway.leibniz_eq_zero_of_isLocalization (Submonoid.powers h)
    (φ.comp (algebraMap _ (RootAdjoinedRing n F))) (fun a => d (algebraMap _ (RootAdjoinedRing n F) a))
    (fun a b => by simp only [_root_.map_mul, RingHom.comp_apply]; exact hmul _ _) hA f) hu

theorem exists_intDerivation_localizationAway {A : Type*} [CommRing A] (x : A) (D : IntDerivation A) :
    ∃ D' : IntDerivation (Localization.Away x), ∀ a, D' (algebraMap A _ a) = algebraMap A _ (D a) := by
  let _i : Algebra ℤ (Localization.Away x) := Ring.toIntAlgebra _
  have _t : IsScalarTower ℤ A (Localization.Away x) := IsScalarTower.of_algebraMap_eq (fun n => by simp)
  let D0 := D.localizationMap (S' := Localization.Away x) (Submonoid.powers x)
  refine ⟨Presentation.derivationOfLeibniz (fun y => D0.toFun y) (fun a b => D0.map_add' a b)
    (fun a b => D0.leibniz' a b), fun a => ?_⟩
  exact Derivation.localizationMap_algebraMap D (Submonoid.powers x) a

theorem intDerivation_comp_eq_sum_of_base {A : Type*} [CommRing A] (h : A) (n : ℕ) (hn : 1 ≤ n) (F : Localization.Away h)
    {B : Type*} [CommRing B] (φ : RootAdjoinedRing n F →+* B) {r : ℕ} (E : IntDerivation B) (Ds : Fin r → IntDerivation (RootAdjoinedRing n F)) (c : Fin r → B)
    (hA : ∀ a, E (φ (algebraMap _ (RootAdjoinedRing n F) (algebraMap A (Localization.Away h) a))) =
      ∑ j, c j * φ (Ds j (algebraMap _ (RootAdjoinedRing n F) (algebraMap A (Localization.Away h) a))))
    (hu : IsUnit ((n : B) * φ (adjoinedRoot n F) ^ (n - 1))) : ∀ x, E (φ x) = ∑ j, c j * φ (Ds j x) := by
  intro x
  have key := Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway.leibniz_eq_zero h n hn F φ (fun x => E (φ x) - ∑ j, c j * φ (Ds j x))
    (fun a b => by simp only [_root_.map_add, Finset.sum_add_distrib, mul_add]; ring)
    (fun a b => by
      have hs : ∑ j, c j * φ (Ds j (a * b)) = φ a * ∑ j, c j * φ (Ds j b) + φ b * ∑ j, c j * φ (Ds j a) := by
        simp only [Derivation.leibniz, smul_eq_mul, _root_.map_add, _root_.map_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl (fun j _ => by ring)
      simp only [_root_.map_mul]
      rw [hs, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring)
    (fun a => sub_eq_zero.mpr (hA a)) hu x
  exact sub_eq_zero.mp key

theorem intDerivation_comp_eq_of_base {A : Type*} [CommRing A] (h : A) (n : ℕ) (hn : 1 ≤ n) (F : Localization.Away h)
    {B : Type*} [CommRing B] (φ : RootAdjoinedRing n F →+* B) (E : IntDerivation B) (Dx : IntDerivation (RootAdjoinedRing n F))
    (hA : ∀ a, E (φ (algebraMap _ (RootAdjoinedRing n F) (algebraMap A (Localization.Away h) a))) =
      φ (Dx (algebraMap _ (RootAdjoinedRing n F) (algebraMap A (Localization.Away h) a))))
    (hu : IsUnit ((n : B) * φ (adjoinedRoot n F) ^ (n - 1))) : ∀ x, E (φ x) = φ (Dx x) := by
  intro x
  have key := Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway.leibniz_eq_zero h n hn F φ (fun x => E (φ x) - φ (Dx x))
    (fun a b => by simp only [_root_.map_add]; ring)
    (fun a b => by simp only [_root_.map_mul, Derivation.leibniz, smul_eq_mul, _root_.map_add]; ring)
    (fun a => sub_eq_zero.mpr (hA a)) hu x
  exact sub_eq_zero.mp key

end tools

end Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway

end
