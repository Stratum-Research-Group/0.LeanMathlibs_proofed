import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le {Y : Scheme.{u}} (I : Y.IdealSheafData) (V : Y.Opens) (s : Γ(Y, V)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s ≤ V :=
  iSup_le fun _ => iSup_le fun h => iSup_le fun _ => h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.mul_mem_idealSections_mul {Y : Scheme.{u}} {I J : Y.IdealSheafData} {V : Y.Opens} {a b : Γ(Y, V)}
    (ha : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V) (hb : b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections J V) : a * b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (I * J) V := by
  intro W h
  rw [map_mul]
  exact Ideal.mul_mem_mul (ha W h) (hb W h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.le_nonvanishingLocus {Y : Scheme.{u}} (I : Y.IdealSheafData) (V : Y.Opens) (s : Γ(Y, V)) (O : Y.affineOpens)
    (hV : O.1 ≤ V) (h : I.ideal O = Ideal.span {Y.presheaf.map (homOfLE hV).op s}) : O.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s :=
  le_iSup_of_le O (le_iSup_of_le hV (le_iSup_of_le h le_rfl))

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE {Y : Scheme.{u}} {U V W : Y.Opens} (h1 : U ≤ V) (h2 : V ≤ W) (s : Γ(Y, W)) :
    Y.presheaf.map (homOfLE h1).op (Y.presheaf.map (homOfLE h2).op s) =
      Y.presheaf.map (homOfLE (h1.trans h2)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_eq_span_map_of_ideal_eq_span {Y : Scheme.{u}} (I : Y.IdealSheafData) {W D : Y.affineOpens} (h : D ≤ W)
    {a : Γ(Y, W.1)} (ha : I.ideal W = Ideal.span {a}) :
    I.ideal D = Ideal.span {Y.presheaf.map (homOfLE h).op a} := by
  rw [← I.map_ideal h, ha, Ideal.map_span, Set.image_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply {Y : Scheme.{u}} (I : Y.IdealSheafData) (n : ℕ) (W : Y.affineOpens) :
    (I ^ n).ideal W = I.ideal W ^ n := by
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.pow_pow_eq_pow_mul {Y : Scheme.{u}} (I : Y.IdealSheafData) (n k : ℕ) : (I ^ n) ^ k = I ^ (n * k) := by
  ext W : 2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply, pow_mul]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.isEffectiveCartier_pow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowIsEffectiveCartier.{u} := by
  intro W L hL n x
  obtain ⟨U, f, hx, hf, hU⟩ := hL x
  refine ⟨U, f ^ n, hx, pow_mem hf n, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply, hU, Ideal.span_singleton_pow]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
