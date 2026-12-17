import Desingularization.NormalizationInGenericFiber

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Desingularization.ResidueCharZero

theorem smoothGenericFibreBaseChange : SmoothGenericFibreBaseChange.{u} := by
  intro O O' _ _ _ _ _ hinj W h hsm
  unfold HasSmoothGenericFibre at hsm ⊢
  have hinj' : Function.Injective ((algebraMap O' (FractionRing O')).comp (algebraMap O O')) :=
    (IsFractionRing.injective O' (FractionRing O')).comp hinj
  let φ : FractionRing O →+* FractionRing O' := IsFractionRing.lift hinj'
  set q := Spec.map (CommRingCat.ofHom (algebraMap O O')) with hq
  set iO := Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))) with hiO
  set iO' := Spec.map (CommRingCat.ofHom (algebraMap O' (FractionRing O'))) with hiO'
  set j := Spec.map (CommRingCat.ofHom φ) with hj
  set f := pullback.snd h q with hf
  have hsq : iO' ≫ q = j ≫ iO := by
    rw [hq, hiO, hiO', hj, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    change algebraMap O' (FractionRing O') (algebraMap O O' x) = φ (algebraMap O (FractionRing O) x)
    exact (IsFractionRing.lift_algebraMap hinj' x).symm
  have hout : IsPullback (pullback.fst f iO' ≫ pullback.fst h q) (pullback.snd f iO') h (iO' ≫ q) :=
    (IsPullback.of_hasPullback f iO').paste_horiz (IsPullback.of_hasPullback h q)
  have hw : (pullback.fst f iO' ≫ pullback.fst h q) ≫ h = (pullback.snd f iO' ≫ j) ≫ iO := by
    rw [hout.w, Category.assoc, hsq]
  let ℓ : pullback f iO' ⟶ pullback h iO := pullback.lift _ _ hw
  have hℓ₁ : ℓ ≫ pullback.fst h iO = pullback.fst f iO' ≫ pullback.fst h q := pullback.lift_fst _ _ _
  have hℓ₂ : ℓ ≫ pullback.snd h iO = pullback.snd f iO' ≫ j := pullback.lift_snd _ _ _
  have hout' : IsPullback (ℓ ≫ pullback.fst h iO) (pullback.snd f iO') h (j ≫ iO) := by
    rw [hℓ₁, ← hsq]; exact hout
  have hsq' : IsPullback ℓ (pullback.snd f iO') (pullback.snd h iO) j :=
    IsPullback.of_right hout' hℓ₂ (IsPullback.of_hasPullback h iO)
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) hsq' hsm

end Desingularization.ResidueCharZero
