import Desingularization.FunctorialResolution.CanonicalBlowupTower.IdealSheafExtensionality
import Desingularization.FunctorialResolution.CanonicalBlowupTower.IsoLocus
import Desingularization.FunctorialResolution.CanonicalBlowupTower.MaximalPoints
import Desingularization.FunctorialResolution.CanonicalBlowupTower.NormalizedBlowupsIso
import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.NormalizedBlowupsUnderSmoothBaseChange
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.NormalizedBlowupsUnderBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isNormalizedBlowup_base_change_specStalk (hBC : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupLocalBaseChange.{u}) {Y W Z Z' V : Scheme.{u}} [IsLocallyNoetherian Z] (y : Y) (f : Y ⟶ W)
    [Smooth f] {h : Z ⟶ W} {g : Z' ⟶ Z} {u' : Z' ⟶ Spec (Y.presheaf.stalk y)}
    (sq : IsPullback g u' h (Y.fromSpecStalk y ≫ f)) {π : V ⟶ Z} {I : Z.IdealSheafData} (hπ : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π I) :
    _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (pullback.snd π g) (I.comap g) := by
  have : Smooth (pullback.fst h f) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback h f).flip ‹Smooth f›
  have : IsLocallyNoetherian (pullback h f) := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst h f)
  have h1 : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (pullback.snd π (pullback.fst h f)) (I.comap (pullback.fst h f)) :=
    _root_.Desingularization.FunctorialResolution.normalizedBlowup_smooth_base_change _ _ _ π I (pullback.fst h f) hπ
  let g'' : Z' ⟶ pullback h f := pullback.lift g (u' ≫ Y.fromSpecStalk y) (by rw [sq.w, Category.assoc])
  have hg : g'' ≫ pullback.fst h f = g := pullback.lift_fst _ _ _
  have hg2 : g'' ≫ pullback.snd h f = u' ≫ Y.fromSpecStalk y := pullback.lift_snd _ _ _
  have t1 : IsPullback u' (g'' ≫ pullback.fst h f) (Y.fromSpecStalk y ≫ f) h := by
    rw [hg]; exact sq.flip
  have sq2 : IsPullback g'' u' (pullback.snd h f) (Y.fromSpecStalk y) :=
    (IsPullback.of_bot t1 hg2.symm (IsPullback.of_hasPullback h f).flip).flip
  have h2 := (hBC Y (pullback h f) Z' y (pullback.snd h f) g'' u' sq2).1 _ _ _ h1
  rw [← Scheme.IdealSheafData.comap_comp, hg] at h2
  have sqV : IsPullback (pullback.fst (pullback.snd π (pullback.fst h f)) g'' ≫ pullback.fst π (pullback.fst h f))
      (pullback.snd (pullback.snd π (pullback.fst h f)) g'') π g := by
    rw [← hg]; exact (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)
  have h3 := _root_.Desingularization.FunctorialResolution.NormalizedTower.isNormalizedBlowup_iso_comp sqV.isoPullback.symm h2
  rwa [Iso.symm_hom, IsPullback.isoPullback_inv_snd] at h3

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.normalized_blowups_iso {S T Na Nb Xa Xb : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] (tS : T ⟶ S)
    [IsSeparated tS] (V : S.Opens) [IsIso (tS ∣_ V)] (hV : ∀ s : S, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint s → s ∈ V)
    (νa : Na ⟶ T) (νb : Nb ⟶ T) [IsFinite νb] (ρa : Xa ⟶ Na) (ρb : Xb ⟶ Nb)
    {I J : S.IdealSheafData} (nNa : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (νa ≫ tS) I) (nNb : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (νb ≫ tS) I)
    (nXa : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ρa ≫ νa ≫ tS) J) (nXb : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ρb ≫ νb ≫ tS) J) :
    ∃ (eN : Na ≅ Nb) (eX : Xa ≅ Xb), eN.hom ≫ νb = νa ∧ eX.hom ≫ ρb = ρa ≫ eN.hom := by
  obtain ⟨eN, heN⟩ := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.normalizedBlowup_unique nNa nNb
  have : IsReduced Na := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isReduced_of_isNormal (_root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isNormal_of_isNormalizedBlowup nNa)
  have : IsLocallyNoetherian Na := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isLocallyNoetherian_of_isNormalizedBlowup nNa
  have h1 : eN.hom ≫ νb = νa := by
    refine (_root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.hom_eq_of_isMaximalPoint tS V (g₁ := νa) (g₂ := eN.hom ≫ νb) (by rw [Category.assoc, heN]) ?_).symm
    intro x hx
    exact hV _ (_root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isMaximalPoint_of_isNormalizedBlowup nNa hx)
  obtain ⟨eX, heX⟩ := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.normalizedBlowup_unique nXa nXb
  obtain ⟨D, hDi, hDm⟩ := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.exists_iso_locus_of_isNormalizedBlowup nNb
  have : IsReduced Xa := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isReduced_of_isNormal (_root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isNormal_of_isNormalizedBlowup nXa)
  have : IsLocallyNoetherian Xa := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isLocallyNoetherian_of_isNormalizedBlowup nXa
  have E : (eX.hom ≫ ρb) ≫ νb ≫ tS = ρa ≫ νa ≫ tS := by rw [Category.assoc, heX]
  have h2 : eX.hom ≫ ρb = ρa ≫ eN.hom := by
    refine _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.hom_eq_of_isMaximalPoint (νb ≫ tS) D (by rw [E, Category.assoc, reassoc_of% h1]) ?_
    intro x hx
    refine hDm _ ?_ ⟨(eX.hom ≫ ρb) x, ?_⟩
    · rw [E]; exact _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isMaximalPoint_of_isNormalizedBlowup nXa hx
    · rw [← Scheme.Hom.comp_apply]
  exact ⟨eN, eX, h1, h2⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.NormalizedBlowupsUnderBaseChange
