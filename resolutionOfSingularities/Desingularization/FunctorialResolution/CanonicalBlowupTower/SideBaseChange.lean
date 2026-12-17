import Desingularization.FunctorialResolution.CanonicalBlowupTower.MaximalPoints
import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.FunctorialResolution.FunctorialBlowupTower.FaithfullyFlatLocalMaps
import Desingularization.FunctorialResolution.NormalizedBlowupsUnderSmoothBaseChange
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.CanonicalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.LocalBlowupTower

variable {k : Type u} [Field k] {j : ℕ}

theorem localization_map_isPullback (R : FunctorialBlowupTower k j) {Y W : Desingularization.Functorial.Variety k} (a : SmoothMorphism Y W) (y : Y.scheme) (w : W.scheme) (ha : a.f y = w) :
    IsPullback (R.localSchemeMapOfEq a y w ha ≫ locToTower R W w) (R.localSchemeToSpecStalk Y y) ((R.T W).toBase j) (Y.scheme.fromSpecStalk y ≫ a.f) := by
  subst ha
  rw [FunctorialBlowupTower.localMapAt_eq_localMap]
  have e : R.localSchemeMap a y ≫ locToTower R W (a.f y) =
      pullback.fst ((R.T Y).toBase j) (Y.scheme.fromSpecStalk y) ≫ R.map a j := by
    simp only [FunctorialBlowupTower.localSchemeMap, locToTower, pullback.map]
    exact pullback.lift_fst _ _ _
  rw [e]
  exact IsPullback.paste_horiz (IsPullback.of_hasPullback _ _)
    (SmoothBaseChangeOfTower.map_isPullback R a)

theorem isLocallyNoetherian_variety (Y : Desingularization.Functorial.Variety k) : IsLocallyNoetherian Y.scheme := by
  have := Y.locally_of_finite_type
  exact LocallyOfFiniteType.isLocallyNoetherian Y.structureMap

theorem isNormalizedBlowup_base_change_specStalk (hBC : NormalizedBlowupLocalBaseChange.{u}) {S Xs : Scheme.{u}} [IsLocallyNoetherian S] {f : Xs ⟶ S}
    {I : S.IdealSheafData} (hf : IsNormalizedBlowup f I) {Y : Scheme.{u}} [IsLocallyNoetherian Y] (g : Y ⟶ S) [Smooth g]
    (y : Y) : IsNormalizedBlowup (pullback.snd (pullback.snd f g) (Y.fromSpecStalk y)) (I.comap (Y.fromSpecStalk y ≫ g)) := by
  have h1 : IsNormalizedBlowup (pullback.snd f g) (I.comap g) :=
    normalizedBlowup_smooth_base_change S Y Xs f I g hf
  have h2 := (hBC Y Y _ y (𝟙 Y) (Y.fromSpecStalk y) (𝟙 _) IsPullback.of_id_snd).1 _ _ _ h1
  rw [Scheme.IdealSheafData.comap_comp]
  exact h2

private theorem isNormalizedBlowup_of_isPullback_of_isPullback {A B C D D' : Scheme.{u}}
    {π : A ⟶ C} {g : B ⟶ C} {t : D ⟶ A} {q : D ⟶ B} {t' : D' ⟶ A} {q' : D' ⟶ B}
    (h : IsPullback t q π g) (h' : IsPullback t' q' π g) {J : B.IdealSheafData}
    (hq' : IsNormalizedBlowup q' J) : IsNormalizedBlowup q J := by
  rw [← IsPullback.isoIsPullback_hom_snd _ _ h h']
  exact NormalizedTower.isNormalizedBlowup_iso_comp _ hq'

private theorem isNormalizedBlowup_snd_of_isPullback_specStalk
    (hBC : NormalizedBlowupLocalBaseChange.{u}) {S Xs : Scheme.{u}} [IsLocallyNoetherian S]
    {f : Xs ⟶ S} {I : S.IdealSheafData} (hf : IsNormalizedBlowup f I) {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (g : Y ⟶ S) [Smooth g] (y : Y) {P : Scheme.{u}} {t : P ⟶ Xs}
    {q : P ⟶ Spec (Y.presheaf.stalk y)} (hP : IsPullback t q f (Y.fromSpecStalk y ≫ g)) :
    IsNormalizedBlowup q (I.comap (Y.fromSpecStalk y ≫ g)) :=
  isNormalizedBlowup_of_isPullback_of_isPullback hP
    (IsPullback.paste_horiz
      (IsPullback.of_hasPullback (pullback.snd f g) (Y.fromSpecStalk y))
      (IsPullback.of_hasPullback f g))
    (isNormalizedBlowup_base_change_specStalk hBC hf g y)

private theorem isNormalizedBlowup_snd_of_isPullback_localized
    (hBC : NormalizedBlowupLocalBaseChange.{u}) {S XX X₂ Xa Y : Scheme.{u}} [IsLocallyNoetherian XX]
    (g : Y ⟶ S) [Smooth g] (y : Y) {c : XX ⟶ S} {fX : Xa ⟶ XX}
    {r : Xa ⟶ Spec (Y.presheaf.stalk y)} (hsq : IsPullback fX r c (Y.fromSpecStalk y ≫ g))
    {π₂ : X₂ ⟶ XX} {nn : XX.IdealSheafData} (h2 : IsNormalizedBlowup π₂ nn) :
    IsNormalizedBlowup (pullback.snd π₂ fX) (nn.comap fX) := by
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : Xa ⟶ pullback c g, m ≫ pullback.fst c g = fX ∧
      m ≫ pullback.snd c g = r ≫ Y.fromSpecStalk y :=
    ⟨pullback.lift fX (r ≫ Y.fromSpecStalk y) (by rw [Category.assoc]; exact hsq.w),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hm : IsPullback m r (pullback.snd c g) (Y.fromSpecStalk y) := by
    refine IsPullback.of_right ?_ hm₂ (IsPullback.of_hasPullback c g)
    rw [hm₁]
    exact hsq
  have : IsLocallyNoetherian (pullback c g) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst c g)
  have h3 : IsNormalizedBlowup (pullback.snd π₂ (pullback.fst c g)) (nn.comap (pullback.fst c g)) :=
    normalizedBlowup_smooth_base_change _ _ _ π₂ nn (pullback.fst c g) h2
  have h4 := (hBC Y (pullback c g) Xa y (pullback.snd c g) m r hm).1 _ _ _ h3
  rw [← hm₁, Scheme.IdealSheafData.comap_comp]
  exact isNormalizedBlowup_of_isPullback_of_isPullback
    (IsPullback.of_hasPullback π₂ (m ≫ pullback.fst c g))
    (IsPullback.paste_horiz
      (IsPullback.of_hasPullback (pullback.snd π₂ (pullback.fst c g)) m)
      (IsPullback.of_hasPullback π₂ (pullback.fst c g))) h4

theorem side_normalized_blowups_base_change (hBC : NormalizedBlowupLocalBaseChange.{u}) (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) {Nj XX X₂ : Scheme.{u}}
    (ν : Nj ⟶ (R.T W).stage j) (ρ₁ : XX ⟶ Nj) (π₂ : X₂ ⟶ XX) (𝔞 𝔟 : Ideal Γ(W.scheme, ⊤)) (nn : XX.IdealSheafData)
    (hNa : IsNormalizedBlowup (ν ≫ (R.T W).toBase j) (Scheme.IdealSheafData.ofIdealTop 𝔞))
    (hXb : IsNormalizedBlowup (ρ₁ ≫ ν ≫ (R.T W).toBase j) (Scheme.IdealSheafData.ofIdealTop 𝔟)) (h2 : IsNormalizedBlowup π₂ nn)
    (Y : Desingularization.Functorial.Variety k) (y : Y.scheme) (a : SmoothMorphism Y W) (ha : a.f y = w) :
    ∃ (N : Scheme.{u}) (νa : N ⟶ R.localScheme Y y) (fN : N ⟶ Nj) (Xa : Scheme.{u}) (ρa : Xa ⟶ N) (fX : Xa ⟶ XX)
      (X2 : Scheme.{u}) (πa : X2 ⟶ Xa) (f2 : X2 ⟶ X₂),
      IsPullback fN νa ν (R.localSchemeMapOfEq a y w ha ≫ locToTower R W w) ∧ IsPullback fX ρa ρ₁ fN ∧ IsPullback f2 πa π₂ fX ∧
      IsNormalizedBlowup (νa ≫ R.localSchemeToSpecStalk Y y) ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (Y.scheme.fromSpecStalk y ≫ a.f)) ∧
      IsNormalizedBlowup (ρa ≫ νa ≫ R.localSchemeToSpecStalk Y y)
        ((Scheme.IdealSheafData.ofIdealTop 𝔟).comap (Y.scheme.fromSpecStalk y ≫ a.f)) ∧
      IsNormalizedBlowup πa (nn.comap fX) := by
  have := isLocallyNoetherian_variety W
  have := isLocallyNoetherian_variety Y
  have : Smooth a.f := a.smooth
  have h0 := localization_map_isPullback R a y w ha
  have hp1 := IsPullback.of_hasPullback ν (R.localSchemeMapOfEq a y w ha ≫ locToTower R W w)
  have hp2 := IsPullback.of_hasPullback ρ₁
    (pullback.fst ν (R.localSchemeMapOfEq a y w ha ≫ locToTower R W w))
  have hp3 := IsPullback.of_hasPullback π₂
    (pullback.fst ρ₁ (pullback.fst ν (R.localSchemeMapOfEq a y w ha ≫ locToTower R W w)))
  have hN := hp1.paste_vert h0
  have hX := hp2.paste_vert hN
  have : IsLocallyNoetherian XX := isLocallyNoetherian_of_isNormalizedBlowup hXb
  exact ⟨_, _, _, _, _, _, _, _, _, hp1, hp2, hp3,
    isNormalizedBlowup_snd_of_isPullback_specStalk hBC hNa a.f y hN,
    isNormalizedBlowup_snd_of_isPullback_specStalk hBC hXb a.f y hX,
    isNormalizedBlowup_snd_of_isPullback_localized hBC a.f y hX h2⟩

end Desingularization.FunctorialResolution.CanonicalBlowupTower
