import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.EffectiveCartierLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.FaithfullyFlatLocalMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SingularImage
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.ClosedFiberSupport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_of_isIso {S T : Scheme.{u}} (e : S ⟶ T) [IsIso e]
    (hT : ∀ t : T, IsRegularLocalRing (T.presheaf.stalk t)) (s : S) : IsRegularLocalRing (S.presheaf.stalk s) := by
  have hiso := ((isIso_iff_isIso_stalkMap e).mp inferInstance).2 s
  have hreg := hT (e s)
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.stalkMap s)).commRingCatIsoToRingEquiv

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_of_isBlowup_of_isBlowup {X B₁ B₂ : Scheme.{u}} {π₁ : B₁ ⟶ X} {π₂ : B₂ ⟶ X}
    {I : X.IdealSheafData} (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₁ I) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₂ I)
    (hreg : ∀ b : B₁, IsRegularLocalRing (B₁.presheaf.stalk b)) (b : B₂) :
    IsRegularLocalRing (B₂.presheaf.stalk b) := by
  obtain ⟨u, hu, -⟩ := h₁.2 B₂ π₂ h₂.1
  obtain ⟨v, hv, -⟩ := h₂.2 B₁ π₁ h₁.1
  obtain ⟨w₂, _, hu2⟩ := h₂.2 B₂ π₂ h₂.1
  obtain ⟨w₁, _, hv1⟩ := h₁.2 B₁ π₁ h₁.1
  have e1 : u ≫ v = 𝟙 _ :=
    (hu2 _ (by show (u ≫ v) ≫ π₂ = π₂; rw [Category.assoc, hv, hu])).trans
      (hu2 _ (Category.id_comp _)).symm
  have e2 : v ≫ u = 𝟙 _ :=
    (hv1 _ (by show (v ≫ u) ≫ π₁ = π₁; rw [Category.assoc, hu, hv])).trans
      (hv1 _ (Category.id_comp _)).symm
  have : IsIso u := ⟨⟨v, e1, e2⟩⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_of_isIso u hreg b

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.eq_closedPoint_of_closed_fiber (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X)
    (hy : R.IsGenericSingular Y y) (hξ : R.IsGenericSingular X (b.f y)) (q : Spec (Y.X.presheaf.stalk y))
    (hq : Spec.map (b.f.stalkMap y) q = closedPoint (X.X.presheaf.stalk (b.f y))) :
    q = closedPoint (Y.X.presheaf.stalk y) := by
  have e := Scheme.SpecMap_stalkMap_fromSpecStalk b.f (x := y)
  have h1 : b.f (Y.X.fromSpecStalk y q) = b.f y := by
    rw [← Scheme.Hom.comp_apply, ← e, Scheme.Hom.comp_apply, hq, Scheme.fromSpecStalk_closedPoint]
  have h2 : Y.X.fromSpecStalk y q ⤳ y := by
    have hm : Y.X.fromSpecStalk y q ∈ Set.range (Y.X.fromSpecStalk y) := ⟨q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hm
    exact hm
  have h3 : Y.X.fromSpecStalk y q ∈ R.singularImage Y := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.singularImage_eq_preimage R hRS b]
    show b.f _ ∈ R.singularImage X
    rw [h1]
    exact hξ.1
  have h4 : Y.X.fromSpecStalk y q = y := hy.2 _ h3 h2
  exact (Y.X.fromSpecStalk y).isEmbedding.injective (h4.trans Scheme.fromSpecStalk_closedPoint.symm)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMap_localSchemeToSpecStalk {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) :
    R.localSchemeMap a w ≫ R.localSchemeToSpecStalk V (a.f w) = R.localSchemeToSpecStalk W w ≫ Spec.map (a.f.stalkMap w) :=
  pullback.lift_snd _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.closedFiberSupport_comap (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X) (ξ : X.X)
    (hb : b.f y = ξ) (hy : R.IsGenericSingular Y y) (hξ : R.IsGenericSingular X ξ) (J : (R.localScheme X ξ).IdealSheafData)
    (hJ : (J.support : Set (R.localScheme X ξ)) ⊆ R.localSchemeToSpecStalk X ξ ⁻¹' {closedPoint (X.X.presheaf.stalk ξ)}) :
    ((J.comap (R.localSchemeMapOfEq b y ξ hb)).support : Set (R.localScheme Y y)) ⊆
      R.localSchemeToSpecStalk Y y ⁻¹' {closedPoint (Y.X.presheaf.stalk y)} := by
  subst hb
  intro z hz
  rw [Scheme.IdealSheafData.support_comap] at hz
  have h1 : R.localSchemeToSpecStalk X (b.f y) (R.localSchemeMap b y z) = closedPoint _ := hJ hz
  rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMap_localSchemeToSpecStalk R, Scheme.Hom.comp_apply] at h1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.eq_closedPoint_of_closed_fiber R hRS b y hy hξ _ h1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.closedFiberSupport_of_comap {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X) (ξ : X.X)
    (hb : b.f y = ξ) (J : (R.localScheme X ξ).IdealSheafData)
    (hJ : ((J.comap (R.localSchemeMapOfEq b y ξ hb)).support : Set (R.localScheme Y y)) ⊆
      R.localSchemeToSpecStalk Y y ⁻¹' {closedPoint (Y.X.presheaf.stalk y)}) :
    (J.support : Set (R.localScheme X ξ)) ⊆ R.localSchemeToSpecStalk X ξ ⁻¹' {closedPoint (X.X.presheaf.stalk ξ)} := by
  subst hb
  intro x hx
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.surjective_localSchemeMap R b y
  obtain ⟨z, rfl⟩ := (R.localSchemeMap b y).surjective x
  have hz : z ∈ ((J.comap (R.localSchemeMap b y)).support : Set (R.localScheme Y y)) := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hx
  have h1 : R.localSchemeToSpecStalk Y y z = closedPoint _ := hJ hz
  show R.localSchemeToSpecStalk X (b.f y) (R.localSchemeMap b y z) = closedPoint _
  rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMap_localSchemeToSpecStalk R, Scheme.Hom.comp_apply, h1]
  exact comap_closedPoint (b.f.stalkMap y).hom

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.ClosedFiberSupport
