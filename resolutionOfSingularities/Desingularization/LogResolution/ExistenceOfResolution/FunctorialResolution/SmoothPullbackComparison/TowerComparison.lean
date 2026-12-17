import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.CanonicalCenterRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAlongSmoothMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.GenericSingularPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.AgreementCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.TowerComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.localizationMap_comp_fst {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) (ξ : V.X) (h : a.f w = ξ) :
    R.localSchemeMapOfEq a w ξ h ≫ pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ) =
      pullback.fst ((R.T W).p j) (W.X.fromSpecStalk w) ≫ R.map a j := by
  subst h
  exact pullback.lift_fst _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.apply_pullbackFst_of_closedPoint {X Y : Scheme.{u}} (p : Y ⟶ X) (ξ : X) (t : ↑(pullback p (X.fromSpecStalk ξ)))
    (ht : pullback.snd p (X.fromSpecStalk ξ) t = IsLocalRing.closedPoint (X.presheaf.stalk ξ)) :
    p (pullback.fst p (X.fromSpecStalk ξ) t) = ξ := by
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, ht,
    Scheme.fromSpecStalk_closedPoint]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.comap_localizationMap_eq {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) (ξ : V.X) (hc : c.f w = ξ)
    (K : ((R.T V).Y j).IdealSheafData) :
    (K.comap (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ))).comap (R.localSchemeMapOfEq c w ξ hc) =
      (K.comap (R.map c j)).comap (pullback.fst ((R.T W).p j) (W.X.fromSpecStalk w)) :=
  (Scheme.IdealSheafData.comap_comp K _ _).symm.trans
    ((congrArg K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.localizationMap_comp_fst R c w ξ hc)).trans (Scheme.IdealSheafData.comap_comp K _ _))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison {V Y Y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (a' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y' V) (ι : Y'.X ⟶ Y.X)
    (ha : a'.f = ι ≫ a.f) : (R.T Y').Y j ⟶ (R.T Y).Y j :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a).lift (R.map a' j) ((R.T Y').p j ≫ ι)
    (by rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a').w, ha, Category.assoc])

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_comp_map {V Y Y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (a' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y' V) (ι : Y'.X ⟶ Y.X)
    (ha : a'.f = ι ≫ a.f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison R a a' ι ha ≫ R.map a j = R.map a' j :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a).lift_fst _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_comp_projection {V Y Y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (a' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y' V) (ι : Y'.X ⟶ Y.X)
    (ha : a'.f = ι ≫ a.f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison R a a' ι ha ≫ (R.T Y).p j = (R.T Y').p j ≫ ι :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a).lift_snd _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.eq_of_comp_eq_over_isoLocus {Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} {U : Scheme.{u}} (RY : Y.X.Opens) [IsIso ((R.T Y).p j ∣_ RY)]
    (g h : U ⟶ (R.T Y).Y j) (e : g ≫ (R.T Y).p j = h ≫ (R.T Y).p j)
    (hg : Set.range g ⊆ ((R.T Y).p j ⁻¹ᵁ RY : Set ((R.T Y).Y j)))
    (hh : Set.range h ⊆ ((R.T Y).p j ⁻¹ᵁ RY : Set ((R.T Y).Y j))) : g = h := by
  let W := (R.T Y).p j ⁻¹ᵁ RY
  have hg' : Set.range g ⊆ Set.range W.ι := by rw [Scheme.Opens.range_ι]; exact hg
  have hh' : Set.range h ⊆ Set.range W.ι := by rw [Scheme.Opens.range_ι]; exact hh
  let g' := IsOpenImmersion.lift W.ι g hg'
  let h' := IsOpenImmersion.lift W.ι h hh'
  have hg1 : g' ≫ W.ι = g := IsOpenImmersion.lift_fac _ _ _
  have hh1 : h' ≫ W.ι = h := IsOpenImmersion.lift_fac _ _ _
  have key : g' = h' := by
    rw [← cancel_mono ((R.T Y).p j ∣_ RY), ← cancel_mono RY.ι, Category.assoc, Category.assoc,
      morphismRestrict_ι, ← Category.assoc, ← Category.assoc]
    exact (congrArg (· ≫ (R.T Y).p j) hg1).trans (e.trans (congrArg (· ≫ (R.T Y).p j) hh1).symm)
  rw [← hg1, ← hh1, key]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_eq {V Y Y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (a' b' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y' V) (ι : Y'.X ⟶ Y.X)
    (ha : a'.f = ι ≫ a.f) (hb : b'.f = ι ≫ b.f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison R a a' ι ha = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison R b b' ι hb := by
  obtain ⟨RY', hRY', hY'⟩ := R.ok Y'
  obtain ⟨RY, hRY, hY⟩ := R.ok Y
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isReduced_tower_stage R Y'
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isProper_tower_projection R Y
  have : IsIso ((R.T Y).p j ∣_ RY) := (hY j).2.2.2.2.2.2
  let U := (R.T Y').p j ⁻¹ᵁ RY'
  have : IsDominant U.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact (hY' j).2.2.2.2.2.1⟩
  have hreg : ∀ x : (R.T Y').Y j, (R.T Y').p j x ∈ RY' → ι ((R.T Y').p j x) ∈ RY := fun x hx => by
    rw [hRY, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regular_iff_along_smooth V Y a, ← Scheme.Hom.comp_apply, ← ha, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regular_iff_along_smooth V Y' a']
    exact (hRY' _).1 hx
  have hran : ∀ (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y' V) (hc : c'.f = ι ≫ c.f),
      Set.range (U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison R c c' ι hc) ⊆ ((R.T Y).p j ⁻¹ᵁ RY : Set ((R.T Y).Y j)) := by
    rintro c c' hc _ ⟨x, rfl⟩
    change (R.T Y).p j ((U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison R c c' ι hc) x) ∈ RY
    rw [← Scheme.Hom.comp_apply, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_comp_projection, ← Category.assoc, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply]
    exact hreg _ x.2
  refine ext_of_isDominant_of_isSeparated ((R.T Y).p j) (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_comp_projection, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_comp_projection]) U.ι ?_
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.eq_of_comp_eq_over_isoLocus R RY _ _ (by rw [Category.assoc, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_comp_projection, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_comp_projection])
    (hran a a' ha) (hran b b' hb)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.TowerComparison
