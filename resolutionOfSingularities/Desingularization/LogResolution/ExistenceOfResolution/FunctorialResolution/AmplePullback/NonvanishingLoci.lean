import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.LocalPrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowersAndNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IdealSheafPullbackPowers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.NonvanishingLoci
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.restrict_appLE {Y' Y : Scheme.{u}} (j : Y' ⟶ Y) (F : Y.Opens) (V' W' : Y'.Opens) (e : V' ≤ j ⁻¹ᵁ F)
    (h : W' ≤ V') (s : Γ(Y, F)) :
    Y'.presheaf.map (homOfLE h).op (j.appLE F V' e s) = j.appLE F W' (h.trans e) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.appLE_restrict {Y' Y : Scheme.{u}} (j : Y' ⟶ Y) (F W : Y.Opens) (V' : Y'.Opens) (hW : W ≤ F)
    (e : V' ≤ j ⁻¹ᵁ W) (s : Γ(Y, F)) :
    j.appLE W V' e (Y.presheaf.map (homOfLE hW).op s) = j.appLE F V' (e.trans (j.preimage_mono hW)) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.mem_idealSections_comap {Y' Y : Scheme.{u}} (j : Y' ⟶ Y) (I : Y.IdealSheafData) (F : Y.Opens) (V' : Y'.Opens)
    (e : V' ≤ j ⁻¹ᵁ F) (s : Γ(Y, F)) (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I F) : j.appLE F V' e s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (I.comap j) V' := by
  intro W' hW'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.restrict_appLE, ← Ideal.span_singleton_le_iff_mem]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_le_of_local W' _ _ fun y hy => ?_
  have hyF : j.base y ∈ F := e (hW' hy)
  obtain ⟨W, hW, hyW, hWF⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens) hyF
  obtain ⟨r, hr, hyr⟩ := W'.2.exists_basicOpen_le (V := j ⁻¹ᵁ W) ⟨y, hyW⟩ hy
  refine ⟨r, hyr, ?_⟩
  have key : j.appLE F (Y'.basicOpen r) ((Y'.basicOpen_le r).trans (hW'.trans e)) s ∈
      (I.comap j).ideal ⟨_, W'.2.basicOpen r⟩ := by
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I j ⟨W, hW⟩ ⟨_, W'.2.basicOpen r⟩ hr,
      ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.appLE_restrict j F W _ hWF]
    exact Ideal.mem_map_of_mem _ (hs ⟨W, hW⟩ hWF)
  have hm := (I.comap j).map_ideal (U := ⟨_, W'.2.basicOpen r⟩) (V := W') (Y'.basicOpen_le r)
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.restrict_appLE]
  convert key using 1
  exact hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.preimage_nonvanishingLocus_le {Y' Y : Scheme.{u}} (j : Y' ⟶ Y) (I : Y.IdealSheafData) (F : Y.Opens)
    (V' : Y'.Opens) (e : V' ≤ j ⁻¹ᵁ F) (s : Γ(Y, F)) :
    V' ⊓ j ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I F s ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (I.comap j) V' (j.appLE F V' e s) := by
  rintro y ⟨hyV, hyN⟩
  change j.base y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I F s at hyN
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus, TopologicalSpace.Opens.mem_iSup] at hyN
  obtain ⟨W, hWF, hgen, hyW⟩ := hyN
  obtain ⟨O', hO', hyO', hO'le⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y'.isBasis_affineOpens)
    (show y ∈ V' ⊓ j ⁻¹ᵁ W.1 from ⟨hyV, hyW⟩)
  have hO'V : O' ≤ V' := hO'le.trans inf_le_left
  have hO'W : O' ≤ j ⁻¹ᵁ W.1 := hO'le.trans inf_le_right
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.le_nonvanishingLocus (I.comap j) V' _ ⟨O', hO'⟩ hO'V ?_ hyO'
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I j W ⟨O', hO'⟩ hO'W, hgen, Ideal.map_span,
    Set.image_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.restrict_appLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.appLE_restrict]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.nonvanishingLocus_le_preimage {Y' Y : Scheme.{u}} (j : Y' ⟶ Y) (I : Y.IdealSheafData) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I)
    (hI' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap j)) (F : Y.Opens) (V' : Y'.Opens) (e : V' ≤ j ⁻¹ᵁ F) (s : Γ(Y, F))
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I F) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (I.comap j) V' (j.appLE F V' e s) ≤ j ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I F s := by
  intro y hy
  have hy0 := hy
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus, TopologicalSpace.Opens.mem_iSup] at hy0
  obtain ⟨W', hW'V, hgen', hyW'⟩ := hy0
  have hxF : j.base y ∈ F := e (hW'V hyW')
  obtain ⟨U0, g0, hxU0, -, hgen0⟩ := hI (j.base y)
  obtain ⟨W, hW, hxW, hWle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
    (show j.base y ∈ U0.1 ⊓ F from ⟨hxU0, hxF⟩)
  have hWU : (⟨W, hW⟩ : Y.affineOpens) ≤ U0 := hWle.trans inf_le_left
  have hWF : W ≤ F := hWle.trans inf_le_right
  have hgW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_eq_span_map_of_ideal_eq_span I hWU hgen0
  set g := Y.presheaf.map (homOfLE hWU).op g0 with hg
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (show Y.presheaf.map (homOfLE hWF).op s ∈ Ideal.span {g} from
    hgW ▸ hs ⟨W, hW⟩ hWF)
  obtain ⟨r, hr, hyr⟩ := W'.2.exists_basicOpen_le (V := j ⁻¹ᵁ W) ⟨y, hxW⟩ hyW'
  let O' : Y'.affineOpens := ⟨_, W'.2.basicOpen r⟩
  have hO'W' : O' ≤ W' := Y'.basicOpen_le r
  have hO'V : O'.1 ≤ V' := (show O'.1 ≤ W'.1 from hO'W').trans hW'V
  set t := j.appLE F O'.1 (hO'V.trans e) s with ht
  have h1 : (I.comap j).ideal O' = Ideal.span {t} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_eq_span_map_of_ideal_eq_span (I.comap j) hO'W' hgen', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.restrict_appLE]
    congr 2
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.restrict_appLE j F W'.1 O'.1 _ (show O'.1 ≤ W'.1 from hO'W') s
  have h2 : (I.comap j).ideal O' = Ideal.span {j.appLE W O'.1 hr g} := by
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I j ⟨W, hW⟩ O' hr, hgW, Ideal.map_span,
      Set.image_singleton]
  have htnzd : t ∈ nonZeroDivisors Γ(Y', O'.1) := by
    have hle : O'.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (I.comap j) V' (j.appLE F V' e s) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.le_nonvanishingLocus _ _ _ O' hO'V (by rw [h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.restrict_appLE])
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.map_mem_nonZeroDivisors_on_nonvanishingLocus Y' (I.comap j) hI' V' _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.mem_idealSections_comap j I F V' e s hs) O' hO'V hle
    rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.restrict_appLE] at this
  have htag : t = j.appLE W O'.1 hr a * j.appLE W O'.1 hr g := by
    rw [ht, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.appLE_restrict j F W O'.1 hWF hr, ← ha, map_mul]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp
    (show j.appLE W O'.1 hr g ∈ Ideal.span {t} from h1 ▸ h2 ▸ Ideal.mem_span_singleton_self _)
  have hunit : IsUnit (j.appLE W O'.1 hr a) := by
    have h3 : (j.appLE W O'.1 hr a * b - 1) * t = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hb, ← htag, sub_self]
    rw [mul_comm] at h3
    have h4 := (mem_nonZeroDivisors_iff.mp htnzd).1 _ h3
    have h5 := sub_eq_zero.mp h4
    exact ⟨⟨_, b, h5, by rw [mul_comm]; exact h5⟩, rfl⟩
  have hyb : y ∈ Y'.basicOpen (j.appLE W O'.1 hr a) := by
    rw [Scheme.basicOpen_of_isUnit _ hunit]; exact hyr
  rw [Scheme.basicOpen_appLE] at hyb
  have hxa : j.base y ∈ Y.basicOpen a := hyb.2
  let D : Y.affineOpens := ⟨_, hW.basicOpen a⟩
  have hDW : D ≤ (⟨W, hW⟩ : Y.affineOpens) := Y.basicOpen_le a
  have hDF : D.1 ≤ F := (Y.basicOpen_le a).trans hWF
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.le_nonvanishingLocus I F s D hDF ?_ hxa
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_eq_span_map_of_ideal_eq_span I hDW hgW, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE hDW hWF, ← ha, map_mul]
  exact (Ideal.span_singleton_mul_left_unit (Y.toRingedSpace.isUnit_res_basicOpen a) _).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.NonvanishingLoci
