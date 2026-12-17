import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.FlatPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.GlobalNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.BlowupCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.exists_iso_of_isBlowup {X B B' : Scheme.{u}} {b : B ⟶ X} {b' : B' ⟶ X} {I : X.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b I) (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b' I) : ∃ e : B ⟶ B', IsIso e ∧ e ≫ b' = b := by
  obtain ⟨e1, he1, -⟩ := h'.2 B b h.1
  obtain ⟨e2, he2, -⟩ := h.2 B' b' h'.1
  obtain ⟨k, -, hk⟩ := h.2 B b h.1
  obtain ⟨k', -, hk'⟩ := h'.2 B' b' h'.1
  have c1 : e1 ≫ e2 = 𝟙 B := by
    have hc : (e1 ≫ e2) ≫ b = b := by rw [Category.assoc, he2, he1]
    rw [hk (e1 ≫ e2) hc, hk (𝟙 B) (Category.id_comp _)]
  have c2 : e2 ≫ e1 = 𝟙 B' := by
    have hc : (e2 ≫ e1) ≫ b' = b' := by rw [Category.assoc, he1, he2]
    rw [hk' (e2 ≫ e1) hc, hk' (𝟙 B') (Category.id_comp _)]
  exact ⟨e1, ⟨e2, c1, c2⟩, he1⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.interior_support_eq_empty_of_isEffectiveCartier {X : Scheme.{u}} (I : X.IdealSheafData) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I) :
    interior (I.support : Set X) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨U, f, hxU, hf, hI⟩ := h x
  obtain ⟨g, hgle, hxg⟩ :=
    U.2.exists_basicOpen_le (V := ⟨interior (I.support : Set X), isOpen_interior⟩) ⟨x, hx⟩ hxU
  have h0 : X.basicOpen (f * g) = ⊥ := by
    rw [Scheme.basicOpen_mul]
    ext y
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
      TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
    intro hyf hyg
    have hyU : y ∈ U.1 := X.basicOpen_le f hyf
    have hys : y ∈ I.support := interior_subset (hgle hyg)
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyU, hI, Scheme.mem_zeroLocus_iff] at hys
    exact hys f (Ideal.subset_span rfl) hyf
  obtain ⟨n, hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact U.2.isCompact _).2 h0
  rw [mul_pow] at hn
  have hg : IsNilpotent g := ⟨n, (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hf n)).1 hn⟩
  have hb := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact U.2.isCompact _).1 hg
  rw [hb] at hxg
  exact hxg

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.isIso_stalkMap_away_from_center {X B : Scheme.{u}} {b : B ⟶ X} {J : X.IdealSheafData} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b J) (x : B)
    (hx : b x ∉ J.support) : IsIso (b.stalkMap x) := by
  have : IsIso (b ∣_ J.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b J hb
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.isIso_stalkMap_of_isIso_restrict b J.support.compl x hx

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.isRegularLocalRing_of_blowup_chart {X Y Bl B : Scheme.{u}} {b : Bl ⟶ X} {J : X.IdealSheafData} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b J)
    (g : Y ⟶ X) [Flat g] (hg : ∀ y, IsIso (g.stalkMap y)) {bk : B ⟶ Y} (hbk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong bk (J.comap g))
    (hreg : ∀ y : B, IsRegularLocalRing (B.presheaf.stalk y)) (x : Bl) (y : Y) (h : b x = g y) :
    IsRegularLocalRing (Bl.presheaf.stalk x) := by
  have hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (pullback.snd b g) (J.comap g) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change _ _ _ b J g hb
  obtain ⟨e, he, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.exists_iso_of_isBlowup hP hbk
  have : SurjectiveOnStalks g := ⟨fun y => ((ConcreteCategory.isIso_iff_bijective _).mp (hg y)).2⟩
  have : Flat (pullback.fst b g) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.flat_pullback_fst b g
  have : SurjectiveOnStalks (pullback.fst b g) :=
    MorphismProperty.of_isPullback (P := @SurjectiveOnStalks) (IsPullback.of_hasPullback b g).flip ‹_›
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isIso_stalkMap_of_flat_surjectiveOnStalks (pullback.fst b g) w
  have hregw : IsRegularLocalRing ((pullback b g).presheaf.stalk w) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isRegularLocalRing_iff_of_isIso_stalkMap e w).1 (hreg (e w))
  rw [← hw1]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isRegularLocalRing_iff_of_isIso_stalkMap (pullback.fst b g) w).2 hregw

end

end
end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.BlowupCharts
