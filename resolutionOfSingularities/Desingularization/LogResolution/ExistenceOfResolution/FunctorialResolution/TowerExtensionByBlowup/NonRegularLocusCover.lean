import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupScheme
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.NonRegularLocusCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.subset_of_generic_points_mem {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X] [T0Space X]
    {S Z : Set X} (hS : IsClosed S) (hZ : IsClosed Z)
    (hg : ∀ ξ ∈ S, (∀ x ∈ S, x ⤳ ξ → x = ξ) → ξ ∈ Z) : S ⊆ Z := by
  obtain ⟨T, hTf, hTc, hTi, hST⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  intro x hx
  rw [hST] at hx
  obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hx
  obtain ⟨t', htt', hmax⟩ := hTf.exists_le_maximal ht
  have ht'T : t' ∈ T := hmax.1
  obtain ⟨η, hη⟩ := QuasiSober.sober (hTi t' ht'T) (hTc t' ht'T)
  have hηS : η ∈ S := by rw [hST]; exact Set.mem_sUnion.mpr ⟨t', ht'T, hη.mem⟩
  have hηZ : η ∈ Z := by
    refine hg η hηS fun y hyS hyη => ?_
    rw [hST] at hyS
    obtain ⟨t'', ht'', hyt''⟩ := Set.mem_sUnion.mp hyS
    have h1 : t' ≤ t'' := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (hyη.mem_closed (hTc t'' ht'') hyt'')) (hTc t'' ht'')
    have h2 : t'' ⊆ t' := hmax.2 ht'' h1
    have hηy : η ⤳ y := by
      rw [specializes_iff_mem_closure, hη.def]; exact h2 hyt''
    exact (hyη.antisymm hηy).eq
  have hxc : x ∈ closure {η} := by rw [hη.def]; exact htt' hxt
  exact closure_minimal (Set.singleton_subset_iff.mpr hηZ) hZ hxc

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.mem_image_support_comap_iso {Y Y' X : Scheme.{u}} (e : Y' ≅ Y) (q : Y ⟶ X) (I : Y.IdealSheafData) {x : X}
    (hx : x ∈ q '' (I.support : Set Y)) : x ∈ (e.hom ≫ q) '' ((I.comap e.hom).support : Set Y') := by
  obtain ⟨y, hy, rfl⟩ := hx
  have he : e.hom (e.inv y) = y := by rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl
  refine ⟨e.inv y, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.support_comap]
    show e.hom (e.inv y) ∈ (I.support : Set Y)
    rw [he]; exact hy
  · rw [Scheme.Hom.comp_apply, he]

noncomputable section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.nonRegularLocus_subset_singularLocus (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) [IsIso ((R.T V).p j)] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus V.X ⊆ R.singularImage V := by
  intro x hx
  have hpx : (R.T V).p j (inv ((R.T V).p j) x) = x := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  refine ⟨inv ((R.T V).p j) x, ?_, hpx⟩
  intro hreg
  apply hx
  rw [← hpx]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isRegularLocalRing_iff_of_isIso_stalkMap ((R.T V).p j) _).2 hreg

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.generic_mem_image_center (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceRestrictsToStalks.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : R.IsGenericSingular V ξ) :
    ξ ∈ (R.T V).p j '' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).support : Set ((R.T V).Y j)) := by
  have e2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).comap (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) =
      (J V ξ h : (pullback ((R.T V).p j) (V.X.fromSpecStalk ξ)).IdealSheafData) := h2 j R J hC hOK V ξ h
  obtain ⟨y0, hy0, hy0ξ⟩ := h.1
  obtain ⟨hcos, B, πB, hB, hreg⟩ := hOK V ξ h
  have hne : ∃ w : ↥(pullback ((R.T V).p j) (V.X.fromSpecStalk ξ)),
      w ∈ ((J V ξ h).support : Set (R.localScheme V ξ)) := by
    by_contra hno
    simp only [not_exists] at hno
    have htop : J V ξ h = ⊤ := by
      rw [← Scheme.IdealSheafData.support_eq_bot_iff]
      ext w
      simp only [TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact hno w
    rw [htop] at hB
    have hiso : IsIso πB := _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.isIso_of_top hB
    obtain ⟨l, hl1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := (R.T V).p j)
      (g := V.X.fromSpecStalk ξ) y0 (IsLocalRing.closedPoint (V.X.presheaf.stalk ξ))
      (by rw [hy0ξ, Scheme.fromSpecStalk_closedPoint])
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.flat_fromSpecStalk V.X ξ
    have hf1 : Flat (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) :=
      MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback _ _).flip inferInstance
    have hp1 : IsPreimmersion (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) :=
      MorphismProperty.of_isPullback (P := @IsPreimmersion) (IsPullback.of_hasPullback _ _).flip inferInstance
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isIso_stalkMap_of_flat_surjectiveOnStalks (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) l
    let l' : ↥(R.localScheme V ξ) := l
    have hb : πB (inv πB l') = l' := by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
    have hl : IsRegularLocalRing ((R.localScheme V ξ).presheaf.stalk l') := by
      rw [← hb]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isRegularLocalRing_iff_of_isIso_stalkMap πB _).2 (hreg _)
    apply hy0
    rw [← hl1]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isRegularLocalRing_iff_of_isIso_stalkMap _ l).2 hl
  obtain ⟨w, hw⟩ := hne
  have hcl : pullback.snd ((R.T V).p j) (V.X.fromSpecStalk ξ) w =
      IsLocalRing.closedPoint (V.X.presheaf.stalk ξ) := hcos hw
  have hw2 : w ∈ (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).comap (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ))).support :
      Set ↥(pullback ((R.T V).p j) (V.X.fromSpecStalk ξ))) :=
    (congrArg (fun I : (pullback ((R.T V).p j) (V.X.fromSpecStalk ξ)).IdealSheafData =>
      w ∈ (I.support : Set ↥(pullback ((R.T V).p j) (V.X.fromSpecStalk ξ)))) e2).mpr hw
  rw [Scheme.IdealSheafData.support_comap] at hw2
  exact ⟨pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ) w, hw2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.map_fst_eq_of_snd_eq_closedPoint _ ξ w hcl⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.nonRegularLocus_subset_image_center_of_eq_zero (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceRestrictsToStalks.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) (hj : j = 0) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus V.X ⊆ (R.T V).p j '' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).support : Set ((R.T V).Y j)) := by
  subst hj
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isNoetherian_intVariety V
  have : IsIso ((R.T V).p 0) := (R.T V).p_zero
  have hZ : IsClosed ((R.T V).p 0 '' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).support : Set ((R.T V).Y 0))) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isProper_towerStructureMap R V
    exact ((R.T V).p 0).isClosedMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).support.isClosed
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.nonRegularLocus_subset_singularLocus R V).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.subset_of_generic_points_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isClosed_singularLocus R hRO V) hZ ?_)
  intro ξ hξ hgen
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.generic_mem_image_center R J h2 hC hOK V ξ ⟨hξ, hgen⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.nonRegularLocus_subset_image_extendedTower_center (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceRestrictsToStalks.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus V.X ⊆ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).p 0 '' (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).c 0).support : Set ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).Y 0)) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_le V (le_refl 0), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_at V]
    intro x hx
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.mem_image_support_comap_iso _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.nonRegularLocus_subset_image_center_of_eq_zero R J hRO h2 hC hOK rfl V hx)
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_le V (Nat.zero_le j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_below V hj]
    intro x hx
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.mem_image_support_comap_iso _ _ _ (R.covers V hj hx)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.NonRegularLocusCover
