import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocusOpen
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecreases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.GenericSingularPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.LocallyCanonicalOfOpenShrinking
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.openSubvariety (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (U : Y.X.Opens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u} where
  X := U
  s := U.ι ≫ Y.s
  reduced := by have := Y.reduced; infer_instance
  separated := by have := Y.separated; infer_instance
  lft := by have := Y.lft; infer_instance
  qc := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isNoetherian_intVariety Y
    have := Y.qc
    have : QuasiCompact U.ι := inferInstance
    infer_instance

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.openSubvarietyInclusion (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (U : Y.X.Opens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.openSubvariety Y U) Y :=
  ⟨U.ι, inferInstanceAs (Smooth U.ι)⟩

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.isOpenImmersion_tower_map {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (ha : IsOpenImmersion a.f) :
    IsOpenImmersion (R.map a j) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R a j).1.flip ha

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.regular_stalk_iff_of_isOpenImmersion {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) ↔ IsRegularLocalRing (Y.presheaf.stalk (g x)) := by
  have := ((IsOpenImmersion.iff_isIso_stalkMap (f := g)).mp inferInstance).2 x
  constructor
  · intro h
    exact IsRegularLocalRing.of_ringEquiv (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv.symm
  · intro h
    exact IsRegularLocalRing.of_ringEquiv (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.image_mem_singular_locus_of_open_immersion {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (ha : IsOpenImmersion a.f) (x : W.X)
    (hx : x ∈ R.singularImage W) : a.f x ∈ R.singularImage V := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.isOpenImmersion_tower_map R a ha
  obtain ⟨η, hη, rfl⟩ := hx
  refine ⟨R.map a j η, fun h => hη ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.regular_stalk_iff_of_isOpenImmersion (R.map a j) η).mpr h), ?_⟩
  rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_condition, Scheme.Hom.comp_apply]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.mem_singular_locus_of_open_immersion {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (ha : IsOpenImmersion a.f) (w : W.X)
    (hw : a.f w ∈ R.singularImage V) : w ∈ R.singularImage W := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.isOpenImmersion_tower_map R a ha
  obtain ⟨ξ', hξ', he⟩ := hw
  have hP := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R a j).1
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := (R.T V).p j) (g := a.f) ξ' w he
  refine ⟨hP.isoPullback.inv z, fun h => hξ' ?_, ?_⟩
  · have h' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.regular_stalk_iff_of_isOpenImmersion (R.map a j) _).mp h
    rwa [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst, hz1] at h'
  · rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_snd, hz2]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.locally_canonical_of_open_shrinking (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ShrunkNeighborhoodExists.{u} p := by
  intro j R V ξ hgen hp
  have hc : IsClosed (R.singularImage V) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.singular_image_closed _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.isOpen_regularLocus j R V
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isNoetherian_intVariety V
  obtain ⟨S, hSf, hSc, hSi, hS⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  let C : Set V.X := ⋃ t ∈ {t ∈ S | ξ ∉ t}, t
  have hCc : IsClosed C := (hSf.subset (by intro t ht; exact ht.1)).isClosed_biUnion (by intro t ht; exact hSc t ht.1)
  have hξC : ξ ∉ C := by
    simp only [C, Set.mem_iUnion]
    rintro ⟨t, ⟨_, h⟩, h'⟩
    exact h h'
  have key : ∀ x ∈ R.singularImage V, x ∉ C → ξ ⤳ x := by
    intro x hx hxC
    have hx' : x ∈ ⋃₀ S := hS ▸ hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hx'
    have hξt : ξ ∈ t := by
      by_contra h
      exact hxC (Set.mem_biUnion (x := t) ⟨ht, h⟩ hxt)
    obtain ⟨η, hη⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
    have hηs : η ∈ R.singularImage V := by
      rw [hS]; exact Set.mem_sUnion.mpr ⟨t, ht, hη.mem⟩
    have he : η = ξ := hgen.2 η hηs (hη.specializes hξt)
    subst he
    exact hη.specializes hxt
  obtain ⟨_, ⟨U, hU, rfl⟩, hξU, hUO⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (show ξ ∈ Cᶜ from hξC) hCc.isOpen_compl
  let a := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.openSubvarietyInclusion V U
  have ha : IsOpenImmersion a.f := inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι U))
  let w : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.openSubvariety V U).X := ⟨ξ, hξU⟩
  have haw : a.f w = ξ := by simp [a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.openSubvarietyInclusion, w]
  have hemb : IsOpenEmbedding a.f := a.f.isOpenEmbedding
  have hinj : Function.Injective a.f := hemb.injective
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.openSubvariety V U, a, w, haw, ha, hU, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.mem_singular_locus_of_open_immersion R a ha w (haw ▸ hgen.1), ?_⟩, ?_, ?_⟩
  · intro x hx hxw
    apply hinj
    rw [haw]
    exact hgen.2 _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.image_mem_singular_locus_of_open_immersion R a ha x hx) (haw ▸ hxw.map a.f.continuous)
  · intro x hx
    rw [← hemb.isInducing.specializes_iff, haw]
    refine key _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.image_mem_singular_locus_of_open_immersion R a ha x hx) (hUO ?_)
    exact x.2
  · have : CharP (V.X.residueField (a.f w)) p := haw ▸ hp
    exact charP_of_injective_ringHom (f := (a.f.residueFieldMap w).hom) (RingHom.injective _) p

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OpenShrinking.LocallyCanonicalOfOpenShrinking
