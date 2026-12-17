import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PullbackCarrier
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.GenericSingularPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) :
    IsPullback (R.map a j) ((R.T W).p j) ((R.T V).p j) a.f :=
  (Classical.choose_spec (R.func V W a) j).1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.smooth_tower_map {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) : Smooth (R.map a j) :=
  MorphismProperty.of_isPullback (P := @Smooth) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a).flip a.smooth

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isReduced_tower_stage (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsReduced ((R.T V).Y j) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h j).2.2.2.2.1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isProper_tower_projection (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsProper ((R.T V).p j) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h j).2.2.2.1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isNoetherian_intVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsNoetherian V.X := by
  have := V.lft
  have := V.qc
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.s
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.s
  exact {}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.towerStageVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u} where
  X := (R.T V).Y j
  s := (R.T V).p j ≫ V.s
  reduced := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isReduced_tower_stage R V
  separated := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isProper_tower_projection R V
    have := V.separated
    infer_instance
  lft := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isProper_tower_projection R V
    have := V.lft
    infer_instance
  qc := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isProper_tower_projection R V
    have := V.qc
    infer_instance

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.towerStageSmoothHom {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.towerStageVariety R W) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.towerStageVariety R V) :=
  ⟨R.map a j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.smooth_tower_map R a⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.nonRegularLocus_eq_preimage (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus ((R.T W).Y j) = R.map a j ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus ((R.T V).Y j) := by
  ext y
  exact not_congr (hRS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.towerStageVariety R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.towerStageVariety R W) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.towerStageSmoothHom R a) y)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.singularImage_eq_preimage (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) :
    R.singularImage W = a.f ⁻¹' R.singularImage V := by
  have sq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a
  ext w
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.singularImage, Set.mem_image, Set.mem_preimage, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.nonRegularLocus_eq_preimage R hRS a]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨R.map a j y, hy, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq.w]
  · rintro ⟨y, hy, hyw⟩
    obtain ⟨z, hz1, hz2⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := (R.T V).p j) (g := a.f) y w hyw
    refine ⟨sq.isoPullback.inv z, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst, hz1]
      exact hy
    · rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_snd, hz2]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isGenericSingular_iff_of_smooth (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u}) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V)
    (w : W.X) :
    R.IsGenericSingular W w ↔ R.IsGenericSingular V (a.f w) ∧ ∀ y : W.X, a.f y = a.f w → y ⤳ w → y = w := by
  have := a.smooth
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.IsGenericSingular
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.singularImage_eq_preimage R hRS a]
  exact hG V.X W.X a.f (R.singularImage V) w

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isClosed_singularImage (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsClosed (R.singularImage V) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isProper_tower_projection R V
  have hc : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus ((R.T V).Y j)) := (hRO (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.towerStageVariety R V)).isClosed_compl
  exact ((R.T V).p j).isClosedMap _ hc

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.finite_genericSingular (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) :
    Set.Finite {ξ : V.X | R.IsGenericSingular V ξ} := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isNoetherian_intVariety V
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isClosed_singularImage R hRO V)
  refine (hSf.biUnion fun t _ => (show ({ξ : V.X | IsGenericPoint ξ t}).Subsingleton from
    fun x hx y hy => hx.eq hy).finite).subset ?_
  intro ξ hξ
  have hmem : ξ ∈ ⋃₀ S := hS ▸ hξ.1
  obtain ⟨t, ht, hξt⟩ := Set.mem_sUnion.mp hmem
  obtain ⟨η, hη⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
  have hηs : η ∈ R.singularImage V := by
    rw [hS]
    exact Set.mem_sUnion.mpr ⟨t, ht, hη.mem⟩
  have he : η = ξ := hξ.2 η hηs (hη.specializes hξt)
  subst he
  exact Set.mem_biUnion ht hη

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.GenericSingularPoints
