import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.RegularityOffCenter
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.ClosedSingularImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isReduced_tower_stage (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsReduced ((R.T V).Y j) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h j).2.2.2.2.1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isProper_tower_projection (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsProper ((R.T V).p j) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h j).2.2.2.1

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.towerStageVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u} where
  X := (R.T V).Y j
  s := (R.T V).p j ≫ V.s
  reduced := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isReduced_tower_stage R V
  separated := by have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isProper_tower_projection R V; have := V.separated; infer_instance
  lft := by have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isProper_tower_projection R V; have := V.lft; infer_instance
  qc := by have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isProper_tower_projection R V; have := V.qc; infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isLocallyNoetherian_intVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsLocallyNoetherian V.X := by
  have := V.lft
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian (Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian V.s

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isNoetherian_intVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsNoetherian V.X := by
  have := V.qc
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isLocallyNoetherian_intVariety V
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.s
  exact {}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isClosed_singularImage (hro : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsClosed (R.singularImage V) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isProper_tower_projection R V
  have ho := hro (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.towerStageVariety R V)
  have hc : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus ((R.T V).Y j)) := by
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus ((R.T V).Y j) =
        {x | IsRegularLocalRing (((R.T V).Y j).presheaf.stalk x)}ᶜ := rfl
    rw [this]
    exact ho.isClosed_compl
  exact ((R.T V).p j).isClosedMap _ hc

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.finite_genericSingular (hro : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : Set.Finite {ξ : V.X | R.IsGenericSingular V ξ} := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isNoetherian_intVariety V
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isClosed_singularImage R hro V)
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

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.quasiCompact_subschemeι_comp_pullbackFst {X Y : Scheme.{u}} (p : Y ⟶ X) [IsLocallyNoetherian X] (ξ : X)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData) :
    QuasiCompact (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) := by
  have : QuasiCompact (X.fromSpecStalk ξ) := quasiCompact_of_noetherianSpace_source _
  infer_instance

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.ClosedSingularImage
