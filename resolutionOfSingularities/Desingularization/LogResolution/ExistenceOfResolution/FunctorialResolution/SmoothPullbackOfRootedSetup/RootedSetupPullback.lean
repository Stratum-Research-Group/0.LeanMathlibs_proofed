import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.FlatNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.ReducedOverSmooth
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.SmoothPullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.SmoothPullbackSetups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.SmoothRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.StrictTransformSubscheme
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.RootedSetupPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.isLocallyNoetherian_ambient (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : IsLocallyNoetherian Er.EE := by
  have := Er.lft
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian Er.s

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.pullbackOfSmooth (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (Y : Scheme.{u}) (f : Y ⟶ Er.EE) [Smooth f] [IsSeparated f]
    [QuasiCompact f] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p where
  EE := Y
  s := f ≫ Er.s
  sep := by have := Er.sep; infer_instance
  lft := by have := Er.lft; infer_instance
  qc := by have := Er.qc; infer_instance
  flat := by have := Er.flat; infer_instance
  reg := fun x => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.isLocallyNoetherian_ambient Er
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.regular_stalk_of_smooth f x (Er.reg (f x))
  T' := f.appTop Er.T'
  w := f.appTop Er.w
  w_unit := Er.w_unit.map _
  r0 := Er.r0
  r0_pos := Er.r0_pos
  p_mem := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp Er.p_mem
    refine Ideal.mem_span_singleton'.mpr ⟨f.appTop a, ?_⟩
    have h1 := congrArg f.appTop ha
    rw [map_mul, map_natCast, map_mul, map_pow] at h1
    exact h1
  T'_param := fun x hx => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.isLocallyNoetherian_ambient Er
    have hx' : f x ∈ Er.EE.zeroLocus (U := ⊤) {Er.T'} := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_pullback_section_iff]; exact hx
    have hT2 := Er.T'_param (f x) hx'
    have hTm : Er.EE.presheaf.germ ⊤ (f x) trivial Er.T' ∈ maximalIdeal (Er.EE.presheaf.stalk (f x)) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_global_section_iff] at hx'; exact (mem_maximalIdeal _).mpr hx'
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.stalkMap_not_mem_maximalIdeal_sq_of_smooth f x (Er.reg (f x)) _ hTm hT2
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.germ_pullback_global_section] at h
    exact h
  I := Er.I.comap f
  c := Er.c
  c_pos := Er.c_pos
  red := by
    have := Er.red
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.reduced_of_smooth_over_reduced _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap Er.I f)
  torsionFree := fun U g hg => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.nonZeroDivisor_modulo_ideal_of_flat Er.EE Y f Er.I Er.T' Er.torsionFree U g hg
  pure := fun x hx hmin => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.isLocallyNoetherian_ambient Er
    have hx' : f x ∈ (Er.I.support : Set Er.EE) := by
      simpa [Scheme.IdealSheafData.support_comap] using hx
    have hmin' : ∀ y ∈ f ⁻¹' (Er.I.support : Set Er.EE), y ⤳ x → y = x := by
      intro y hy hyx
      exact hmin y (by simpa [Scheme.IdealSheafData.support_comap] using hy) hyx
    have hg := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_maximal_generalization_iff Er.EE Y f (Er.I.support : Set Er.EE) x).mp ⟨hx', hmin'⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.krullDim_stalk_eq_of_flat_of_minimal_in_fiber f x hg.2]
    exact Er.pure (f x) hg.1.1 hg.1.2
  regOff := fun z hz => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.isLocallyNoetherian_ambient Er
    have : IsLocallyNoetherian Er.I.subscheme := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isLocallyNoetherian_subscheme Er.I
    have hkz : Er.I.subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap Er.I f z) = f ((Er.I.comap f).subschemeι z) := by
      rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap_comp_subschemeι, Scheme.Hom.comp_apply]
    have hz' : Er.I.subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap Er.I f z) ∉ Er.EE.zeroLocus (U := ⊤) {Er.T'} := by
      rw [hkz, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_pullback_section_iff]; exact hz
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.regular_stalk_of_smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap Er.I f) z (Er.regOff _ hz')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.rootedSetup_pullback_of_smooth : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.RootedSetupPullbackAlongSmooth.{u} p := by
  intro Er Y f hsm hsep hqc
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.pullbackOfSmooth Er Y f, Iso.refl Y, ?_, ?_, rfl, rfl, ?_⟩ <;> (simp only [Iso.refl_hom]; rfl)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.RootedSetupPullback
