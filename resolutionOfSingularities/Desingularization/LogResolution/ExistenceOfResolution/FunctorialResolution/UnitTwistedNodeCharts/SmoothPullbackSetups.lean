import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.DisjointUnionSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EmbeddedSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.FlatNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.NormalOverSmooth
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.ReducedOverSmooth
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.SmoothRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.StrictTransformSubscheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.SmoothPullbackSetups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.mem_zeroLocus_unit_mul_iff {X : Scheme.{u}} (w t : Γ(X, ⊤)) (hw : IsUnit w) (x : X) :
    x ∈ X.zeroLocus (U := ⊤) {w * t} ↔ x ∈ X.zeroLocus (U := ⊤) {t} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_global_section_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_global_section_iff, map_mul, IsUnit.mul_iff]
  have : IsUnit (X.presheaf.germ ⊤ x trivial w) := hw.map _
  simp [this]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    (I.comap f).subscheme ⟶ I.subscheme :=
  (I.comapIso f).hom ≫ pullback.snd _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap_comp_subschemeι {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap I f ≫ I.subschemeι = (I.comap f).subschemeι ≫ f := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap, Category.assoc, ← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.instSmoothSubschemeComapMap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) [Smooth f] :
    Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap I f) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap; infer_instance

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.smoothPullbackSetup (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (V : Scheme.{u}) (f : V ⟶ E.EE) [Smooth f] (T' w : Γ(V, ⊤))
    (hw : IsUnit w) (hT : f.appTop E.T = w * T') (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))
    (hsep : IsSeparated s) (hlft : LocallyOfFiniteType s) (hqc : QuasiCompact s) (hfl : Flat s) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p where
  EE := V
  s := s
  sep := hsep
  lft := hlft
  qc := hqc
  flat := hfl
  reg := fun x => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_ambient E
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.regular_stalk_of_smooth f x (E.reg (f x))
  T := T'
  p_mem := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp E.p_mem
    refine Ideal.mem_span_singleton'.mpr ⟨f.appTop a * w, ?_⟩
    have h1 := congrArg f.appTop ha
    rw [map_mul, hT, map_natCast] at h1
    rw [← h1]; ring
  T_param := fun x hx => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_ambient E
    have hx' : f x ∈ E.EE.zeroLocus (U := ⊤) {E.T} := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_pullback_section_iff, hT, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.mem_zeroLocus_unit_mul_iff _ _ hw]; exact hx
    have hT2 := E.T_param (f x) hx'
    have hTm : E.EE.presheaf.germ ⊤ (f x) trivial E.T ∈ maximalIdeal (E.EE.presheaf.stalk (f x)) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_global_section_iff] at hx'; exact (mem_maximalIdeal _).mpr hx'
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.stalkMap_not_mem_maximalIdeal_sq_of_smooth f x (E.reg (f x)) _ hTm hT2
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.germ_pullback_global_section, hT, map_mul] at h
    exact fun h' => h (Ideal.mul_mem_left _ _ h')
  I := E.I.comap f
  c := E.c
  c_pos := E.c_pos
  red := by
    have := E.red
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.reduced_of_smooth_over_reduced _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap E.I f)
  normal := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_ambient E
    have : IsLocallyNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isLocallyNoetherian_subscheme E.I
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normal_of_smooth_over_normal _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap E.I f) E.normal
  torsionFree := fun U g hg => by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.nonZeroDivisor_modulo_ideal_of_flat E.EE V f E.I E.T E.torsionFree U g ?_
    rw [hT, map_mul, mul_assoc]
    exact Ideal.mul_mem_left _ _ hg
  pure := fun x hx hmin => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_ambient E
    have hx' : f x ∈ (E.I.support : Set E.EE) := by
      simpa [Scheme.IdealSheafData.support_comap] using hx
    have hmin' : ∀ y ∈ f ⁻¹' (E.I.support : Set E.EE), y ⤳ x → y = x := by
      intro y hy hyx
      exact hmin y (by simpa [Scheme.IdealSheafData.support_comap] using hy) hyx
    have hg := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_maximal_generalization_iff E.EE V f (E.I.support : Set E.EE) x).mp ⟨hx', hmin'⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.krullDim_stalk_eq_of_flat_of_minimal_in_fiber f x hg.2]
    exact E.pure (f x) hg.1.1 hg.1.2
  regOff := fun z hz => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_ambient E
    have : IsLocallyNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isLocallyNoetherian_subscheme E.I
    have hkz : E.I.subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap E.I f z) = f ((E.I.comap f).subschemeι z) := by
      rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap_comp_subschemeι, Scheme.Hom.comp_apply]
    have hz' : E.I.subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap E.I f z) ∉ E.EE.zeroLocus (U := ⊤) {E.T} := by
      rw [hkz, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_pullback_section_iff, hT, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.mem_zeroLocus_unit_mul_iff _ _ hw]; exact hz
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.regular_stalk_of_smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap E.I f) z (E.regOff _ hz')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isSetupHom_smoothPullbackSetup (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (V : Scheme.{u}) (f : V ⟶ E.EE) [Smooth f] (T' w : Γ(V, ⊤))
    (hw : IsUnit w) (hT : f.appTop E.T = w * T') (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))
    (hsep : IsSeparated s) (hlft : LocallyOfFiniteType s) (hqc : QuasiCompact s) (hfl : Flat s) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (E := E) (E' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.smoothPullbackSetup E V f T' w hw hT s hsep hlft hqc hfl) f :=
  ⟨inferInstanceAs (Smooth f), ⟨w, hw, hT⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isFlatFF_smoothPullbackSetup (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (V : Scheme.{u}) (f : V ⟶ E.EE) [Smooth f] (T' w : Γ(V, ⊤))
    (hw : IsUnit w) (hT : f.appTop E.T = w * T') (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))
    (hsep : IsSeparated s) (hlft : LocallyOfFiniteType s) (hqc : QuasiCompact s) (hfl : Flat s)
    (hs : s = f ≫ E.s) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.smoothPullbackSetup E V f T' w hw hT s hsep hlft hqc hfl) := by
  have hE' : Flat (E.I.subschemeι ≫ E.s) := hE
  change Flat ((E.I.comap f).subschemeι ≫ s)
  rw [hs, ← Category.assoc, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.subschemeComapMap_comp_subschemeι, Category.assoc]
  infer_instance

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.SmoothPullbackSetups
