import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.CoproductSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EmbeddedSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Subschemes
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.StrictTransformSubscheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.DisjointUnionSetup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.pullbackSetupAlongEtale (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalOfSmooth.{u}) (hRd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u})
    (hTF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.NonZeroDivisorModuloIdealOfFlat.{u}) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (V : Scheme.{u}) (f : V ⟶ E.EE) [Etale f]
    (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (hsep : IsSeparated s) (hlft : LocallyOfFiniteType s)
    (hqc : QuasiCompact s) (hfl : Flat s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p where
  EE := V
  s := s
  sep := hsep
  lft := hlft
  qc := hqc
  flat := hfl
  reg := fun x => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_ambient E
    have : IsLocallyNoetherian V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian s
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isRegularLocalRing_stalk_of_etale f x (E.reg (f x))
  T := f.appTop E.T
  p_mem := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp E.p_mem
    refine Ideal.mem_span_singleton'.mpr ⟨f.appTop a, ?_⟩
    rw [← map_mul, ha, map_natCast]
  T_param := fun x hx => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_pullback_section_iff] at hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.germ_pullback_global_section]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.stalkMap_notMem_maximalIdeal_sq_of_etale f x _ (E.T_param (f x) hx)
  I := E.I.comap f
  c := E.c
  c_pos := E.c_pos
  red := by
    obtain ⟨k, hk, -, hke, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap E.I f _ rfl
    have : Etale k := hke inferInstance
    have := E.red
    exact hRd _ _ k
  normal := by
    obtain ⟨k, hk, -, hke, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap E.I f _ rfl
    have : Etale k := hke inferInstance
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_ambient E
    have : IsLocallyNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isLocallyNoetherian_subscheme E.I
    exact hN _ _ k E.normal
  torsionFree := hTF E.EE V f E.I E.T E.torsionFree
  pure := fun x hx hmin => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_ambient E
    have : IsLocallyNoetherian V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian s
    have hx' : f x ∈ (E.I.support : Set E.EE) := by
      simpa [Scheme.IdealSheafData.support_comap] using hx
    have hmin' : ∀ y ∈ f ⁻¹' (E.I.support : Set E.EE), y ⤳ x → y = x := by
      intro y hy hyx
      exact hmin y (by simpa [Scheme.IdealSheafData.support_comap] using hy) hyx
    have hg := (hG E.EE V f (E.I.support : Set E.EE) x).mp ⟨hx', hmin'⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.ringKrullDim_stalk_eq_of_etale f x (E.reg (f x))]
    exact E.pure (f x) hg.1.1 hg.1.2
  regOff := fun z hz => by
    obtain ⟨k, hk, -, hke, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap E.I f _ rfl
    have : Etale k := hke inferInstance
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_ambient E
    have : IsLocallyNoetherian V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian s
    have : IsLocallyNoetherian (E.I.comap f).subscheme := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isLocallyNoetherian_subscheme _
    have hkz : E.I.subschemeι (k z) = f ((E.I.comap f).subschemeι z) := by
      rw [← Scheme.Hom.comp_apply, hk, Scheme.Hom.comp_apply]
    have hz' : E.I.subschemeι (k z) ∉ E.EE.zeroLocus (U := ⊤) {E.T} := by
      rw [hkz, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_pullback_section_iff]; exact hz
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isRegularLocalRing_stalk_of_etale k z (E.regOff (k z) hz')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isSetupMorphism_pullbackSetupAlongEtale (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalOfSmooth.{u}) (hRd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u})
    (hTF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.NonZeroDivisorModuloIdealOfFlat.{u}) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (V : Scheme.{u}) (f : V ⟶ E.EE) [Etale f]
    (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (hsep : IsSeparated s) (hlft : LocallyOfFiniteType s)
    (hqc : QuasiCompact s) (hfl : Flat s) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (E := E) (E' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.pullbackSetupAlongEtale hN hRd hG hTF E V f s hsep hlft hqc hfl) f :=
  ⟨inferInstanceAs (Smooth f), ⟨1, isUnit_one, (one_mul _).symm⟩, rfl⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isZariskiLocalAtSource_etale : IsZariskiLocalAtSource (@Etale.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource
instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isZariskiLocalAtSource_flat : IsZariskiLocalAtSource (@Flat.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource
instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isZariskiLocalAtSource_locallyOfFiniteType : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtSource

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.etale_coprod_desc_id {X Y : Scheme.{u}} (g : Y ⟶ X) [Etale g] : Etale (coprod.desc (𝟙 X) g) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.coprod_desc_of_zariski_local (P := @Etale) _ _ inferInstance ‹_›

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.disjointUnionSetup (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalOfSmooth.{u}) (hRd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u})
    (hTF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.NonZeroDivisorModuloIdealOfFlat.{u}) (E U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (al : U.EE ⟶ E.EE) [Etale al] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p :=
  have := E.sep; have := U.sep; have := E.qc; have := U.qc
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.pullbackSetupAlongEtale hN hRd hG hTF E (E.EE ⨿ U.EE) (coprod.desc (𝟙 E.EE) al) (coprod.desc E.s U.s)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isSeparated_coprod_desc _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.coprod_desc_of_zariski_local (P := @LocallyOfFiniteType) _ _ E.lft U.lft)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.quasiCompact_coprod_desc _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.coprod_desc_of_zariski_local (P := @Flat) _ _ E.flat U.flat)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.DisjointUnionSetup
