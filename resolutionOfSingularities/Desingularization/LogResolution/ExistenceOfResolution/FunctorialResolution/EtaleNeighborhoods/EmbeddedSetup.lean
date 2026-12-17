import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Subschemes
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.StrictTransformSubscheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EmbeddedSetup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.NonZeroDivisorModuloIdealOfFlat : Prop :=
  ∀ (X Y : Scheme.{u}) (f : Y ⟶ X) [Flat f] (I : X.IdealSheafData) (T : Γ(X, ⊤)),
    (∀ (U : X.affineOpens) (g : Γ(X, U.1)), X.presheaf.map (homOfLE le_top).op T * g ∈ I.ideal U →
      g ∈ I.ideal U) →
    ∀ (U : Y.affineOpens) (g : Γ(Y, U.1)),
      Y.presheaf.map (homOfLE le_top).op (f.appTop T) * g ∈ (I.comap f).ideal U → g ∈ (I.comap f).ideal U

variable {p : ℕ} [Fact p.Prime]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isNoetherianRing_intLocalizationAtPrime : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_ambient (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) : IsLocallyNoetherian E.EE := by
  have := E.lft
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian E.s

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.embeddedSetupOfEtale (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalOfSmooth.{u}) (hRd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u})
    (hTF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.NonZeroDivisorModuloIdealOfFlat.{u}) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (V : Scheme.{u}) [IsAffine V] (f : V ⟶ E.EE) [Etale f] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p where
  EE := V
  s := f ≫ E.s
  sep := by
    have := E.sep
    infer_instance
  lft := by
    have := E.lft
    infer_instance
  qc := by
    infer_instance
  flat := by
    have := E.flat
    infer_instance
  reg := fun x => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_ambient E
    have : IsLocallyNoetherian V := by
      have := E.lft
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian (f ≫ E.s)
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
    have : IsLocallyNoetherian V := by
      have := E.lft
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian (f ≫ E.s)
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
    have : IsLocallyNoetherian V := by
      have := E.lft
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian (f ≫ E.s)
    have : IsLocallyNoetherian (E.I.comap f).subscheme := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isLocallyNoetherian_subscheme _
    have hkz : E.I.subschemeι (k z) = f ((E.I.comap f).subschemeι z) := by
      rw [← Scheme.Hom.comp_apply, hk, Scheme.Hom.comp_apply]
    have hz' : E.I.subschemeι (k z) ∉ E.EE.zeroLocus (U := ⊤) {E.T} := by
      rw [hkz, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_pullback_section_iff]; exact hz
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isRegularLocalRing_stalk_of_etale k z (E.regOff (k z) hz')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isSetupHom_embeddedSetupOfEtale (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalOfSmooth.{u}) (hRd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u})
    (hTF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.NonZeroDivisorModuloIdealOfFlat.{u}) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (V : Scheme.{u}) [IsAffine V] (f : V ⟶ E.EE) [Etale f] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (E := E) (E' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.embeddedSetupOfEtale hN hRd hG hTF E V f) f :=
  ⟨inferInstanceAs (Smooth f), ⟨1, isUnit_one, (one_mul _).symm⟩, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EmbeddedSetup
