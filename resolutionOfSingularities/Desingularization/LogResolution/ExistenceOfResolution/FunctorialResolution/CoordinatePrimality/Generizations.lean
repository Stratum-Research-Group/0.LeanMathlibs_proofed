import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.PrimeCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.Generizations
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

variable {T : Type u} [CommRing T]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.stalkAlgebra (z : Spec (CommRingCat.of T)) :
    Algebra T ((Spec (CommRingCat.of T)).presheaf.stalk z) :=
  StructureSheaf.stalkAlgebra T z

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.stalkAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.asIdeal_isPrime (z : Spec (CommRingCat.of T)) : z.asIdeal.IsPrime := z.isPrime

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.asIdeal_isPrime

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.stalk_isLocalization (z : Spec (CommRingCat.of T)) :
    IsLocalization.AtPrime ((Spec (CommRingCat.of T)).presheaf.stalk z) z.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk T z

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.stalk_isLocalization

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.germ_global_eq_algebraMap (z : Spec (CommRingCat.of T)) (r : T) :
    (Spec (CommRingCat.of T)).presheaf.germ ⊤ z trivial ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom r) =
      algebraMap T _ r := by
  rw [Scheme.ΓSpecIso_inv]
  exact StructureSheaf.algebraMap_germ_apply (R := T) ⊤ z trivial r

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.stalkSpecializes_algebraMap {z z' : Spec (CommRingCat.of T)} (h : z' ⤳ z) (r : T) :
    ((Spec (CommRingCat.of T)).presheaf.stalkSpecializes h).hom (algebraMap T _ r) = algebraMap T _ r :=
  StructureSheaf.toStalk_stalkSpecializes_apply h r

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.mem_of_not_isUnit_stalkSpecializes {z z' : Spec (CommRingCat.of T)} (h : z' ⤳ z)
    (I : Ideal ((Spec (CommRingCat.of T)).presheaf.stalk z)) [hI : I.IsPrime]
    (hz' : z'.asIdeal = I.comap (algebraMap T _)) (a : (Spec (CommRingCat.of T)).presheaf.stalk z)
    (ha : ¬ IsUnit (((Spec (CommRingCat.of T)).presheaf.stalkSpecializes h).hom a)) : a ∈ I := by
  obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.surj z.asIdeal.primeCompl a
  simp only at hts
  have hle : z'.asIdeal ≤ z.asIdeal := (PrimeSpectrum.le_iff_specializes z' z).mpr h
  have e := congrArg ((Spec (CommRingCat.of T)).presheaf.stalkSpecializes h).hom hts
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.stalkSpecializes_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.stalkSpecializes_algebraMap] at e
  by_cases ht : t ∈ z'.asIdeal
  · rw [hz'] at ht
    have hm : a * algebraMap T _ (s : T) ∈ I := hts ▸ ht
    rcases hI.mem_or_mem hm with h1 | h1
    · exact h1
    · exact absurd (hle (hz' ▸ h1 : (s : T) ∈ z'.asIdeal)) s.2
  · have hu : IsUnit (algebraMap T ((Spec (CommRingCat.of T)).presheaf.stalk z') t) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ z'.asIdeal t).mpr ht
    rw [← e] at hu
    exact absurd (IsUnit.mul_iff.mp hu).1 ha

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint (z : Spec (CommRingCat.of T)) (I : Ideal ((Spec (CommRingCat.of T)).presheaf.stalk z))
    [hI : I.IsPrime] : Spec (CommRingCat.of T) :=
  (⟨I.comap (algebraMap T _), Ideal.comap_isPrime _ _⟩ : PrimeSpectrum T)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint_asIdeal (z : Spec (CommRingCat.of T)) (I : Ideal ((Spec (CommRingCat.of T)).presheaf.stalk z))
    [hI : I.IsPrime] : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint z I).asIdeal = I.comap (algebraMap T _) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint_specializes (z : Spec (CommRingCat.of T)) (I : Ideal ((Spec (CommRingCat.of T)).presheaf.stalk z))
    [hI : I.IsPrime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint z I ⤳ z := by
  refine (PrimeSpectrum.le_iff_specializes (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint z I) z).mp ?_
  intro t ht
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ z.asIdeal t).mp (le_maximalIdeal hI.ne_top ht)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.mem_support_of_mem_asIdeal (J : (Spec (CommRingCat.of T)).IdealSheafData) (g : T)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec J = (Ideal.span {g} : Set T)) (z : Spec (CommRingCat.of T)) (hg : g ∈ z.asIdeal) :
    z ∈ (J.support : Set (Spec (CommRingCat.of T))) := by
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen T)
    (show z ∈ (⊤ : Scheme.Opens _) from trivial), Scheme.mem_zeroLocus_iff]
  intro f hf hzf
  obtain ⟨r, rfl⟩ : ∃ r : T, (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom r = f :=
    ⟨(Scheme.ΓSpecIso (CommRingCat.of T)).hom.hom f, (Scheme.ΓSpecIso (CommRingCat.of T)).hom_inv_id_apply f⟩
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of T)).hom.hom ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom r) ∈
      (Ideal.span {g} : Set T) := hJ ▸ ⟨_, hf, rfl⟩
  have e1 : (Scheme.ΓSpecIso (CommRingCat.of T)).hom.hom ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom r) = r := by
    simp
  rw [e1] at h1
  have h2 : r ∈ z.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hg h1
  have h3 := (Scheme.mem_basicOpen_top _ _ z).mp hzf
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.germ_global_eq_algebraMap] at h3
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ z.asIdeal _).mp h3 h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.Generizations
