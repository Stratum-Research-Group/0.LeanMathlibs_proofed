import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Subschemes
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian {X : Scheme.{u}} {R : Type u} [CommRing R] [IsNoetherianRing R]
    (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] : IsLocallyNoetherian X := by
  refine ⟨fun U => ?_⟩
  have h1 : (f.appLE ⊤ U (by simp)).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_› ⟨⊤, isAffineOpen_top _⟩ U _
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U (by simp)).hom.FiniteType :=
    h1.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2)
  let := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  have : Algebra.FiniteType R Γ(X, U) := h2
  exact Algebra.FiniteType.isNoetherianRing R _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.germ_pullback_global_section {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (t : Γ(Y, ⊤)) :
    X.presheaf.germ ⊤ x trivial (f.appTop t) = f.stalkMap x (Y.presheaf.germ ⊤ (f x) trivial t) :=
  (f.germ_stalkMap_apply ⊤ x trivial t).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_global_section_iff {X : Scheme.{u}} (t : Γ(X, ⊤)) (x : X) :
    x ∈ X.zeroLocus (U := ⊤) {t} ↔ ¬ IsUnit (X.presheaf.germ ⊤ x trivial t) := by
  rw [Scheme.zeroLocus_singleton]
  simp [Scheme.mem_basicOpen]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_pullback_section_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (t : Γ(Y, ⊤)) (x : X) :
    x ∈ X.zeroLocus (U := ⊤) {f.appTop t} ↔ f x ∈ Y.zeroLocus (U := ⊤) {t} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_global_section_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_global_section_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.germ_pullback_global_section, isUnit_map_iff]

section
variable {Y X : Scheme.{u}} (f : Y ⟶ X) [Etale f] (y : Y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isRegularLocalRing_stalk_of_etale [IsLocallyNoetherian Y] (h : IsRegularLocalRing (X.presheaf.stalk (f y))) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  let : Algebra (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := Flat.stalkMap f y
  have : Algebra.EssFiniteType (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    LocallyOfFiniteType.stalkMap f y
  have : Algebra.FormallyUnramified (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    FormallyUnramified.stalkMap f y
  exact _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_of_flat_formallyUnramified (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.ringKrullDim_stalk_eq_of_etale [IsLocallyNoetherian Y] (h : IsRegularLocalRing (X.presheaf.stalk (f y))) :
    ringKrullDim (Y.presheaf.stalk y) = ringKrullDim (X.presheaf.stalk (f y)) := by
  let : Algebra (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := Flat.stalkMap f y
  have : Algebra.EssFiniteType (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    LocallyOfFiniteType.stalkMap f y
  have : Algebra.FormallyUnramified (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    FormallyUnramified.stalkMap f y
  exact _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ringKrullDim_eq_of_flat_formallyUnramified (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.stalkMap_notMem_maximalIdeal_sq_of_etale (t : X.presheaf.stalk (f y)) (ht : t ∉ maximalIdeal (X.presheaf.stalk (f y)) ^ 2) :
    f.stalkMap y t ∉ maximalIdeal (Y.presheaf.stalk y) ^ 2 := by
  let : Algebra (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := Flat.stalkMap f y
  have : Algebra.FormallyUnramified (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    FormallyUnramified.stalkMap f y
  have : Module.FaithfullyFlat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Algebra.EssFiniteType (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    LocallyOfFiniteType.stalkMap f y
  intro hmem
  apply ht
  have hm : maximalIdeal (Y.presheaf.stalk y) =
      (maximalIdeal (X.presheaf.stalk (f y))).map (algebraMap _ _) :=
    (Algebra.FormallyUnramified.map_maximalIdeal).symm
  rw [hm, ← Ideal.map_pow] at hmem
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := Y.presheaf.stalk y)
    (maximalIdeal (X.presheaf.stalk (f y)) ^ 2)]
  exact hmem

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
