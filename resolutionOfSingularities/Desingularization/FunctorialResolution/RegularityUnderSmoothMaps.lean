import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution

private lemma regularIffUnderSmooth_stalk_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    IsRegularLocalRing (X.presheaf.stalk x) ↔
      IsRegularLocalRing (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal) := by
  letI := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  let e := IsLocalization.algEquiv (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
  constructor
  · intro h
    exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  · intro h
    exact IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv

private lemma regularIffUnderSmooth_free_iff_of_eq {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {p p' : Ideal A} [p.IsPrime] [p'.IsPrime] (h : p = p') :
    Module.Free (Localization.AtPrime p) Ω[Localization.AtPrime p⁄k] ↔
      Module.Free (Localization.AtPrime p') Ω[Localization.AtPrime p'⁄k] := by
  subst h
  rfl

private lemma regularIffUnderSmooth_finiteType {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX] {U : X.Opens} (hU : IsAffineOpen U) :
    ((sX.appLE ⊤ U (fun _ _ => trivial)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).FiniteType := by
  refine RingHom.FiniteType.comp ?_ ?_
  · exact HasRingHomProperty.appLE (P := @LocallyOfFiniteType) sX ‹_›
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ _
  · refine RingHom.FiniteType.of_surjective _ ?_
    intro y
    exact ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom y, by simp⟩

theorem regular_iff_under_smooth_of_differentials (h1 : Desingularization.FunctorialResolution.Ingredients.RegularIffFreeDifferentials.{u}) (h2 : Desingularization.FunctorialResolution.Ingredients.FreeDifferentialsSmoothAscent.{u}) :
    Desingularization.FunctorialResolution.Ingredients.RegularIffRegularUnderSmooth.{u} := by
  unfold Desingularization.FunctorialResolution.Ingredients.RegularIffFreeDifferentials at h1
  unfold Desingularization.FunctorialResolution.Ingredients.FreeDifferentialsSmoothAscent at h2
  unfold Desingularization.FunctorialResolution.Ingredients.RegularIffRegularUnderSmooth
  intro k _ _ X Y sX sY _ _ _ _ f _ hcomp x
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ V from hyV) (f ⁻¹ᵁ V).isOpen
  have e : U ≤ f ⁻¹ᵁ V := hUV
  haveI : _root_.IsReduced Γ(X, U) := AlgebraicGeometry.IsReduced.component_reduced U
  haveI : _root_.IsReduced Γ(Y, V) := AlgebraicGeometry.IsReduced.component_reduced V
  letI : Algebra k Γ(Y, V) := ((sY.appLE ⊤ V (fun _ _ => trivial)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  letI : Algebra k Γ(X, U) := ((sX.appLE ⊤ U (fun _ _ => trivial)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  haveI : IsScalarTower k Γ(Y, V) Γ(X, U) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    subst hcomp
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
      ← RingHom.comp_assoc]
    congr 1
    exact congrArg CommRingCat.Hom.hom
      (Scheme.Hom.appLE_comp_appLE f sY ⊤ V U (show V ≤ sY ⁻¹ᵁ ⊤ from fun _ _ => trivial) e).symm
  haveI : Algebra.FiniteType k Γ(X, U) :=
    RingHom.finiteType_algebraMap.mp (regularIffUnderSmooth_finiteType sX hU)
  haveI : Algebra.FiniteType k Γ(Y, V) :=
    RingHom.finiteType_algebraMap.mp (regularIffUnderSmooth_finiteType sY hV)
  haveI : Algebra.Smooth Γ(Y, V) Γ(X, U) :=
    RingHom.Smooth.toAlgebra (Smooth.smooth_appLE f hV hU e)
  have hcomap : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.comap (algebraMap Γ(Y, V) Γ(X, U)) =
      (hV.primeIdealOf ⟨f x, e hxU⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE (f := f) V hV U hU e hxU)
  exact (regularIffUnderSmooth_stalk_iff hU x hxU).trans
    ((h1 k Γ(X, U) _).trans
      ((h2 k Γ(Y, V) Γ(X, U) _).trans
        ((regularIffUnderSmooth_free_iff_of_eq hcomap).trans
          ((h1 k Γ(Y, V) _).symm.trans (regularIffUnderSmooth_stalk_iff hV (f x) (e hxU)).symm))))

end Desingularization.FunctorialResolution
