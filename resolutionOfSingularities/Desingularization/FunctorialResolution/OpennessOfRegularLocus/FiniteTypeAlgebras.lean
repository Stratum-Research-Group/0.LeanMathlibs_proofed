import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Mathlib
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.OpennessOfRegularLocus

theorem isOpen_regularLocus_of_finiteType (h1 : Desingularization.FunctorialResolution.Ingredients.RegularIffFreeDifferentials.{u}) (k : Type u) [Field k] [PerfectField k]
    (A : Type u) [CommRing A] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A] :
    IsOpen {p : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime p.asIdeal)} := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Module.FinitePresentation A Ω[A⁄k] := Module.finitePresentation_of_finite A _
  convert (Module.isOpen_freeLocus (R := A) (M := Ω[A⁄k])) using 1
  ext p
  haveI := KaehlerDifferential.isLocalizedModule_map k A (Localization.AtPrime p.asIdeal)
    p.asIdeal.primeCompl
  rw [Set.mem_ofPred_eq, h1 k A p.asIdeal,
    Module.mem_freeLocus_of_isLocalization p (Localization.AtPrime p.asIdeal) _
      (KaehlerDifferential.map k k A (Localization.AtPrime p.asIdeal))]

theorem nonempty_stalk_ringEquiv_localization {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)) :
    Nonempty (S.presheaf.stalk (hU.fromSpec p) ≃+* Localization.AtPrime p.asIdeal) := by
  have hp : hU.fromSpec p ∈ U := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨p, rfl⟩
  letI : Algebra Γ(S, U) (S.presheaf.stalk (hU.fromSpec p)) := (S.presheaf.germ U _ hp).hom.toAlgebra
  haveI : IsLocalization p.asIdeal.primeCompl (S.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hp
  exact ⟨(IsLocalization.algEquiv p.asIdeal.primeCompl _ (Localization.AtPrime p.asIdeal)).toRingEquiv⟩

theorem finiteType_sections_of_locallyOfFiniteType {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType s] {U : X.Opens} (hU : IsAffineOpen U) :
    ((s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).FiniteType := by
  refine RingHom.FiniteType.comp (s.finiteType_appLE (isAffineOpen_top _) hU _) ?_
  refine RingHom.FiniteType.of_surjective _ fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x, ?_⟩
  simp

theorem regularLocus_isOpen_of_differentials (h1 : Desingularization.FunctorialResolution.Ingredients.RegularIffFreeDifferentials.{u}) : Desingularization.FunctorialResolution.Ingredients.RegularLocusOpen.{u} := by
  unfold Desingularization.FunctorialResolution.Ingredients.RegularLocusOpen
  intro k _ _ X s _ _
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hU, hxU, -⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) (Opens.mem_top x)
  have hU' : IsAffineOpen U := hU
  letI : Algebra k Γ(X, U) :=
    ((s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  haveI : Algebra.FiniteType k Γ(X, U) := finiteType_sections_of_locallyOfFiniteType s hU'
  have hopen := isOpen_regularLocus_of_finiteType h1 k Γ(X, U)
  refine ⟨hU'.fromSpec '' {p : PrimeSpectrum Γ(X, U) |
      IsRegularLocalRing (Localization.AtPrime p.asIdeal)}, ?_, ?_, ?_⟩
  · rintro _ ⟨(p : PrimeSpectrum Γ(X, U)), hp, rfl⟩
    obtain ⟨e⟩ := nonempty_stalk_ringEquiv_localization hU' p
    haveI : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := hp
    exact IsRegularLocalRing.of_ringEquiv e.symm
  · haveI := hU'.isOpenImmersion_fromSpec
    exact hU'.fromSpec.isOpenEmbedding.isOpenMap _ hopen
  · refine ⟨hU'.primeIdealOf ⟨x, hxU⟩, ?_, hU'.fromSpec_primeIdealOf ⟨x, hxU⟩⟩
    obtain ⟨e⟩ := nonempty_stalk_ringEquiv_localization hU' (hU'.primeIdealOf ⟨x, hxU⟩)
    rw [hU'.fromSpec_primeIdealOf ⟨x, hxU⟩] at e
    haveI : IsRegularLocalRing (X.presheaf.stalk x) := hx
    exact IsRegularLocalRing.of_ringEquiv e

end Desingularization.FunctorialResolution.OpennessOfRegularLocus
