import Desingularization.LocalUniformization.PerfectBaseField
import Mathlib
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
universe u
namespace RegularLocusIsOpen

theorem nonempty_stalk_ringEquiv_localization {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)) :
    Nonempty (S.presheaf.stalk (hU.fromSpec p) ≃+* Localization.AtPrime p.asIdeal) := by
  have hmem : hU.fromSpec p ∈ (U : Set S) := hU.range_fromSpec ▸ Set.mem_range_self p
  let : Algebra Γ(S, U) (S.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨hU.fromSpec p, hmem⟩
  have h := hU.isLocalization_stalk' p hmem
  exact ⟨(@IsLocalization.algEquiv _ _ _ _ _ _ h (Localization.AtPrime p.asIdeal) _ _ _).toRingEquiv⟩

theorem finiteType_sections_functionFieldModel {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) {U : S.Opens} (hU : IsAffineOpen U) :
    ((M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).FiniteType := by
  have h1 := HasRingHomProperty.appLE @LocallyOfFiniteType M.s M.ft
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  refine h1.comp (RingHom.FiniteType.of_surjective _ fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x, ?_⟩)
  simp

theorem regularLocusIsOpen_of_primeSpectrum (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
    (hA : ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
      IsOpen {p : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime p.asIdeal)}) : Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen k := by
  unfold Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen
  intro K _ _ S _ M
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (by simp)
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : IsDomain Γ(S, U) := IsIntegral.component_integral U
  let : Algebra k Γ(S, U) :=
    ((M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  have : Algebra.FiniteType k Γ(S, U) := finiteType_sections_functionFieldModel M hU
  have hreg : ∀ p : PrimeSpectrum Γ(S, U), IsRegularLocalRing (S.presheaf.stalk (hU.fromSpec p)) ↔
      IsRegularLocalRing (Localization.AtPrime p.asIdeal) := by
    intro p
    obtain ⟨e⟩ := nonempty_stalk_ringEquiv_localization hU p
    constructor
    · intro h
      exact IsRegularLocalRing.of_ringEquiv e
    · intro h
      exact IsRegularLocalRing.of_ringEquiv e.symm
  refine ⟨hU.fromSpec '' {p : PrimeSpectrum Γ(S, U) | IsRegularLocalRing (Localization.AtPrime p.asIdeal)}, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hreg p).2 hp
  · exact hU.fromSpec.isOpenEmbedding.isOpenMap _ (hA Γ(S, U))
  · refine ⟨hU.primeIdealOf ⟨x, hxU⟩, (hreg _).1 ?_, hU.fromSpec_primeIdealOf ⟨x, hxU⟩⟩
    rw [hU.fromSpec_primeIdealOf ⟨x, hxU⟩]
    exact hx

end RegularLocusIsOpen
end Desingularization.SemistableReduction.SchemeModels
