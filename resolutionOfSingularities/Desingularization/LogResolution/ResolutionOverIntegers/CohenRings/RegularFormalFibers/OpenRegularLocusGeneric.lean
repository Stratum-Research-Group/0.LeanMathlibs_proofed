import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FormalFiberRegularityProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusFiniteEssFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFiniteRings.FrobeniusFiniteQuasiExcellence
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
namespace RegularLocusOpen

theorem bot_mem_regularLocus (D : Type u) [CommRing D] [IsDomain D] [IsNoetherianRing D] :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ regularLocus D := by
  show IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal D))
  have : IsNoetherianRing (Localization.AtPrime (⊥ : Ideal D)) :=
    IsLocalization.isNoetherianRing (⊥ : Ideal D).primeCompl _ inferInstance
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (⊥ : Ideal D), Ideal.map_bot,
    Submodule.spanFinrank_bot]
  exact_mod_cast ringKrullDim_nonneg_of_nontrivial

theorem isRegularLocalRing_atPrime_of_isLocalization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S]
    (Q : Ideal R) [Q.IsPrime] (q : Ideal S) [q.IsPrime] (hq : q.comap (algebraMap R S) = Q)
    (h : IsRegularLocalRing (Localization.AtPrime q)) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  have : IsLocalization.AtPrime (Localization.AtPrime q) Q := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := M)
      (S := S) (Localization.AtPrime q) q
    exact hq.symm
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime q)
      (Localization.AtPrime Q)).toRingEquiv

theorem exists_isOpen_nonempty_subset_regularLocus (hK : FrobeniusFiniteFiniteType.IsQuasiExcellentOfFrobeniusFinite.{u}) (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O]
    [IsDomain O]
    [IsDiscreteValuationRing O] [CharP (ResidueField O) p] (hF : IsFrobeniusFinite p (ResidueField O))
    (D : Type u) [CommRing D] [IsDomain D] [Algebra O D] [Algebra.FiniteType O D] (π : O)
    (hπ : Irreducible π)
    (h0 : algebraMap O D π = 0) :
    ∃ U : Set (PrimeSpectrum D), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus D := by
  have hmax : maximalIdeal O = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have hker : ∀ a ∈ maximalIdeal O, algebraMap O D a = 0 := by
    intro a ha
    rw [hmax, Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul, h0, zero_mul]
  let φ : ResidueField O →+* D := Ideal.Quotient.lift (maximalIdeal O) (algebraMap O D) hker
  let _ : Algebra (ResidueField O) D := φ.toAlgebra
  have : IsScalarTower O (ResidueField O) D := IsScalarTower.of_algebraMap_eq (fun a => by
    show algebraMap O D a = φ (Ideal.Quotient.mk _ a)
    exact (Ideal.Quotient.lift_mk _ _ _).symm)
  have : Algebra.FiniteType (ResidueField O) D :=
    Algebra.FiniteType.of_restrictScalars_finiteType O _ D
  have : Algebra.EssFiniteType (ResidueField O) D := Algebra.EssFiniteType.of_finiteType _ _
  have : CharP D p := charP_of_injective_algebraMap (algebraMap (ResidueField O) D).injective p
  have hfr : (frobenius D p).Finite := frobenius_finite_of_essFiniteType (p := p) (ResidueField O) D hF
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing O D
  obtain ⟨_, _, hJ2⟩ := hK p D hfr
  exact ⟨regularLocus D, hJ2 D, ⟨_, bot_mem_regularLocus D⟩, le_rfl⟩

end RegularLocusOpen
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
