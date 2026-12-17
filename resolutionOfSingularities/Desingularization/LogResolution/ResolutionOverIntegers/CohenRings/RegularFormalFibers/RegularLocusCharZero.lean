import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.OpenRegularLocusGeneric
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfSmoothOverField
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
namespace RegularLocusOpen

theorem isOpen_regularLocus_of_charZero (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (D : Type u) [CommRing D] [IsDomain D] [Algebra O D] [Algebra.FiniteType O D] (π : O) (hπ : Irreducible π)
    (h0 : algebraMap O D π ≠ 0) :
    ∃ U : Set (PrimeSpectrum D), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus D := by
  classical
  let K := FractionRing O
  let πD := algebraMap O D π
  let E := Localization.Away πD
  have hπE : IsUnit (algebraMap O E π) := by
    rw [IsScalarTower.algebraMap_apply O D E]
    exact IsLocalization.Away.algebraMap_isUnit πD
  have hunit : ∀ a : nonZeroDivisors O, IsUnit (algebraMap O E a) := by
    intro a
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero a) hπ
    have : IsUnit (algebraMap O E ((a : O) * u)) := by rw [hu, map_pow]; exact hπE.pow n
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  let ι : K →+* E := IsLocalization.lift hunit
  let _ : Algebra K E := ι.toAlgebra
  have : IsScalarTower O K E := IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq hunit a).symm)
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective O K)
  have hle : Submonoid.powers πD ≤ nonZeroDivisors D := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain E := IsLocalization.isDomain_localization hle
  have : Algebra.FiniteType O E := Algebra.FiniteType.trans (S := D) inferInstance inferInstance
  have : Algebra.FiniteType K E := Algebra.FiniteType.of_restrictScalars_finiteType O K E
  have : Algebra.FinitePresentation K E := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hsub : (⊥ : Ideal E).primeCompl = nonZeroDivisors E := by
    ext x
    rw [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero, Ideal.mem_bot]
  have : IsLocalization (⊥ : Ideal E).primeCompl (FractionRing E) := by
    rw [hsub]; infer_instance
  have : Algebra.EssFiniteType K (FractionRing E) := Algebra.EssFiniteType.comp K E (FractionRing E)
  have : Algebra.FormallySmooth K (FractionRing E) := Algebra.FormallySmooth.of_perfectField
  have : Algebra.IsSmoothAt K (⊥ : Ideal E) := Algebra.FormallySmooth.of_equiv
    ((IsLocalization.algEquiv (⊥ : Ideal E).primeCompl (FractionRing E)
      (Localization.AtPrime (⊥ : Ideal E))).restrictScalars K)
  obtain ⟨e, he, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth K (⊥ : Ideal E)
  have he0 : e ≠ 0 := fun h => he (h ▸ (⊥ : Ideal E).zero_mem)
  obtain ⟨⟨d, s⟩, hds⟩ := IsLocalization.surj (Submonoid.powers πD) e
  have hsu : IsUnit (algebraMap D E (s : D)) := IsLocalization.map_units E s
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [map_zero] at hds
    exact he0 ((hsu.mul_left_eq_zero).1 hds)
  refine ⟨PrimeSpectrum.basicOpen (πD * d), (PrimeSpectrum.basicOpen (πD * d)).isOpen,
    ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    show πD * d ∉ (⊥ : Ideal D)
    rw [Ideal.mem_bot]
    exact mul_ne_zero h0 hd0
  · intro y hy
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hy
    have hπy : πD ∉ y.asIdeal := fun h => hy (Ideal.mul_mem_right _ _ h)
    have hdy : d ∉ y.asIdeal := fun h => hy (Ideal.mul_mem_left _ _ h)
    have hdisj1 : Disjoint (Submonoid.powers πD : Set D) (y.asIdeal : Set D) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hn
      exact hπy (y.isPrime.mem_of_pow_mem n hn)
    let y1 : Ideal E := y.asIdeal.map (algebraMap D E)
    have : y1.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ E _ y.isPrime hdisj1
    have hy1 : y1.comap (algebraMap D E) = y.asIdeal :=
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers πD) E y.isPrime hdisj1
    have hey : e ∉ y1 := by
      intro h
      apply hdy
      rw [← hy1, Ideal.mem_comap, ← hds]
      exact Ideal.mul_mem_right _ _ h
    let Ee := Localization.Away e
    have hdisj2 : Disjoint (Submonoid.powers e : Set E) (y1 : Set E) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hn
      exact hey (this.mem_of_pow_mem n hn)
    let y2 : Ideal Ee := y1.map (algebraMap E Ee)
    have : y2.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ Ee _ inferInstance hdisj2
    have hy2 : y2.comap (algebraMap E Ee) = y1 :=
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers e) Ee inferInstance hdisj2
    have hreg2 : IsRegularLocalRing (Localization.AtPrime y2) :=
      FunctorialResolution.RegularOfSmooth.regularOfSmoothOverField FunctorialResolution.regularIffOfFlatRegularClosedFiber K Ee y2
    have hreg1 : IsRegularLocalRing (Localization.AtPrime y1) :=
      isRegularLocalRing_atPrime_of_isLocalization (Submonoid.powers e) y1 y2 hy2 hreg2
    exact isRegularLocalRing_atPrime_of_isLocalization (Submonoid.powers πD) y.asIdeal y1 hy1 hreg1

end RegularLocusOpen
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
