import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussExtensionDescentProperties
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.GoingDown
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPrime
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction MvPolynomial IsLocalRing
universe u

section
variable {A : Type*} [CommRing A] [IsLocalRing A] (n : ℕ)

theorem map_C_maximalIdeal_eq_ker_map_residue :
    (maximalIdeal A).map (C : A →+* MvPolynomial (Fin n) A) =
      RingHom.ker (MvPolynomial.map (residue A) : MvPolynomial (Fin n) A →+* _) := by
  rw [MvPolynomial.ker_map, ker_residue]

instance instIsPrimeMapCMaximalIdeal : ((maximalIdeal A).map (C : A →+* MvPolynomial (Fin n) A)).IsPrime := by
  rw [map_C_maximalIdeal_eq_ker_map_residue]
  exact RingHom.ker_isPrime _

theorem height_map_C_maximalIdeal [IsNoetherianRing A] :
    ((maximalIdeal A).map (C : A →+* MvPolynomial (Fin n) A)).height = (maximalIdeal A).height := by
  have : ((maximalIdeal A).map (C : A →+* MvPolynomial (Fin n) A)).LiesOver (maximalIdeal A) :=
    ⟨Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' Ideal.le_comap_map⟩
  have : IsNoetherianRing (MvPolynomial (Fin n) A) := isNoetherianRing_fin
  have : Algebra.HasGoingDown A (MvPolynomial (Fin n) A) := inferInstance
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A)
    ((maximalIdeal A).map (C : A →+* MvPolynomial (Fin n) A))]
  have e : (maximalIdeal A).map (algebraMap A (MvPolynomial (Fin n) A)) =
    (maximalIdeal A).map (C : A →+* MvPolynomial (Fin n) A) := rfl
  rw [e, Ideal.map_quotient_self, Ideal.height_bot, add_zero]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
variable (R : Subalgebra k K) [IsLocalRing R]

noncomputable abbrev gaussPrime : Ideal (MvPolynomial (Fin j) R) := (maximalIdeal R).map C

theorem mem_gaussPrime_iff {b : MvPolynomial (Fin j) R} : b ∈ gaussPrime (j := j) R ↔ reduction R b = 0 := by
  rw [gaussPrime, map_C_maximalIdeal_eq_ker_map_residue, RingHom.mem_ker]; rfl

noncomputable def evalGaussPoint : MvPolynomial (Fin j) R →+* gaussPoint (j := j) R :=
  (evalPolynomial R).codRestrict (gaussPoint (j := j) R) fun a =>
    ⟨a, 1, reduction_one_ne_zero R, by rw [map_one, div_one]⟩

theorem coe_evalGaussPoint (a : MvPolynomial (Fin j) R) : (evalGaussPoint R a : RationalFunctionField K j) = evalPolynomial R a := rfl

theorem isUnit_evalGaussPoint_of_mem_primeCompl (b : (gaussPrime (j := j) R).primeCompl) : IsUnit (evalGaussPoint R (b : MvPolynomial (Fin j) R)) := by
  have hb : reduction R (b : MvPolynomial (Fin j) R) ≠ 0 := fun h => b.2 ((mem_gaussPrime_iff R).2 h)
  have hx : evalPolynomial R 1 / evalPolynomial R b ∈ gaussPoint (j := j) R := div_mem_gaussPoint R hb
  have e : evalPolynomial R (b : MvPolynomial (Fin j) R) * (evalPolynomial R 1 / evalPolynomial R b) = 1 := by
    rw [map_one, mul_one_div_cancel (evalPolynomial_ne_zero_of_reduction_ne_zero R hb)]
  exact IsUnit.of_mul_eq_one (b := (⟨_, hx⟩ : gaussPoint (j := j) R)) (Subtype.ext e)

noncomputable def localizationToGaussPoint : Localization.AtPrime (gaussPrime (j := j) R) →+* gaussPoint (j := j) R :=
  IsLocalization.lift (M := (gaussPrime (j := j) R).primeCompl) (isUnit_evalGaussPoint_of_mem_primeCompl R)

theorem bijective_localizationToGaussPoint : Function.Bijective (localizationToGaussPoint (j := j) R) := by
  constructor
  · refine (IsLocalization.lift_injective_iff _).2 fun x y => ⟨fun h => ?_, fun h => ?_⟩
    · rw [IsLocalization.injective (M := (gaussPrime (j := j) R).primeCompl) (Localization.AtPrime (gaussPrime (j := j) R))
        (le_nonZeroDivisors_of_noZeroDivisors (fun h0 => h0 (gaussPrime (j := j) R).zero_mem)) h]
    · have := congrArg Subtype.val h
      rw [coe_evalGaussPoint, coe_evalGaussPoint] at this
      rw [evalPolynomial_injective R this]
  · rintro ⟨_, a, b, hb, rfl⟩
    have hb' : b ∈ (gaussPrime (j := j) R).primeCompl := fun h => hb ((mem_gaussPrime_iff R).1 h)
    refine ⟨IsLocalization.mk' _ a ⟨b, hb'⟩, ?_⟩
    rw [localizationToGaussPoint, IsLocalization.lift_mk'_spec]
    apply Subtype.ext
    change evalPolynomial R a = evalPolynomial R b * (evalPolynomial R a / evalPolynomial R b)
    rw [mul_div_cancel₀ _ (evalPolynomial_ne_zero_of_reduction_ne_zero R hb)]

theorem ringKrullDim_gaussPoint_eq (hN : IsNoetherianRing R) :
    ringKrullDim (gaussPoint (j := j) R) = ringKrullDim R := by
  rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _ (bijective_localizationToGaussPoint (j := j) R)),
    IsLocalization.AtPrime.ringKrullDim_eq_height (gaussPrime (j := j) R), gaussPrime, height_map_C_maximalIdeal,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPrime

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

theorem gaussExtensionKrullDimEq (k : Type u) [CommRing k] : GaussDescent.GaussExtensionKrullDimEq k := by
  intro K _ _ _ j R _ hN
  exact GaussPrime.ringKrullDim_gaussPoint_eq R hN

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
