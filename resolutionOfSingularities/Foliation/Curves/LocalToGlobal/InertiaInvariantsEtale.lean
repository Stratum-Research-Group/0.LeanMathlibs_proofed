import Foliation.Algebra.UnramifiedOverNormalEtaleStatement
import Foliation.Algebra.InertiaFieldCriterionStatement
import Foliation.Curves.Local.Uniformization.SubalgebraInterField

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing Algebra

universe u

def primeBelowIntermediate {P F N : Type u} [CommRing P] [Field F] [Field N] [Algebra P F] [Algebra F N]
    [Algebra P N] [IsScalarTower P F N] (F' : IntermediateField F N)
    (NN : Ideal (integralClosure P N)) : Ideal (integralClosureIn P F') :=
  NN.comap (Subalgebra.inclusion (inf_le_left : integralClosureIn P F' ≤ integralClosure P N))

instance instIsPrimeContractionToIntermediateFieldIntegralClosure {P F N : Type u} [CommRing P] [Field F] [Field N] [Algebra P F] [Algebra F N]
    [Algebra P N] [IsScalarTower P F N] (F' : IntermediateField F N)
    (NN : Ideal (integralClosure P N)) [NN.IsPrime] : (primeBelowIntermediate F' NN).IsPrime :=
  Ideal.comap_isPrime _ _

theorem inertiaInvariants_localization_essentiallyEtale (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : UnramifiedIffLeInertiaField.{u})
    (P F N : Type u) [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [IsNoetherianRing P]
    [IsLocalRing P] [Field F] [Field N] [Algebra P F] [IsFractionRing P F] [Algebra F N]
    [Algebra P N] [IsScalarTower P F N] [FiniteDimensional F N] [IsGalois F N]
    [Module.Finite P (integralClosure P N)]
    (NN : Ideal (integralClosure P N)) [NN.IsMaximal] (I : Subgroup (N ≃ₐ[F] N))
    (hI : ∀ σ : N ≃ₐ[F] N, σ ∈ I ↔
      ∀ x y : integralClosure P N, (y : N) = σ (x : N) → y - x ∈ NN) :
    EssentiallyEtale P (Localization.AtPrime (primeBelowIntermediate (IntermediateField.fixedField I) NN)) := by
  classical
  set F' := IntermediateField.fixedField I
  set q := primeBelowIntermediate F' NN with hq
  have hU : Algebra.FormallyUnramified P (Localization.AtPrime q) :=
    (hE30 P F N NN I hI F').1 le_rfl
  have : Module.Finite P (integralClosureIn P F') :=
    Module.Finite.of_injective
      (Subalgebra.inclusion (inf_le_left : integralClosureIn P F' ≤ integralClosure P N)).toLinearMap
      (Subalgebra.inclusion_injective (inf_le_left : integralClosureIn P F' ≤ integralClosure P N))
  have : Algebra.EssFiniteType P (Localization.AtPrime q) :=
    Algebra.EssFiniteType.comp P (integralClosureIn P F') _
  have hinjN : Function.Injective (algebraMap P N) := by
    rw [IsScalarTower.algebraMap_eq P F N]
    exact (algebraMap F N).injective.comp (IsFractionRing.injective P F)
  have hinj : Function.Injective (algebraMap P (Localization.AtPrime q)) := by
    rw [IsScalarTower.algebraMap_eq P (integralClosureIn P F')]
    refine (IsLocalization.injective (Localization.AtPrime q)
      q.primeCompl_le_nonZeroDivisors).comp ?_
    intro x y hxy
    exact hinjN (congrArg Subtype.val hxy)

  have hmax : (NN.comap (algebraMap P (integralClosure P N))) = maximalIdeal P :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal NN)
  have hlocal : IsLocalHom (algebraMap P (Localization.AtPrime q)) := by
    refine ⟨fun p hp => ?_⟩
    rw [IsScalarTower.algebraMap_apply P (integralClosureIn P F')] at hp
    have h1 := (IsLocalization.AtPrime.isUnit_to_map_iff _ q _).1 hp
    by_contra hnu
    apply h1
    have hpm : p ∈ maximalIdeal P := hnu
    rw [← hmax, Ideal.mem_comap] at hpm
    show Subalgebra.inclusion _ (algebraMap P (integralClosureIn P F') p) ∈ NN
    convert hpm using 1
    exact Subtype.ext rfl
  have : IsDomain (Localization.AtPrime q) :=
    IsLocalization.isDomain_localization q.primeCompl_le_nonZeroDivisors
  exact hE29 P _ hinj hlocal inferInstance hU

end Foliation.Curves.LocalToGlobal
