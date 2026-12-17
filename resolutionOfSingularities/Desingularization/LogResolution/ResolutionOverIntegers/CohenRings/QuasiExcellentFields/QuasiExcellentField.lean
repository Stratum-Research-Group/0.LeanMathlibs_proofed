import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.GenericRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.FieldCompletionRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.OpenRegularLocusGeneric
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfSmoothOverField
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.NagataCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteQuasiExcellent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.RegularLocusCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

theorem hasGenericRegularity_of_perfectField (K : Type u) [Field K] [PerfectField K] : HasGenericRegularity K := by
  intro E _ _ _ _
  classical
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
  refine ⟨PrimeSpectrum.basicOpen e, (PrimeSpectrum.basicOpen e).isOpen,
    ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    exact he
  · intro y hy
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hy
    let Ee := Localization.Away e
    have hdisj : Disjoint (Submonoid.powers e : Set E) (y.asIdeal : Set E) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hn
      exact hy (y.isPrime.mem_of_pow_mem n hn)
    let y2 : Ideal Ee := y.asIdeal.map (algebraMap E Ee)
    have : y2.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ Ee _ y.isPrime hdisj
    have hy2 : y2.comap (algebraMap E Ee) = y.asIdeal :=
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers e) Ee y.isPrime hdisj
    have hreg2 : IsRegularLocalRing (Localization.AtPrime y2) :=
      FunctorialResolution.RegularOfSmooth.regularOfSmoothOverField FunctorialResolution.regularIffOfFlatRegularClosedFiber K Ee y2
    exact RegularLocusOpen.isRegularLocalRing_atPrime_of_isLocalization (Submonoid.powers e) y.asIdeal y2 hy2 hreg2

theorem hasOpenRegularLocusOfFiniteType_of_hasGenericRegularity (K : Type u) [Field K] (h : HasGenericRegularity K) : HasOpenRegularLocusOfFiniteType K := by
  intro B _ _ _
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  refine nagataCriterionOpenRegularLocus B fun P _ => ?_
  have : Algebra.FiniteType K (B ⧸ P) :=
    Algebra.FiniteType.trans (S := B) inferInstance
      (Algebra.FiniteType.of_surjective (Algebra.ofId B (B ⧸ P)) Ideal.Quotient.mk_surjective)
  exact h (B ⧸ P)

theorem isGRing_field (K : Type u) [Field K] : IsGRing K := by
  intro P _
  obtain rfl : P = ⊥ := Ideal.eq_bot_of_prime P
  apply isRegularAlgebra_localCompletion_of_isField
  rw [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]

theorem isQuasiExcellentCommRing_of_hasGenericRegularity (K : Type u) [Field K] (h : HasGenericRegularity K) :
    IsQuasiExcellentCommRing K :=
  ⟨inferInstance, isGRing_field K, hasOpenRegularLocusOfFiniteType_of_hasGenericRegularity K h⟩

theorem isQuasiExcellentCommRing_of_perfectField (K : Type u) [Field K] [PerfectField K] :
    IsQuasiExcellentCommRing K :=
  isQuasiExcellentCommRing_of_hasGenericRegularity K (hasGenericRegularity_of_perfectField K)

theorem isQuasiExcellentCommRing_field_of_charZero (K : Type u) [Field K] [CharZero K] :
    IsQuasiExcellentCommRing K :=
  isQuasiExcellentCommRing_of_perfectField K

theorem isQuasiExcellentCommRing_of_isFrobeniusFinite (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]
    (h : IsFrobeniusFinite p K) : IsQuasiExcellentCommRing K :=
  isQuasiExcellentOfFrobeniusFinite p K h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields
