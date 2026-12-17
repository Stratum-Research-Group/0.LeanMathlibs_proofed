import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.RegularAlgebraNormality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
universe u

theorem normalCompletion_of_isGRing (k : Type u) [CommRing k] [IsNoetherianRing k]
    (hG : ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B], IsGRing B) (hJ : HasOpenRegularLocusOfFiniteType k) : NormalCompletion k := by
  intro B _ _ _ P _ hd hn
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have := CohenStructureAndGRings.RegularityUnderCompletion.isNoetherianRing_adicCompletion_maximalIdeal (Localization.AtPrime P)
  have key : ∀ (q : Ideal (Localization.AtPrime P)) [q.IsPrime],
      Nonempty (Localization.AtPrime (q.comap (algebraMap B _)) ≃+* Localization.AtPrime q) := fun q _ => by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization P.primeCompl (Localization.AtPrime q) q
    exact ⟨(IsLocalization.algEquiv (q.comap (algebraMap B _)).primeCompl _ _).toRingEquiv⟩
  have h0 : IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal (Localization.AtPrime P))) := by
    have : IsFractionRing (Localization.AtPrime P) (Localization.AtPrime (⊥ : Ideal (Localization.AtPrime P))) := by
      simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal (Localization.AtPrime P)).primeCompl)
    let _ := IsFractionRing.toField (Localization.AtPrime P) (K := Localization.AtPrime (⊥ : Ideal (Localization.AtPrime P)))
    infer_instance
  obtain ⟨_, ⟨g, rfl⟩, h1, h2⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (a := ⟨(⊥ : Ideal (Localization.AtPrime P)).comap (algebraMap B _), inferInstance⟩)
    (show _ ∈ {Q : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)} from
      .of_ringEquiv (key ⊥).some.symm) (hJ B)
  refine RegularAlgebraLocalization.isDomain_and_isIntegrallyClosed_of_isRegularAlgebra (hG B P) (x := algebraMap B _ g) h1 fun q _ hq => ?_
  have : IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap B _))) :=
    h2 (show (⟨q.comap (algebraMap B _), inferInstance⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen g from hq)
  exact .of_ringEquiv (key q).some

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
