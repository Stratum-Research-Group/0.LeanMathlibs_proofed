import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.RegularToricPrimeAtUnitLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPolynomialModNat
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LocalFlatnessCriterion
import Mathlib.RingTheory.RingHom.Flat
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.QuotientByUnitFaceOfRegularPrime
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrime

theorem existsRegularToricPrime_of_existsRegularChartPrime (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hU : ExistsRegularChartPrimeAtUnitLocus Λ) (hD : IsRegularLocalRingDescendsFlat.{u}) : ExistsRegularToricPrimeAtUnitLocus Λ := by
  intro p _ κ _ _ red ee m₀ sb tb ph hB K _ _ _ π m D V A r Q e α β hnu hV hAV T hBd hSn R hR hαR hCS u hu hRu hαu
  obtain ⟨P, hP, hreg, hiff⟩ := hU p κ red ee m₀ sb tb ph hB K π D V A Q e α β hnu hV hAV T hBd hSn R hR hαR hCS
    u hu hRu hαu
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let f : ToricPolynomialRing ULiftInt.{u} Q T.c →+* T.S := ToricPolynomialReduction.toricPolynomialEval T.T.toToricFPair
  have hf : f.Flat := ToricPolynomialReduction.flat_toricPolynomialRing FlatnessAndRegularity.flatOfFlatModRegularElement hp0 T.T.toToricFPair
  haveI : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).mpr T.toric.1
  haveI : IsNoetherianRing ULiftInt.{u} := isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv.{0, u} (R := ℤ)).symm
  haveI : IsNoetherianRing (AddMonoidAlgebra ULiftInt.{u} Q) := Algebra.FiniteType.isNoetherianRing ULiftInt.{u} _
  haveI : IsNoetherianRing T.S := T.T.noeth
  haveI := hP
  let 𝔭 : Ideal (ToricPolynomialRing ULiftInt.{u} Q T.c) := P.comap f
  haveI h𝔭 : 𝔭.IsPrime := Ideal.comap_isPrime f P
  refine ⟨T.c, 𝔭, h𝔭, ?_, fun q hq => ?_⟩
  · letI := (Localization.localRingHom 𝔭 P f rfl).toAlgebra
    haveI : IsNoetherianRing (Localization.AtPrime 𝔭) :=
      IsLocalization.isNoetherianRing 𝔭.primeCompl _ inferInstance
    haveI : IsNoetherianRing (Localization.AtPrime P) :=
      IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
    haveI : IsLocalHom (algebraMap (Localization.AtPrime 𝔭) (Localization.AtPrime P)) :=
      Localization.isLocalHom_localRingHom 𝔭 P f rfl
    exact hD _ _ (RingHom.Flat.localRingHom hf P 𝔭 rfl) hreg
  · rw [← hiff ⟨q, hq⟩]
    show ¬ f (toricMonomial ULiftInt Q T.c ⟨q, hq⟩) ∈ P ↔ _
    rw [show f (toricMonomial ULiftInt Q T.c ⟨q, hq⟩) = T.T.χ (Multiplicative.ofAdd ⟨q, hq⟩) from ToricPolynomialReduction.toricPolynomialEval_toricMonomial _ _]

theorem quotientByUnitFaceFree_of_existsRegularChartPrime (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hU : ExistsRegularChartPrimeAtUnitLocus Λ) (hD : IsRegularLocalRingDescendsFlat.{u}) : QuotientByUnitFaceFree Λ :=
  UnitFaceQuotient.quotientByUnitFaceFree_of_existsRegularToricPrime Λ (existsRegularToricPrime_of_existsRegularChartPrime Λ hU hD)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrime
