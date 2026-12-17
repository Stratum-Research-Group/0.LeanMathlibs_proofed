import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.AwayIdempotent
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.IdempotentDomains
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.NormalizedChartPreimage
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes

def ChartRegularReduced : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (B₁ A₁ : Type u) [CommRing B₁] [CommRing A₁] [Algebra k B₁] [Algebra k A₁]
    (TB : B₁) (TA : A₁) (c : ℕ) (θ : B₁ →ₐ[k] AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
      (MvPolynomial (Fin c) A₁)),
    IsNoetherianRing A₁ → IsReduced A₁ → IsIntegrallyClosed A₁ → Algebra.FiniteType k A₁ → TA ∈ nonZeroDivisors A₁ →
    IsNoetherianRing B₁ → TB ∈ nonZeroDivisors B₁ →
    θ TB = algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) →
    (∀ n : ℕ, (∀ x : (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)), ∃ b : B₁, x - θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n}) ∧
      ∀ b : B₁, θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n} → b ∈ Ideal.span {TB ^ n}) →
    ∀ (σZ : Type) [Fintype σZ] (s : MvPolynomial σZ k) (k₀ : ℕ), (∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0) →
    ∀       (JB : Ideal (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)))
      (JFF : Ideal A₁),
      algebraMap (MvPolynomial σZ B₁) (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)) (MvPolynomial.C TB) ^ k₀ ∈ JB → TA ^ k₀ ∈ JFF →
      RegularOverParameter JB (algebraMap (MvPolynomial σZ B₁) (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)) (MvPolynomial.C TB)) →
      (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] HahnRing κ)
          (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →ₐ[k] HahnRing κ)
          (ξ : Localization.Away (MvPolynomial.map (algebraMap k B₁) s) →ₐ[k] HahnRing κ),
          (∀ x : MvPolynomial (Fin c) A₁, ηC (algebraMap (MvPolynomial (Fin c) A₁) _ x) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C x))) →
          (∀ b : B₁, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C b)) = ηC (θ b)) →
          (∀ z : σZ, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.X z)) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.X z))) →
          0 < hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) →
          hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) < 1 →
          setNorm ξ (JB : Set _) = setNorm η ((JFF.map ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
            (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
            (MvPolynomial.C.comp MvPolynomial.C)) : Set _))) →
      NormalizedBlowupRegularOver JFF TA

theorem chart_regular_reduced_of_domain (hCR : RegularityAlongAdicApproximation.{u}) : ChartRegularReduced.{u} := by
  intro k _ _ B₁ A₁ _ _ _ _ TB TA c θ hAN hAred hAic hAft hTA hBN hTB hθT hθ σZ _ s k₀ hs JB JFF hJB hJFF hreg hcomp
  haveI := hAN
  haveI := hAred
  haveI := hAic
  refine regularOverNormalizedCharts_of_idempotents JFF TA fun p hp _ => ?_
  obtain ⟨e, he, hep, hdom, hic⟩ := exists_idempotent_localization_isDomain p
  haveI := hdom
  haveI := hic
  exact ⟨e, he, hep, regularOverNormalizedCharts_away_idempotent hCR k B₁ A₁ TB TA c θ hAN hAft hTA hBN hTB
    hθT hθ σZ s k₀ hs JB JFF hJB hJFF hreg hcomp e he⟩

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity
