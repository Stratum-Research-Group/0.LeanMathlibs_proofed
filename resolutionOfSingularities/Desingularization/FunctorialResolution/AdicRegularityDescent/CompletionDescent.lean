import Desingularization.FunctorialResolution.AdicRegularityDescent.PulledBackIdeal
import Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedRegularity
import Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.RegularityDescent
import Desingularization.FunctorialResolution.FormalTubes.FittingConditions
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.IntegralClosure
import Desingularization.FunctorialResolution.FormalTubes.HahnArcLift
import Desingularization.FunctorialResolution.FormalTubes.CompletionNoetherian
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.AdicApproximation

theorem algebraMap_adicCompletion_mem_nonZeroDivisors (S : Type u) [CommRing S] [IsNoetherianRing S] (t : S) (ht : t ∈ nonZeroDivisors S) :
    algebraMap S (ParameterCompletion S t) t ∈ nonZeroDivisors (ParameterCompletion S t) := by
  have hreg : IsSMulRegular (AdicCompletion (Ideal.span {t}) S) t :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors ht
  refine mem_nonZeroDivisors_of_mul_right _ (fun x hx => ?_)
  apply hreg
  show t • x = t • (0 : AdicCompletion (Ideal.span {t}) S)
  rw [smul_zero, Algebra.smul_def, mul_comm]
  exact hx

set_option maxHeartbeats 1000000 in
theorem chart_regularity_of_completion_noetherian_of_descent (hHN : ParameterCompletionNoetherian.{u}) (hD : NormalizedRegularityDescends.{u}) : Desingularization.FunctorialResolution.RegularityAlongAdicApproximation.{u} := by
  intro k _ _ B₁ A₁ _ _ _ _ TB TA c θ hA₁N hA₁D hA₁I hA₁F hTA hB₁N hTB hθT happ σZ _ s k₀ hs JB JFF hJB hJFF hRB hcmp
  have := hA₁N; have := hA₁D; have := hA₁I; have := hA₁F; have := hB₁N
  refine hD k A₁ c σZ s hs TA JFF ?_
  have : IsNoetherianRing (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
      (MvPolynomial (Fin c) A₁)) := hHN _ (MvPolynomial.C TA)
  have hS₁ : IsNoetherianRing (AwayMvPolynomial k B₁ σZ s) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (MvPolynomial.map (algebraMap k B₁) s)) _ inferInstance
  have hS₂ : IsNoetherianRing (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) :=
    IsLocalization.isNoetherianRing
      (Submonoid.powers (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s)) _ inferInstance
  have hS₃ : IsNoetherianRing (AwayMvPolynomial k (AdicCompletion (Ideal.span
      {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) σZ s) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (MvPolynomial.map (algebraMap k
      (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
        (MvPolynomial (Fin c) A₁))) s)) _ inferInstance
  have : IsDomain (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) :=
    isDomain_awayMvPolynomial k A₁ c σZ s hs
  have : IsIntegrallyClosed (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) :=
    isIntegrallyClosed_awayMvPolynomial k A₁ c σZ s hs
  have : Algebra.FiniteType k (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) :=
    finiteType_awayMvPolynomial k A₁ c σZ s
  have hCTA : (MvPolynomial.C TA : MvPolynomial (Fin c) A₁) ∈ nonZeroDivisors (MvPolynomial (Fin c) A₁) :=
    mvPolynomial_C_mem_nonZeroDivisors TA hTA
  have ht₂ : algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
      (MvPolynomial.C (MvPolynomial.C TA)) ∈ nonZeroDivisors (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) :=
    algebraMap_mem_nonZeroDivisors_of_isLocalization
      (Submonoid.powers (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))
      (mvPolynomial_C_mem_nonZeroDivisors _ hCTA)
  have ht₁ : algebraMap (MvPolynomial σZ B₁) (AwayMvPolynomial k B₁ σZ s) (MvPolynomial.C TB)
      ∈ nonZeroDivisors (AwayMvPolynomial k B₁ σZ s) :=
    algebraMap_mem_nonZeroDivisors_of_isLocalization
      (Submonoid.powers (MvPolynomial.map (algebraMap k B₁) s))
      (mvPolynomial_C_mem_nonZeroDivisors _ hTB)
  have heq := (toAdicCompletion_parameter θ s hθT).symm
  have hCompl := algebraMap_adicCompletion_mem_nonZeroDivisors (MvPolynomial (Fin c) A₁) (MvPolynomial.C TA) hCTA
  have hD₁ : awayMvPolynomialMap θ s (algebraMap (MvPolynomial σZ B₁) (AwayMvPolynomial k B₁ σZ s)
      (MvPolynomial.C TB)) ∈ nonZeroDivisors _ := by
    rw [heq, awayMvPolynomialMap_algebraMap, MvPolynomial.map_C]
    exact algebraMap_mem_nonZeroDivisors_of_isLocalization (Submonoid.powers (MvPolynomial.map (algebraMap k
      (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
        (MvPolynomial (Fin c) A₁))) s))
      (mvPolynomial_C_mem_nonZeroDivisors _ hCompl)
  have hm₁ : ∀ n, BijectiveModPower (θ : B₁ →+* AdicCompletion (Ideal.span
      {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) TB n := by
    intro n
    unfold BijectiveModPower
    simp only [AlgHom.coe_toRingHom]
    rw [hθT]
    exact happ n
  have hm₂ := toAdicCompletion_modBijective (k := k) (A₁ := A₁) (c := c) (TA := TA)
  have hreg := (regularOver_comap_map_of_modBijective (awayMvPolynomialMap θ s)
    (awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s) _ _ ht₁ ht₂ heq hD₁
    (modBijective_awayMvPolynomialMap θ s TB hm₁)
    (modBijective_awayMvPolynomialMap (toAdicCompletion k A₁ c TA) s (MvPolynomial.C TA) hm₂)
    JB k₀ hJB hRB).1
  have hnorm := pulledBackIdeal_norm_eq θ s hθT k₀ JB JFF hJB hcmp
  have hpa := pow_parameter_mem_pulledBackIdeal θ s hθT k₀ JB hJB
  have hpb : algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
      (MvPolynomial.C (MvPolynomial.C TA)) ^ k₀ ∈ JFF.map (baseInclusion k A₁ c σZ s) := by
    have := Ideal.mem_map_of_mem (baseInclusion k A₁ c σZ s) hJFF
    rwa [map_pow] at this
  have h₁ := ValuativeCriterion.subset_integralClosure_of_forall_norm_le hahnNorm_properties exists_hahnArc_lift
    _ (pulledBackIdeal θ s JB) (JFF.map (baseInclusion k A₁ c σZ s)) hS₂ inferInstance ht₂ ⟨k₀, hpb⟩
    (fun κ _ _ hκ y => (hnorm κ hκ y).le)
  have h₂ := ValuativeCriterion.subset_integralClosure_of_forall_norm_le hahnNorm_properties exists_hahnArc_lift
    _ (JFF.map (baseInclusion k A₁ c σZ s)) (pulledBackIdeal θ s JB) hS₂ inferInstance ht₂ ⟨k₀, hpa⟩
    (fun κ _ _ hκ y => (hnorm κ hκ y).ge)
  exact normalized_regular_of_regular _ _ (pulledBackIdeal θ s JB) _ (nonZeroDivisors.ne_zero ht₂) h₁ h₂ hreg

theorem chart_regularity_of_normalized_regularity_descent (hD : NormalizedRegularityDescends.{u}) : Desingularization.FunctorialResolution.RegularityAlongAdicApproximation.{u} := by
  exact chart_regularity_of_completion_noetherian_of_descent isNoetherianRing_adicCompletion_span_singleton hD

theorem _root_.Desingularization.FunctorialResolution.chart_regularity_descends_from_completion : Desingularization.FunctorialResolution.RegularityAlongAdicApproximation.{u} := by
  exact Desingularization.FunctorialResolution.AdicRegularityDescent.chart_regularity_of_normalized_regularity_descent
    Desingularization.FunctorialResolution.AdicRegularityDescent.normalized_regularity_descends

end Desingularization.FunctorialResolution.AdicRegularityDescent
