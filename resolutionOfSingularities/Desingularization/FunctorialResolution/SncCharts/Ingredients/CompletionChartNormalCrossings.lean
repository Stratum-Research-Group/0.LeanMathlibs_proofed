import Desingularization.FunctorialResolution.AdicRegularityDescent.AwayPolynomialMap
import Desingularization.FunctorialResolution.AdicRegularityDescent.AwayPolynomialProperties
import Desingularization.FunctorialResolution.AdicRegularityDescent.CompletionDescent
import Desingularization.FunctorialResolution.AdicRegularityDescent.Conditions
import Desingularization.FunctorialResolution.AdicRegularityDescent.ModBijectivity
import Desingularization.FunctorialResolution.AdicRegularityDescent.PulledBackIdeal
import Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BlowupCharts
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.FunctorialResolution.FormalTubes.CompletionNoetherian
import Desingularization.FunctorialResolution.FormalTubes.HahnArcLift
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.IntegralClosure
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.BijectiveTransfer
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.NormalizedBlowups
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.PolynomialExtensions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
namespace Desingularization.FunctorialResolution.SncCharts.Ingredients.CompletionChartNormalCrossings
universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.completionChart_normalCrossings : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.CompletionChartNormalCrossings.{u} := by
  intro k _ _ B₁ A₁ _ _ _ _ TB TA c θ hNA hDA hIA hFA hTA hNB hTB hθT hbij σZ _ s k₀ hs JB JFF hJB hJFF hreg hsncB hcmp
  have hVT : _root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterionIntegralClosure.{u} := _root_.Desingularization.FunctorialResolution.FormalTubes.valuative_criterion_integralClosure_of_basics _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm_properties _root_.Desingularization.FunctorialResolution.FormalTubes.exists_hahnArc_lift
  have := hNA; have := hDA; have := hIA; have := hFA; have := hNB
  have : IsNoetherianRing (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
    (MvPolynomial (Fin c) A₁)) := _root_.Desingularization.FunctorialResolution.FormalTubes.isNoetherianRing_adicCompletion_span_singleton _ _
  have := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.isDomain_awayMvPolynomial k A₁ c σZ s hs
  have := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.isIntegrallyClosed_awayMvPolynomial k A₁ c σZ s hs
  have := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.finiteType_awayMvPolynomial k A₁ c σZ s
  set ι₂ := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.awayMvPolynomialMap (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.toAdicCompletion k A₁ c TA) s
  set θ₂ := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.awayMvPolynomialMap θ s
  set tA := algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
    (MvPolynomial.C (MvPolynomial.C TA)) with htA
  set tB := algebraMap (MvPolynomial σZ B₁) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B₁ σZ s) (MvPolynomial.C TB) with htB
  have hnA : tA ∈ nonZeroDivisors _ :=
    _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.algebraMap_mem_nonZeroDivisors_of_isLocalization (Submonoid.powers (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s)) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.mvPolynomial_C_mem_nonZeroDivisors _ (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.mvPolynomial_C_mem_nonZeroDivisors _ hTA))
  have hnB : tB ∈ nonZeroDivisors _ :=
    _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.algebraMap_mem_nonZeroDivisors_of_isLocalization (Submonoid.powers (MvPolynomial.map (algebraMap k B₁) s)) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.mvPolynomial_C_mem_nonZeroDivisors _ hTB)
  have hDt : θ₂ tB = ι₂ tA := (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.toAdicCompletion_parameter θ s hθT).symm
  have hnD : θ₂ tB ∈ nonZeroDivisors _ := by
    rw [hDt, _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.awayMvPolynomialMap_algebraMap, MvPolynomial.map_C]
    have hι : (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.toAdicCompletion k A₁ c TA : MvPolynomial (Fin c) A₁ →+* AdicCompletion (Ideal.span {(MvPolynomial.C TA :
      MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) = algebraMap _ _ (MvPolynomial.C TA) := rfl
    rw [hι]
    exact _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.algebraMap_mem_nonZeroDivisors_of_isLocalization (Submonoid.powers (MvPolynomial.map (algebraMap k (AdicCompletion
      (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))) s))
      (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.mvPolynomial_C_mem_nonZeroDivisors _ (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.algebraMap_adicCompletion_mem_nonZeroDivisors _ _ (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.mvPolynomial_C_mem_nonZeroDivisors _ hTA)))
  have hθbij : ∀ n, _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BijectiveModPower (θ : B₁ →+* AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
      (MvPolynomial (Fin c) A₁)) TB n := fun n => by
    have hT : (θ : B₁ →+* AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
      (MvPolynomial (Fin c) A₁)) TB = algebraMap _ _ (MvPolynomial.C TA) := hθT
    refine ⟨fun x => ?_, fun b hb => ?_⟩
    · rw [hT]; exact (hbij n).1 x
    · rw [hT] at hb; exact (hbij n).2 b hb
  have hsnc₂ := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.hasNormalCrossingsOnBlowup_comap_map θ₂ ι₂ tB tA hnB hnA hDt hnD (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.modBijective_awayMvPolynomialMap θ s TB hθbij)
    (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.modBijective_awayMvPolynomialMap (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.toAdicCompletion k A₁ c TA) s (MvPolynomial.C TA) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.toAdicCompletion_modBijective (k := k))) JB k₀ hJB hsncB
  have hT2 : tA ^ k₀ ∈ _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.pulledBackIdeal θ s JB := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.pow_parameter_mem_pulledBackIdeal θ s hθT k₀ JB hJB
  have hTF : tA ^ k₀ ∈ JFF.map (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.baseInclusion k A₁ c σZ s) := by
    have h := Ideal.mem_map_of_mem (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.baseInclusion k A₁ c σZ s) hJFF
    rw [map_pow] at h
    exact h
  have key := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.pulledBackIdeal_norm_eq θ s hθT k₀ JB JFF hJB hcmp
  have h1 := (hVT k _ tA (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.pulledBackIdeal θ s JB) (JFF.map (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.baseInclusion k A₁ c σZ s)) inferInstance inferInstance inferInstance hnA
    ⟨k₀, hT2⟩ ⟨k₀, hTF⟩).1 fun κ _ _ hκ y => (key κ hκ y).le
  have h2 := (hVT k _ tA (JFF.map (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.baseInclusion k A₁ c σZ s)) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.pulledBackIdeal θ s JB) inferInstance inferInstance inferInstance hnA
    ⟨k₀, hTF⟩ ⟨k₀, hT2⟩).1 fun κ _ _ hκ y => (key κ hκ y).ge
  have hN := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.hasNormalCrossingsOnNormalizedBlowup_of_blowup _ tA (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.pulledBackIdeal θ s JB) (JFF.map (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.baseInclusion k A₁ c σZ s)) (nonZeroDivisors.ne_zero hnA) h1 h2 hsnc₂
  exact _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.hasNormalCrossingsOnNormalizedBlowup_of_polynomialExtension k A₁ c σZ s hs TA JFF hN

end

end Desingularization.FunctorialResolution.SncCharts.Ingredients.CompletionChartNormalCrossings
