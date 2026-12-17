import Desingularization.FunctorialResolution.ArtinianChainConstruction.DimensionIdempotents
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.FittingDimension
import Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.TubeChartLocalization
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.FittingChartEqualsBlowupChart
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSubalgebra
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedBlowupOverlaps.ChartsAgree
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.WeightedFittingIdeals
import Desingularization.FunctorialResolution.NormalizedChartIdeals.FittingNilpotence
import Desingularization.FunctorialResolution.ProofSteps.NormalizedChartOverlaps
import Desingularization.FunctorialResolution.TubeChartRoofs.CommonLocalizations
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.FibreRegularity.FibreRegularity
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

universe u

section

open Polynomial

attribute [local instance] _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FibreRegularity.weightedFittingIdeal_eq_tube (hft : Algebra.FiniteType k A) (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
    (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) (s : Finset ℕ) (e : ℕ → K)
    (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e) {a' b' : ℕ} {x₁ x₂ : K} (w₁ : x₁ ∈ Q.piece (a' + 1, 0)) (w₂ : x₂ ∈ Q.piece (0, b' + 1))
    (F : _root_.Desingularization.FunctorialResolution.FormalTubes.GenericallySmoothFamily k (Q.Chart w₁ w₂)) (hFT : F.parameter = Q.chartParameter w₁ w₂) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q w₁ w₂ s e = (letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) F.parameter
      Ideal.span {F.parameter} * _root_.Desingularization.FunctorialResolution.FormalTubes.fittingIdeal (Q.Chart w₁ w₂) (KaehlerDifferential k[X] (Q.Chart w₁ w₂)) F.relativeDimension) := by
  classical
  have hdim := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.degreeZeroElement_mul_chartFittingIdeal k A K hft 𝔈 IS Q hR s e hD w₁ w₂
  have hnzd := F.parameter_mem_nonZeroDivisors
  haveI := F.reduced
  have hCF : ∀ j, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q w₁ w₂ j = (letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) F.parameter
      _root_.Desingularization.FunctorialResolution.FormalTubes.fittingIdeal (Q.Chart w₁ w₂) (KaehlerDifferential k[X] (Q.Chart w₁ w₂)) j) := fun j =>
    (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.fittingIdeal_congr_parameter (k := k) hFT j).symm
  have hlow : ∀ j < F.relativeDimension, ∀ x ∈ (letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) F.parameter
      _root_.Desingularization.FunctorialResolution.FormalTubes.fittingIdeal (Q.Chart w₁ w₂) (KaehlerDifferential k[X] (Q.Chart w₁ w₂)) j), x = 0 := by
    intro j hj x hx
    obtain ⟨h, n, hhn⟩ := _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.isNilpotent_of_mem_fittingIdeal_of_lt_fiberRank (k := k) F.parameter hj F.finiteType F.finrank_kaehler_eq x hx
    have : x ^ n = 0 := (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hnzd h)).1 hhn
    exact IsReduced.eq_zero x ⟨n, this⟩
  have hnzd' : Q.chartParameter w₁ w₂ ∈ nonZeroDivisors (Q.Chart w₁ w₂) := hFT ▸ hnzd
  have hε0 : ∀ D ∈ s, D ≠ F.relativeDimension → algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) = 0 := by
    intro D hDs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨N, hN⟩ := (hdim D hDs).2 D le_rfl
      rw [hCF] at hN
      have := hlow D hlt _ hN
      exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hnzd' N)).1 this
    · have h1 := (hdim D hDs).1 F.relativeDimension hgt (Q.chartParameter w₁ w₂ ^ F.fittingExponent) (by rw [hCF, ← hFT]; exact F.parameter_pow_mem_fittingIdeal)
      exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hnzd' F.fittingExponent)).1 h1
  have hsum : ∑ D ∈ s, algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) = 1 := by
    rw [← map_sum, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.sum_degreeZeroElements_eq_one k A K Q s e hD, map_one]
  by_cases hFs : F.relativeDimension ∈ s
  · have hone : algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e F.relativeDimension)) = 1 := by
      rw [← hsum, Finset.sum_eq_single_of_mem F.relativeDimension hFs (fun D hD hne => hε0 D hD hne)]
    unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal
    rw [Finset.sum_eq_single_of_mem F.relativeDimension hFs]
    · rw [hone, Ideal.span_singleton_one, Ideal.top_mul, hCF]
      congr 1
      rw [hFT]
    · intro D hD hne
      rw [hε0 D hD hne, Ideal.span_singleton_eq_bot.2 rfl, Ideal.bot_mul]
      rfl
  · have h01 : (1 : Q.Chart w₁ w₂) = 0 := by
      rw [← hsum]; exact Finset.sum_eq_zero fun D hD => hε0 D hD (fun h => hFs (h ▸ hD))
    haveI : Subsingleton (Q.Chart w₁ w₂) := subsingleton_of_zero_eq_one h01.symm
    exact Subsingleton.elim _ _

end

section

open Polynomial

attribute [local irreducible] _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.bigradedAlgebra
attribute [local instance] _root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartTransitionAlgebra
attribute [local instance] _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra
attribute [local instance 5000] _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.distribMulActionSubalgebra _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.algebraSubalgebraAway

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FibreRegularity.fibre_regularity_local_of_overlaps (hO : _root_.Desingularization.FunctorialResolution.ProofSteps.NormalizedChartsAgreeOnOverlaps.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcsLocalizeToTubeCharts.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 s e hR _ _ hD n n' m₁ m₂ h₁ h₂ j₀ hj₀ R toR 𝔭 hp hT
  have hob1 := _root_.Desingularization.FunctorialResolution.TubeChartRoofs.exists_jet_generators_not_mem_prime S T6 h₁ h₂ (algebraMap (Q.Chart h₁ h₂) R) 𝔭 hp hT
  refine hob1.elim fun i h1 => ?_
  refine h1.elim fun j h1 => ?_
  refine h1.elim fun a' h1 => ?_
  refine h1.elim fun b' h1 => ?_
  refine h1.elim fun hi h1 => ?_
  refine h1.elim fun hj h1 => ?_
  have w₁ : S.jetElements i ∈ Q.piece (a' + 1, 0) := hi ▸ S.isJetOf.1 i
  have w₂ : S.jetElements j ∈ Q.piece (0, b' + 1) := hj ▸ S.isJetOf.1 j
  have hw𝔭 : algebraMap (Q.Chart h₁ h₂) R (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator w₁ * Q.generator w₂)) ∉ 𝔭 := by
    rw [map_mul, map_mul, _root_.Desingularization.FunctorialResolution.TubeChartRoofs.homogeneousElement_congr Q hi.symm w₁ (S.isJetOf.1 i), _root_.Desingularization.FunctorialResolution.TubeChartRoofs.homogeneousElement_congr Q hj.symm w₂ (S.isJetOf.1 j)]
    exact fun h => (hp.mem_or_mem h).elim h1.1 h1.2
  refine ⟨i, j, a', b', hi, hj, w₁, w₂, ?_⟩
  intro TA
  have hob0 := _root_.Desingularization.FunctorialResolution.TubeChartRoofs.transfer_roof_between_chart_models (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) 𝔭 hp
  refine hob0.elim fun 𝔭₀ h0 => ?_
  have hT₀ : algebraMap (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀) (Q.chartParameter h₁ h₂) ∈ 𝔭₀ :=
    (h0.2.1 _).2 hT
  have hu₁ : algebraMap (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀)
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator w₁ * Q.generator w₂)) ∉ 𝔭₀ :=
    fun h => hw𝔭 ((h0.2.1 _).1 h)
  haveI hCt : IsLocalization.Away (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator w₁ * Q.generator w₂))
      (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q h₁ h₂ w₁ w₂) := _root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartTransition_isLocalization Q h₁ h₂ w₁ w₂
  have htf1 : _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q w₁ w₂ s e = _root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal TA.fiberData := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FibreRegularity.weightedFittingIdeal_eq_tube hft 𝔈 IS Q hR s e hD w₁ w₂ TA.fiberData TA.fiberData_parameter
  have hIJ : (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e).map (algebraMap (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q h₁ h₂ w₁ w₂)) =
      (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal TA.fiberData).map (algebraMap (Q.Chart w₁ w₂) (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q h₁ h₂ w₁ w₂)) :=
    (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.map_weightedFittingIdeal_toChartOverlap Q h₁ h₂ w₁ w₂ k hft S.reesAlgebra_fg s e).trans (congrArg _ htf1)
  have hT12 : algebraMap (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q h₁ h₂ w₁ w₂) (Q.chartParameter h₁ h₂) =
      algebraMap (Q.Chart w₁ w₂) (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q h₁ h₂ w₁ w₂) TA.fiberData.parameter :=
    (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toChartOverlap_chartParameter Q h₁ h₂ w₁ w₂).trans (congrArg _ TA.fiberData_parameter.symm)
  have hNt : TA.fiberData.fittingExponent < S.tubeLevel := by
    rw [TA.fiberData_height]; have := S.consts; unfold _root_.Desingularization.FunctorialResolution.FormalTubes.AdmissibleExponents at this; omega
  have hc := _root_.Desingularization.FunctorialResolution.TubeChartRoofs.exists_roof_through_overlap (S := Q.bigradedAlgebra) (Ct := _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q h₁ h₂ w₁ w₂) hO
    (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator w₁ * Q.generator w₂)) (algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂) (Q.generator h₁ * Q.generator h₂))
    (fun x => _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toChartOverlap_algebraMap Q h₁ h₂ w₁ w₂ x) (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal TA.fiberData) hIJ (Q.chartParameter h₁ h₂) TA.fiberData.parameter hT12
    _ (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.exists_fitting_generator_off_prime TA.fiberData TA.embeddingData S.tubeLevel hNt) j₀ hj₀ 𝔭₀ h0.1 hT₀ hu₁
  refine hc.elim fun y hc => ?_
  refine hc.1.elim fun g hg => ?_
  refine hg.elim fun Jm hg => ?_
  have hAc : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal TA.fiberData) (TA.fiberData.parameter * TA.embeddingData.restriction (TA.embeddingData.jacobianDet g Jm)) = TA.embeddingData.fittingChartAt g Jm :=
    (_root_.Desingularization.FunctorialResolution.FormalTubes.fittingChart_eq_normalizedBlowupChart k (Q.Chart w₁ w₂) TA.fiberData (S.TubeRing i j) TA.embeddingData (TA.embeddingData.jacobianDet g Jm)).symm
  have r := _root_.Desingularization.FunctorialResolution.TubeChartRoofs.hasCommonLocalization_congr_chart (algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂)) (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal TA.fiberData) TA.fiberData.parameter y _ hg.2 (TA.embeddingData.fittingChartAt g Jm) hAc hc.2.2
  have hroof := h0.2.2 _ _ _ _ r
  refine (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.exists_away_equiv_of_hasCommonLocalization hroof).elim fun u h8 => ?_
  refine h8.elim fun u₁ h8 => ?_
  refine h8.elim fun Φ h8 => ?_
  exact ⟨g, Jm, hg.1, u, u₁, Φ, h8⟩

end

section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fibre_regularity_local : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcsLocalizeToTubeCharts.{u} := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FibreRegularity.fibre_regularity_local_of_overlaps _root_.Desingularization.FunctorialResolution.ProofSteps.normalized_charts_agree_on_overlaps

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.FibreRegularity.FibreRegularity
