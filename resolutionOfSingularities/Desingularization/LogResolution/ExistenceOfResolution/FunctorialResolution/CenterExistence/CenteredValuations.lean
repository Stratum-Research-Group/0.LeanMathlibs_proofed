import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ValuationPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.CenteredValuations
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.not_integral_over_one {D : Type u} [CommRing D] (I : Ideal D) (hI : I ≠ ⊤) : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal I (1 : D) := by
  rintro ⟨n, c, hn, hc, h⟩
  apply hI
  rw [Ideal.eq_top_iff_one]
  have hs : ∑ i ∈ Finset.range n, c (n - i) * (1 : D) ^ i ∈ I := by
    refine Ideal.sum_mem _ fun i hi => ?_
    have hi' : n - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
    rw [one_pow, mul_one]
    exact Ideal.pow_le_self hi' (hc (n - i))
  have : (1 : D) = -∑ i ∈ Finset.range n, c (n - i) * (1 : D) ^ i := by
    rw [one_pow] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [this]
  exact I.neg_mem hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.exists_valuation_centered_local (D : Type u) [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsLocalRing D] :
    ∃ v : Valuation (FractionRing D) ℝ≥0, (∀ d : D, v (algebraMap D (FractionRing D) d) ≤ 1) ∧
      (∀ x, v x = 0 → x = 0) ∧
      ∀ d : D, v (algebraMap D (FractionRing D) d) < 1 ↔ d ∈ IsLocalRing.maximalIdeal D := by
  obtain ⟨v, h1, h0, c, hc, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_valuation_of_not_isIntegralOverIdeal (IsLocalRing.maximalIdeal D) 1
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.not_integral_over_one _ (Ideal.IsMaximal.ne_top inferInstance))
  rw [map_one, map_one] at hc
  refine ⟨v, h1, h0, fun d => ⟨fun hd => ?_, fun hd => lt_of_le_of_lt (hI d hd) hc⟩⟩
  by_contra hm
  have hu : IsUnit d := by
    by_contra hnu
    exact hm ((IsLocalRing.mem_maximalIdeal d).2 hnu)
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.valuation_eq_one_of_isUnit (v.comap (algebraMap D (FractionRing D))) h1 hu
  rw [Valuation.comap_apply] at this
  exact lt_irrefl _ (this ▸ hd)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.mem_primeIdealOf_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : U) (f : Γ(X, U)) :
    f ∈ (hU.primeIdealOf x).asIdeal ↔ (x : X) ∉ X.basicOpen f := by
  have h := congrArg (fun (S : (Spec Γ(X, U)).Opens) => hU.primeIdealOf x ∈ S)
    (hU.fromSpec_preimage_basicOpen f)
  have e : hU.fromSpec.base (hU.primeIdealOf x) ∈ X.basicOpen f ↔
      f ∉ (hU.primeIdealOf x).asIdeal := Iff.of_eq h
  rw [← hU.fromSpec_primeIdealOf x]
  constructor
  · intro hf hb
    exact (e.1 hb) hf
  · intro hb
    by_contra hf
    exact hb (e.2 hf)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.closed_point_eq_maximal_ideal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (x : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) (hx : IsClosed ({x} : Set (PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)))) :
    x.asIdeal = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal Vp ξ hC hξ := by
  have hmax := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).1 hx
  have hle : x.asIdeal ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal Vp ξ hC hξ := by
    intro a ha
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff]
    refine lt_of_le_of_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ a) fun h1 => ?_
    exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.isUnit_of_untiltRingNorm_eq_one Vp ξ hC hξ a h1))
  exact hmax.eq_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal_isPrime Vp ξ hC hξ).ne_top hle

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.CenteredValuations
