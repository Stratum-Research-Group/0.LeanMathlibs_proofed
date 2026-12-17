import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallCenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable (hCy : UntiltFieldIsValued V)
variable {π : IdealSheaf k K} {U U₀ : PointSpace k K}

theorem centeredAt_localization_of_isChartLift (c : ZariskiChart p π U) (ι : K →ₐ[k] K') (X : UntiltPoint V k K' t) {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hX : IsChartLift c ι X j τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsCentredAt V c j (localizationAt c.A (centerIdeal hCy X ι c.A hX.1)) := by
  intro a s hs
  have hq := isPrime_centerIdeal hCy X ι c.A hX.1
  rw [← norm_lt_one_iff_valuation_constantCoeff_lt_one X.dist, ← NNReal.coe_lt_coe, NNReal.coe_one, ← seminorm_eq_norm_of_isChartLift hCy c ι X hX a s hs]
  have hmem : (a : K) ∈ localizationAt c.A (centerIdeal hCy X ι c.A hX.1) := AdjoinInverseChart.le_localizationAt _ _ a.2
  have key := AdjoinInverseChart.isUnitIn_localizationAt_iff hq a
  constructor
  · intro h
    exact ⟨hmem, fun hu => (key.1 hu) h⟩
  · rintro ⟨-, hnu⟩
    by_contra h
    exact hnu (key.2 h)

include hCy in
theorem span_definingEquation_eq_span_of_isChartLift (c : ZariskiChart p π U) (ι : K →ₐ[k] K') (X : UntiltPoint V k K' t) {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hX : IsChartLift c ι X j τ) :
    Ideal.span {j (c.C.definingEquation p)} = Ideal.span {X.ξ} := by
  have := (hCy X.ξ X.dist).2.1
  have hσ : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.definingEquation p) = c.fch.ι 0 := by
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  obtain ⟨h, e⟩ := hX.2.2 0 (c.C.definingEquation p) hσ
  have h0 : (⟨ι ((0 : c.A) : K), h⟩ : X.R) = 0 := Subtype.ext (by simp)
  rw [h0, map_zero] at e
  have e' : (Ideal.Quotient.mk (Ideal.span {X.ξ}) (j (c.C.definingEquation p))) = 0 :=
    IsFractionRing.injective (UntiltRing V X.ξ) (UntiltField V X.ξ) (e.trans (map_zero _).symm)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 e')
  have hd := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) c.C j τ hX.2.1
  have hu := isUnitOfDistinguishedDvd V X.ξ (j (c.C.definingEquation p)) a X.dist hd (by rw [← ha]; ring)
  rw [← ha, mul_comm, Ideal.span_singleton_mul_right_unit hu]

include hCy in
theorem samePoint_of_isChartLift (c : ZariskiChart p π U) (c₀ : ZariskiChart p π U₀) (ι : K →ₐ[k] K') (X : UntiltPoint V k K' t)
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} {j₀ : c₀.S →+* WittVector p O} {τ₀ : Fin c₀.n → O}
    (hX : IsChartLift c ι X j τ) (hX₀ : IsChartLift c₀ ι X j₀ τ₀) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsSamePointOnFractions c c₀ j j₀ := by
  have := (hCy X.ξ X.dist).2.1
  refine ⟨(span_definingEquation_eq_span_of_isChartLift hCy c ι X hX).trans (span_definingEquation_eq_span_of_isChartLift hCy c₀ ι X hX₀).symm,
    fun a a₂ a₀ a₀' s s₂ s₀ s₀' h hs hs₂ hs₀ hs₀' => ?_⟩
  rw [span_definingEquation_eq_span_of_isChartLift hCy c ι X hX, ← Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨h1, e1⟩ := hX.2.2 a s hs
  obtain ⟨h2, e2⟩ := hX₀.2.2 a₀' s₀' hs₀'
  obtain ⟨h3, e3⟩ := hX.2.2 a₂ s₂ hs₂
  obtain ⟨h4, e4⟩ := hX₀.2.2 a₀ s₀ hs₀
  have key : (⟨_, h1⟩ * ⟨_, h2⟩ : X.R) = ⟨_, h3⟩ * ⟨_, h4⟩ :=
    Subtype.ext (by simp only [MulMemClass.mk_mul_mk]; rw [← map_mul, ← map_mul, h])
  apply IsFractionRing.injective (UntiltRing V X.ξ) (UntiltField V X.ξ)
  rw [map_zero, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, e1, e2, e3, e4, ← map_mul, ← map_mul, key,
    sub_self]

include hCy in
theorem seminorm_monomial_eq_of_isChartLift (c : ZariskiChart p π U) (ι : K →ₐ[k] K') (X : UntiltPoint V k K' t) {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hX : IsChartLift c ι X j τ) :
    X.seminorm (ι ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) = (V.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
  rw [seminorm_eq_norm_of_isChartLift hCy c ι X hX _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm]
  obtain ⟨htm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V X.ξ X.dist
  let N : WittVector p O →* NNReal := ⟨⟨untiltNorm V X.ξ, hunit 1 isUnit_one⟩, hmul⟩
  have hN : ∀ x, N x = untiltNorm V X.ξ x := fun _ => rfl
  congr 1
  rw [map_prod, ← hN, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, map_pow, hN]
  by_cases hi : i ∈ c.C.xs
  · obtain ⟨w, hw, hjt⟩ := hX.2.1.1 i hi
    rw [hjt, hmul, htm, hunit _ hw, mul_one]
  · rw [c.C.α_zero i hi, pow_zero, pow_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
