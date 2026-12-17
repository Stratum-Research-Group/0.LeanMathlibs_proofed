import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartLiftSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
namespace VanishingLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
variable {n : ℕ} {S : Type u} [CommRing S]

theorem exists_mem_vanishingLogCoordinates_exponent_ne_zero (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ₀) : ∃ i ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates Vp C τ₀, C.α i ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : Vp.v (∏ i, τ₀ i ^ C.α i) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hα : C.α i = 0
    · rw [hα, pow_zero, map_one]
    · have hxs : i ∈ C.xs := by
        by_contra hx; exact hα (C.α_zero i hx)
      have hns : ¬ Vp.v (τ₀ i) < 1 := fun hlt =>
        hα (h i (Finset.mem_filter.2 ⟨hxs, hlt⟩))
      rw [map_pow, le_antisymm (Vp.le_one _) (not_lt.1 hns), one_pow]
  have := hL.2.2
  rw [h1] at this
  exact lt_irrefl _ this

theorem monomial_mem_vanishingLogCoordinateIdeal (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ₀) : C.monomial ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal Vp C τ₀ := by
  obtain ⟨i, hi, hα⟩ := exists_mem_vanishingLogCoordinates_exponent_ne_zero Vp C j τ₀ hL
  have hd : C.coord i ∣ C.monomial := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial
    exact (dvd_pow_self (C.coord i) hα).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  exact Ideal.mem_of_dvd _ hd (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, Finset.mem_coe.2 hi, rfl⟩))

theorem v_constantCoeff_lt_one_of_mem_vanishingLogCoordinateIdeal (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ₀) {s : S} (hs : s ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal Vp C τ₀) :
    Vp.v (WittVector.constantCoeff (j s)) < 1 := by
  suffices h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal Vp C τ₀ ≤
      Ideal.comap ((WittVector.constantCoeff).comp j) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LinearFormMonomialValuation.valuationMaximalIdeal Vp) from h hs
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal, Ideal.span_le]
  rintro x (rfl | ⟨i, hi, rfl⟩)
  · show Vp.v (WittVector.constantCoeff (j (p : S))) < 1
    rw [map_natCast, map_natCast, CharP.cast_eq_zero, map_zero]; exact zero_lt_one
  · have hi' := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    obtain ⟨w, -, hw⟩ := hL.1 i hi'.1
    show Vp.v (WittVector.constantCoeff (j (C.coord i))) < 1
    rw [hw, map_mul, map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (Vp.le_one _)) hi'.2
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
variable {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem exists_sub_mem_vanishingLogCoordinateIdeal (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (j : c.S →+* WittVector p O) (τ : Fin c.n → O)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C j τ) (s : c.S) :
    ∃ (a : c.A) (s' : c.S), Ideal.Quotient.mk _ s' = c.fch.ι a ∧ s - s' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal Vp c.C τ := by
  obtain ⟨r, y, h⟩ := (c.fch.modπ 1).1 s
  refine ⟨r, s - c.C.monomial ^ 1 * y, ?_, ?_⟩
  · rw [map_sub, ← h, sub_sub_cancel]
  · rw [sub_sub_cancel, pow_one]
    exact Ideal.mul_mem_right _ _ (monomial_mem_vanishingLogCoordinateIdeal Vp c.C j τ hL)

noncomputable def vanishingCoordinateIdeal (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (τ : Fin c.n → O) : Ideal c.A :=
  Ideal.span ((fun i => c.xA i) '' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates Vp c.C τ : Set (Fin c.n)))

theorem prod_coordinate_pow_mem_vanishingCoordinateIdeal (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (j : c.S →+* WittVector p O) (τ : Fin c.n → O)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C j τ) : (∏ i, c.xA i ^ c.C.α i) ∈ vanishingCoordinateIdeal Vp c τ := by
  obtain ⟨i, hi, hα⟩ := exists_mem_vanishingLogCoordinates_exponent_ne_zero Vp c.C j τ hL
  have hd : c.xA i ∣ ∏ i, c.xA i ^ c.C.α i :=
    (dvd_pow_self (c.xA i) hα).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  exact Ideal.mem_of_dvd _ hd (Ideal.subset_span ⟨i, Finset.mem_coe.2 hi, rfl⟩)

theorem mk_monomial_eq_toQuotient_prod (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) :
    Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) c.C.monomial = c.fch.ι (∏ i, c.xA i ^ c.C.α i) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hα : c.C.α i = 0
  · simp [hα]
  · have hxs : i ∈ c.C.xs := by
      by_contra hx; exact hα (c.C.α_zero i hx)
    rw [map_pow, map_pow, c.hx i]
end

end VanishingLogCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
