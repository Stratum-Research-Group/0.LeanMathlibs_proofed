import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDistanceUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceDistanceOfSameCenter

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S] (V : PerfectCompleteValuation p O)

theorem definingEquation_eq_of_isTeichmullerLift {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {τ : S →+* O} {j : S →+* WittVector p O}
    (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ j) :
    j (C.definingEquation p) = (p : WittVector p O) - WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) * j C.g := by
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_sub, map_mul, map_natCast, map_prod, map_pow, hT.2,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt]

theorem untiltNorm_natCast_le_boundaryMonomialAt (hN : UntiltNormIsValuation V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {τ : S →+* O} {j : S →+* WittVector p O}
    (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ j) (hd : IsDistinguished V (j (C.definingEquation p))) :
    untiltNorm V (j (C.definingEquation p)) (p : WittVector p O) ≤ V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) := by
  apply ((hN _ hd).2.2.2.1 _ _).2
  have e : (p : WittVector p O) = j (C.definingEquation p) +
      WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) * j C.g := by
    rw [definingEquation_eq_of_isTeichmullerLift hT]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.subset_span (by simp))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

theorem coordinateNormAtCenter_teichmuller (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O) (i : Fin n) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.coordinateNormAtCenter V C (fun k => τ (C.coord k)) i = V.v (τ (C.logFactor i)) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.coordinateNormAtCenter Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
  split_ifs <;> simp

theorem max_chartDistance_untiltNorm_eq_max_tiltDist (hN : UntiltNormIsValuation V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {τ τ' : S →+* O} {jT jT' : S →+* WittVector p O}
    (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ jT) (hT' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ' jT')
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C jT (fun k => τ (C.coord k))) (hd' : IsDistinguished V (jT' (C.definingEquation p))) :
    max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jT jT') (untiltNorm V (jT' (C.definingEquation p)) (p : WittVector p O)) =
      max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltDist V C τ τ') (untiltNorm V (jT' (C.definingEquation p)) (p : WittVector p O)) := by
  have hi : ∀ i, max (untiltNorm V (jT' (C.definingEquation p)) (jT' (C.coord i) - jT (C.coord i)) /
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.coordinateNormAtCenter V C (fun k => τ (C.coord k)) i) (untiltNorm V (jT' (C.definingEquation p)) (p : WittVector p O)) =
      max (V.v (τ' (C.coord i) - τ (C.coord i)) / V.v (τ (C.logFactor i)))
        (untiltNorm V (jT' (C.definingEquation p)) (p : WittVector p O)) := by
    intro i
    have hpos := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.coordinateNormAtCenter_pos V hl i
    rw [coordinateNormAtCenter_teichmuller] at hpos ⊢
    rw [hT.2 i, hT'.2 i]
    apply Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_untiltNorm_teichmuller_sub_div_eq V hN hd' _ _ _ hpos
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
    split_ifs
    · exact le_rfl
    · rw [map_one, Valuation.map_one]; exact V.le_one _
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.chartDistance_eq_sup V hN hd' hl]
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltDist
  exact le_antisymm (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_sup_le_max_sup _ _ _ hi)
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_sup_le_max_sup _ _ _ fun i => (hi i).symm)

theorem valuation_boundaryMonomialAt_eq_of_tiltDist_lt_one {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {τ τ' : S →+* O} (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ ≠ 0)
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltDist V C τ τ' < 1) :
    V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ') = V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · congr 1
    have h0 : τ (C.coord i) ≠ 0 := fun h => hτ (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [h]; exact zero_pow (by have := C.α_pos i hi; omega)))
    have hpos : 0 < V.v (τ (C.coord i)) := pos_iff_ne_zero.2 (fun h => h0 (V.eq_zero _ h))
    have hle : V.v (τ' (C.coord i) - τ (C.coord i)) / V.v (τ (C.logFactor i)) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltDist V C τ τ' :=
      Finset.le_sup (f := fun i => V.v (τ' (C.coord i) - τ (C.coord i)) / V.v (τ (C.logFactor i)))
        (Finset.mem_univ i)
    have hν : C.logFactor i = C.coord i := if_pos hi
    rw [hν] at hle
    exact Valuation.map_eq_of_sub_lt _ ((div_lt_one hpos).1 (hle.trans_lt hB))
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem chartDistance_comm (hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistIsSymmetricUltrametric V n S) (hAC : MonicPolynomialsHaveRoots V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {j j' : S →+* WittVector p O}
    {τ₀ τ₀' : Fin n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ₀')
    (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j' j = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' :=
  (hU hAC C j j' j' τ₀ τ₀' τ₀' hj hj' hj' hs hs hd hd).1

theorem chartDistance_le_max (hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistIsSymmetricUltrametric V n S) (hAC : MonicPolynomialsHaveRoots V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {x y z : S →+* WittVector p O} {τx τy τz : Fin n → O} (hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C x τx)
    (hy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C y τy)
    (hz : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C z τz) (hdx : IsDistinguished V (x (C.definingEquation p))) (hdy : IsDistinguished V (y (C.definingEquation p)))
    (hxy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C x y) (hyz : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C y z) (dxy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C x y < 1)
    (dyz : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C y z < 1) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C x z ≤ max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C x y) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C y z) := by
  have hs := chartDistance_comm V hU hAC hx hy hxy dxy
  have := (hU hAC C y x z τy τx τz hy hx hz (isNear_symm hdx hdy hxy) hyz
    (hs.trans_lt dxy) dyz).2
  rwa [hs] at this

theorem isNear_trans {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' j'' : S →+* WittVector p O}
    (hy' : IsDistinguished V (j' (C.definingEquation p)))
    (hy'' : IsDistinguished V (j'' (C.definingEquation p))) (h1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') (h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j' j'') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j'' := by
  obtain ⟨ϖ1, hϖ1, hs1⟩ := exists_sub_mem_span_of_isNear h1
  obtain ⟨ϖ2, hϖ2, hs2⟩ := exists_sub_mem_span_of_isNear h2
  obtain ⟨a', w', ha', hw', he'⟩ := hy'
  obtain ⟨a'', w'', ha'', hw'', he''⟩ := hy''
  obtain ⟨c, hc, hle⟩ := exists_lt_one_le_valuation V (max (max (V.v ϖ1) (V.v ϖ2)) (max (V.v a') (V.v a'')))
    (max_lt (max_lt hϖ1 hϖ2) (max_lt ha' ha''))
  refine isNear_of_sub_mem_span c hc fun s => ?_
  have hsub := span_teichmuller_le_span_teichmuller V a'' a' w'' w' hw'' he'' he' c
    ((le_max_right _ _).trans ((le_max_right _ _).trans hle))
    ((le_max_left _ _).trans ((le_max_right _ _).trans hle))
  have m1 : j' s - j s ∈ Ideal.span ({WittVector.teichmuller p c, j'' (C.definingEquation p)} : Set (WittVector p O)) := by
    refine hsub (Ideal.span_le.2 ?_ (hs1 s))
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨teichmuller_mem_span_of_le V ((le_max_left _ _).trans ((le_max_left _ _).trans hle)) _,
      Ideal.subset_span (by simp)⟩
  have m2 : j'' s - j' s ∈ Ideal.span ({WittVector.teichmuller p c, j'' (C.definingEquation p)} : Set (WittVector p O)) := by
    refine Ideal.span_le.2 ?_ (hs2 s)
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨teichmuller_mem_span_of_le V ((le_max_right _ _).trans ((le_max_left _ _).trans hle)) _,
      Ideal.subset_span (by simp)⟩
  have e : j'' s - j s = (j'' s - j' s) + (j' s - j s) := by ring
  rw [e]
  exact Ideal.add_mem _ m2 m1

theorem isNear_iff_tiltUniformlyNear {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {τ τ' : S →+* O} {jT jT' : S →+* WittVector p O}
    (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ jT) (hT' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ' jT')
    (hw' : V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ') < 1) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C jT jT' ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltUniformlyNear V τ τ' := by
  have hcc : ∀ s, WittVector.constantCoeff (jT s) = τ s := fun s => RingHom.congr_fun hT.1 s
  have hcc' : ∀ s, WittVector.constantCoeff (jT' s) = τ' s := fun s => RingHom.congr_fun hT'.1 s
  constructor
  · intro h
    obtain ⟨ϖ, hϖ, hs⟩ := exists_sub_mem_span_of_isNear h
    obtain ⟨c, hc, hle⟩ := exists_lt_one_le_valuation V (max (V.v ϖ) (V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ'))) (max_lt hϖ hw')
    obtain ⟨d1, hd1⟩ := V.dvd_of_le ϖ c ((le_max_left _ _).trans hle)
    obtain ⟨d2, hd2⟩ := V.dvd_of_le (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ') c ((le_max_right _ _).trans hle)
    refine ⟨c, hc, fun s => ?_⟩
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (hs s)
    have h := congrArg WittVector.constantCoeff hab
    rw [map_add, map_mul, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, definingEquation_eq_of_isTeichmullerLift hT', map_sub, map_mul, PowerSeriesReductionMap.constantCoeff_p_eq_zero,
      PowerSeriesReductionMap.constantCoeff_teichmuller, map_sub, hcc s, hcc' s, hd1, hd2] at h
    rw [← h]
    have e : WittVector.constantCoeff a * (c * d1) + WittVector.constantCoeff b *
        (0 - c * d2 * WittVector.constantCoeff (jT' C.g)) = c * (WittVector.constantCoeff a * d1 -
          WittVector.constantCoeff b * d2 * WittVector.constantCoeff (jT' C.g)) := by ring
    rw [e, map_mul]
    exact mul_le_of_le_one_right (by positivity) (V.le_one _)
  · rintro ⟨ϖ, hϖ, hs⟩
    obtain ⟨c, hc, hle⟩ := exists_lt_one_le_valuation V (max (V.v ϖ) (V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ'))) (max_lt hϖ hw')
    refine isNear_of_sub_mem_span c hc fun s => ?_
    have hpc : (p : WittVector p O) ∈
        Ideal.span ({WittVector.teichmuller p c, jT' (C.definingEquation p)} : Set (WittVector p O)) := by
      rw [show (p : WittVector p O) = jT' (C.definingEquation p) +
          WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ') * jT' C.g by rw [definingEquation_eq_of_isTeichmullerLift hT']; ring]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right _ _ (teichmuller_mem_span_of_le V ((le_max_right _ _).trans hle) _))
    obtain ⟨d, hd⟩ := V.dvd_of_le (τ' s - τ s) c ((hs s).trans ((le_max_left _ _).trans hle))
    obtain ⟨y, hy⟩ := PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero
      (jT' s - jT s - WittVector.teichmuller p c * WittVector.teichmuller p d) (by
      rw [map_sub, map_sub, hcc', hcc, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, PowerSeriesReductionMap.constantCoeff_teichmuller, ← hd, sub_self])
    have e : jT' s - jT s = WittVector.teichmuller p c * WittVector.teichmuller p d +
        (p : WittVector p O) * y := by
      linear_combination hy
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ hpc)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceDistanceOfSameCenter

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceDistanceOfSameCenter Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem correspondenceDistanceOfUniformNear_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hN : UntiltNormIsValuation V)
    (hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistIsSymmetricUltrametric V n S) (hTL : ExistsUniqueTeichmullerLift (p := p) (O := O) n S) (hTeichmullerChartLift : TeichmullerLiftIsChartLift V n S)
    (hCB : CorrespondenceIffNearTeichmullerLift V n S) : CorrespondenceDistanceOfUniformNear V n S := by
  intro hAC C j j' τ₀ τ₀' τ τ' hj hj' hd hd' hc hc'
  obtain ⟨jT, hT, -⟩ := hTL C τ
  obtain ⟨jT', hT', -⟩ := hTL C τ'
  obtain ⟨hlT, hdT⟩ := hTeichmullerChartLift C τ jT hc.1 hT
  obtain ⟨hlT', hdT'⟩ := hTeichmullerChartLift C τ' jT' hc'.1 hT'
  obtain ⟨hs1, hb1⟩ := (hCB hAC C j jT τ₀ τ hj hd hc.1 hT).1 hc
  obtain ⟨hs1', hb1'⟩ := (hCB hAC C j' jT' τ₀' τ' hj' hd' hc'.1 hT').1 hc'
  have hw : V.v (boundaryMonomialAt C τ) < 1 := hc.1.2
  have hw' : V.v (boundaryMonomialAt C τ') < 1 := hc'.1.2
  have hEw := untiltNorm_natCast_le_boundaryMonomialAt V hN hT' hdT'
  have hE1 := hEw.trans_lt hw'
  have hK := max_chartDistance_untiltNorm_eq_max_tiltDist V hN hT hT' hlT hdT'
  have hNearIff := isNear_iff_tiltUniformlyNear V hT hT' hw'
  have d1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jT j < 1 := hb1.trans_lt hw
  have d1' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jT' j' < 1 := hb1'.trans_lt hw'
  have e1 := chartDistance_comm V hU hAC hlT hj hs1 d1
  have e1' := chartDistance_comm V hU hAC hlT' hj' hs1' d1'
  have fwd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1 → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C jT jT' ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jT jT' ≤ max (max (V.v (boundaryMonomialAt C τ)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j')) (V.v (boundaryMonomialAt C τ')) := by
    intro hs hlt
    have s1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C jT j' := isNear_trans V hd hd' hs1 hs
    have t1 := chartDistance_le_max V hU hAC hlT hj hj' hdT hd hs1 hs d1 hlt
    have t1' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jT j' ≤ max (V.v (boundaryMonomialAt C τ)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j') :=
      t1.trans (max_le_max hb1 le_rfl)
    have hs1'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j' jT' := isNear_symm hdT' hd' hs1'
    have s2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C jT jT' := isNear_trans V hd' hdT' s1 hs1''
    have t2 := chartDistance_le_max V hU hAC hlT hj' hlT' hdT hd' s1 hs1''
      (t1'.trans_lt (max_lt hw hlt)) (e1'.trans_lt d1')
    exact ⟨s2, t2.trans (max_le_max t1' (e1'.trans_le hb1'))⟩
  have bwd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C jT jT' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jT jT' < 1 → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j' ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' ≤ max (max (V.v (boundaryMonomialAt C τ)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jT jT')) (V.v (boundaryMonomialAt C τ')) := by
    intro s2 d2
    have s3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C jT j' := isNear_trans V hdT' hd' s2 hs1'
    have t3 := chartDistance_le_max V hU hAC hlT hlT' hj' hdT hdT' s2 hs1' d2 d1'
    have t3' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jT j' ≤ max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jT jT') (V.v (boundaryMonomialAt C τ')) :=
      t3.trans (max_le_max le_rfl hb1')
    have hs1s : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j jT := isNear_symm hdT hd hs1
    have t4 := chartDistance_le_max V hU hAC hj hlT hj' hd hdT hs1s s3 (e1.trans_lt d1)
      (t3'.trans_lt (max_lt d2 hw'))
    refine ⟨isNear_trans V hdT hd' hs1s s3, t4.trans (max_le ?_ ?_)⟩
    · exact (e1.trans_le hb1).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact t3'.trans (max_le_max (le_max_right _ _) le_rfl)
  have hBlt : ∀ _hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1 →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jT jT' < 1 ∧ tiltDist V C τ τ' < 1 := by
    intro hs hlt
    have hDt := (fwd hs hlt).2.trans_lt (max_lt (max_lt hw hlt) hw')
    refine ⟨hDt, (le_max_left _ (untiltNorm V (jT' (C.definingEquation p)) (p : WittVector p O))).trans_lt ?_⟩
    rw [← hK]; exact max_lt hDt hE1
  refine ⟨⟨fun ⟨hs, hlt⟩ => ⟨hNearIff.1 (fwd hs hlt).1, (hBlt hs hlt).2⟩, fun ⟨hsB, hB⟩ => ?_⟩, ?_⟩
  · have hDt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jT jT' < 1 :=
      (le_max_left _ (untiltNorm V (jT' (C.definingEquation p)) (p : WittVector p O))).trans_lt
        (by rw [hK]; exact max_lt hB hE1)
    obtain ⟨s4, b4⟩ := bwd (hNearIff.2 hsB) hDt
    exact ⟨s4, b4.trans_lt (max_lt (max_lt hw hDt) hw')⟩
  · intro hs hlt
    obtain ⟨hDt, hB⟩ := hBlt hs hlt
    have hww := valuation_boundaryMonomialAt_eq_of_tiltDist_lt_one V hc.1.1 hB
    obtain ⟨s2, b2⟩ := fwd hs hlt
    obtain ⟨-, b4⟩ := bwd s2 hDt
    rw [hww] at b2 b4 hEw
    refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_eq_max_of_le_max _ _ _ _ b4 b2 ?_ ?_
    · exact (le_max_left _ _).trans (hK.le.trans (max_le_max le_rfl hEw))
    · exact (le_max_left _ _).trans (hK.symm.le.trans (max_le_max le_rfl hEw))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
