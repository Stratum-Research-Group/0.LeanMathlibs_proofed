import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametricSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartDistanceSupplement
section

open NNReal

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.map_equation_of_isTeichmullerLift {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ : S →+* O} {j : S →+* WittVector p O}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j) :
    j (C.equation p) = (p : WittVector p O) - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) * j C.g := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast, map_prod, map_pow, hT.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.untiltNorm_p_le_tiltUniformizer (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ : S →+* O}
    {j : S →+* WittVector p O}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (p : WittVector p O) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) := by
  apply ((hN _ hd).2.2.2.1 _ _).2
  have e : (p : WittVector p O) =
      j (C.equation p) + WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) * j C.g := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.map_equation_of_isTeichmullerLift hT]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.subset_span (by simp))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.coordRadius_eq_valuation_logCoordOrOne (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C (fun k => τ (C.coord k)) i = V.v (τ (C.logCoordOrOne i)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
  split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_chartDist_untiltNorm_eq_max_tiltChartDist (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ τ' : S →+* O}
    {jT jT' : S →+* WittVector p O}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jT) (hT' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ' jT') (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C jT (fun k => τ (C.coord k)))
    (hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (jT' (C.equation p))) :
    max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jT jT') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jT' (C.equation p)) (p : WittVector p O)) =
      max (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ τ') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jT' (C.equation p)) (p : WittVector p O)) := by
  have hi : ∀ i, max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jT' (C.equation p)) (jT' (C.coord i) - jT (C.coord i)) /
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C (fun k => τ (C.coord k)) i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jT' (C.equation p)) (p : WittVector p O)) =
      max (V.v (τ' (C.coord i) - τ (C.coord i)) / V.v (τ (C.logCoordOrOne i)))
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jT' (C.equation p)) (p : WittVector p O)) := by
    intro i
    have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius_pos V hl i
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.coordRadius_eq_valuation_logCoordOrOne] at hpos ⊢
    rw [hT.2 i, hT'.2 i]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_untiltNorm_teichmuller_sub_div_eq V hN hd' _ _ _ hpos
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    split_ifs
    · exact le_rfl
    · rw [map_one, Valuation.map_one]; exact V.le_one _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.chartDist_eq_sup V hN hd' hl]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist
  exact le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_sup_le_max_sup _ _ _ hi) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_sup_le_max_sup _ _ _ fun i => (hi i).symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.v_tiltUniformizer_eq_of_tiltChartDist_lt_one {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ τ' : S →+* O} (hτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ ≠ 0) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ τ' < 1) :
    V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ') = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · congr 1
    have h0 : τ (C.coord i) ≠ 0 := fun h => hτ (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [h]; exact zero_pow (by have := C.α_pos i hi; omega)))
    have hpos : 0 < V.v (τ (C.coord i)) := pos_iff_ne_zero.2 (fun h => h0 (V.eq_zero _ h))
    have hle : V.v (τ' (C.coord i) - τ (C.coord i)) / V.v (τ (C.logCoordOrOne i)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ τ' :=
      Finset.le_sup (f := fun i => V.v (τ' (C.coord i) - τ (C.coord i)) / V.v (τ (C.logCoordOrOne i)))
        (Finset.mem_univ i)
    have hν : C.logCoordOrOne i = C.coord i := if_pos hi
    rw [hν] at hle
    exact Valuation.map_eq_of_sub_lt _ ((div_lt_one hpos).1 (hle.trans_lt hB))
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_comm_of_lt_one (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistUltrametric V n S) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {j j' : S →+* WittVector p O}
    {τ₀ τ₀' : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀')
    (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j' j = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' :=
  (hU hAC C j j' j' τ₀ τ₀' τ₀' hj hj' hj' hs hs hd hd).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_le_max_of_lt_one (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistUltrametric V n S) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {x y z : S →+* WittVector p O}
    {τx τy τz : Fin n → O} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C x τx) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C y τy) (hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C z τz)
    (hxy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V x y) (hyz : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V y z) (dxy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C x y < 1)
    (dyz : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C y z < 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C x z ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C x y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C y z) := by
  have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_comm_of_lt_one V hU hAC hx hy hxy dxy
  have := (hU hAC C y x z τy τx τz hy hx hz (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.hasSameCenter_symm V hxy) hyz
    (hs.trans_lt dxy) dyz).2
  rwa [hs] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.hasSameCenter_trans {j j' j'' : S →+* WittVector p O} (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j')
    (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j' j'') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j'' := fun s => by
  have e : WittVector.constantCoeff (j'' s - j s) =
      WittVector.constantCoeff (j'' s - j' s) + WittVector.constantCoeff (j' s - j s) := by
    rw [← map_add, sub_add_sub_cancel]
  rw [e]
  exact V.v.map_add_lt (h2 s) (h1 s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.hasSameCenter_iff_hasSameCenterTilt {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ τ' : S →+* O} {jT jT' : S →+* WittVector p O}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jT)
    (hT' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ' jT') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jT jT' ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V τ τ' := by
  have h1 : ∀ s, WittVector.constantCoeff (jT s) = τ s := fun s => RingHom.congr_fun hT.1 s
  have h1' : ∀ s, WittVector.constantCoeff (jT' s) = τ' s := fun s => RingHom.congr_fun hT'.1 s
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter, map_sub, h1, h1']

end

section

open NNReal

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePreservesDist_of_correspondsIffInBall (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V)
    (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistUltrametric V n S) (hTL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUniqueTeichmullerLift (p := p) (O := O) n S) (hTI : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLiftIsPointLift V n S)
    (hCB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall V n S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist V n S := by
  intro hAC C j j' τ₀ τ₀' τ τ' hj hj' hd hd' hc hc'
  obtain ⟨jT, hT, -⟩ := hTL C τ
  obtain ⟨jT', hT', -⟩ := hTL C τ'
  obtain ⟨hlT, hdT⟩ := hTI C τ jT hc.1 hT
  obtain ⟨hlT', hdT'⟩ := hTI C τ' jT' hc'.1 hT'
  obtain ⟨hs1, hb1⟩ := (hCB hAC C j jT τ₀ τ hj hd hc.1 hT).1 hc
  obtain ⟨hs1', hb1'⟩ := (hCB hAC C j' jT' τ₀' τ' hj' hd' hc'.1 hT').1 hc'
  have hw : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) < 1 := hc.1.2
  have hw' : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ') < 1 := hc'.1.2
  have hEw := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.untiltNorm_p_le_tiltUniformizer V hN hT' hdT'
  have hE1 := hEw.trans_lt hw'
  have hK := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_chartDist_untiltNorm_eq_max_tiltChartDist V hN hT hT' hlT hdT'
  have hSC := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.hasSameCenter_iff_hasSameCenterTilt V hT hT'
  have d1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jT j < 1 := hb1.trans_lt hw
  have d1' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jT' j' < 1 := hb1'.trans_lt hw'
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_comm_of_lt_one V hU hAC hlT hj hs1 d1
  have e1' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_comm_of_lt_one V hU hAC hlT' hj' hs1' d1'
  have fwd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jT jT' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jT jT' ≤ max (max (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j')) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ')) := by
    intro hs hlt
    have s1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jT j' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.hasSameCenter_trans V hs1 hs
    have t1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_le_max_of_lt_one V hU hAC hlT hj hj' hs1 hs d1 hlt
    have t1' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jT j' ≤ max (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j') :=
      t1.trans (max_le_max hb1 le_rfl)
    have s2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jT jT' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.hasSameCenter_trans V s1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.hasSameCenter_symm V hs1')
    have t2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_le_max_of_lt_one V hU hAC hlT hj' hlT' s1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.hasSameCenter_symm V hs1')
      (t1'.trans_lt (max_lt hw hlt)) (e1'.trans_lt d1')
    exact ⟨s2, t2.trans (max_le_max t1' (e1'.trans_le hb1'))⟩
  have bwd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jT jT' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jT jT' < 1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' ≤ max (max (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jT jT')) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ')) := by
    intro s2 d2
    have s3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jT j' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.hasSameCenter_trans V s2 hs1'
    have t3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_le_max_of_lt_one V hU hAC hlT hlT' hj' s2 hs1' d2 d1'
    have t3' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jT j' ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jT jT') (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ')) :=
      t3.trans (max_le_max le_rfl hb1')
    have t4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_le_max_of_lt_one V hU hAC hj hlT hj' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.hasSameCenter_symm V hs1) s3 (e1.trans_lt d1)
      (t3'.trans_lt (max_lt d2 hw'))
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.hasSameCenter_trans V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.hasSameCenter_symm V hs1) s3, t4.trans (max_le ?_ ?_)⟩
    · exact (e1.trans_le hb1).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact t3'.trans (max_le_max (le_max_right _ _) le_rfl)
  have hBlt : ∀ hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1 →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jT jT' < 1 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ τ' < 1 := by
    intro hs hlt
    have hDt := (fwd hs hlt).2.trans_lt (max_lt (max_lt hw hlt) hw')
    refine ⟨hDt, (le_max_left _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jT' (C.equation p)) (p : WittVector p O))).trans_lt ?_⟩
    rw [← hK]; exact max_lt hDt hE1
  refine ⟨⟨fun ⟨hs, hlt⟩ => ⟨hSC.1 (fwd hs hlt).1, (hBlt hs hlt).2⟩, fun ⟨hsB, hB⟩ => ?_⟩, ?_⟩
  · have hDt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jT jT' < 1 :=
      (le_max_left _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jT' (C.equation p)) (p : WittVector p O))).trans_lt
        (by rw [hK]; exact max_lt hB hE1)
    obtain ⟨s4, b4⟩ := bwd (hSC.2 hsB) hDt
    exact ⟨s4, b4.trans_lt (max_lt (max_lt hw hDt) hw')⟩
  · intro hs hlt
    obtain ⟨hDt, hB⟩ := hBlt hs hlt
    have hww := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.v_tiltUniformizer_eq_of_tiltChartDist_lt_one V hc.1.1 hB
    obtain ⟨s2, b2⟩ := fwd hs hlt
    obtain ⟨-, b4⟩ := bwd s2 hDt
    rw [hww] at b2 b4 hEw
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_eq_max_of_le_max _ _ _ _ b4 b2 ?_ ?_
    · exact (le_max_left _ _).trans (hK.le.trans (max_le_max le_rfl hEw))
    · exact (le_max_left _ _).trans (hK.symm.le.trans (max_le_max le_rfl hEw))

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartDistanceSupplement
