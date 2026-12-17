import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem chartDistance_congr (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (j j' j'' : S →+* WittVector p O)
    (hs : Ideal.span {j'' (C.definingEquation p)} = Ideal.span {j' (C.definingEquation p)})
    (hm : ∀ s, j' s - j'' s ∈ Ideal.span {j' (C.definingEquation p)}) :
    chartDistance V C j j' = chartDistance V C j j'' := by
  unfold chartDistance
  congr 1
  funext i
  rw [ChartEquationNorm.untiltNorm_eq_of_sub_mem_span V (x := j' (C.coord i) - j (C.coord i)) (y := j'' (C.coord i) - j (C.coord i))
    (by rw [sub_sub_sub_cancel_right]; exact hm _)]
  rw [ChartEquationNorm.untiltNorm_eq_of_span_eq V hs.symm, ChartEquationNorm.untiltNorm_eq_of_span_eq V hs.symm]

theorem untiltNormLeBoundaryValueMulDist_of_ballPointSurjective {V : PerfectCompleteValuation p O} (hO : BallPointSurjective V n S) (hB : UntiltDistLeMulRadius V n) (hP : FormalExpansionEquationIsDistinguishedSeries V n S)
    (hC : BallPointIsLiftWithDistEqRadius V n S) (hX : ExistsUniqueFormalExpansionMap p O n S) : UntiltNormLeBoundaryValueMulDist V n S := by
  intro hAC C j j' τ₀ τ₀' hL hL' hSC hd
  obtain ⟨J, hJ⟩ := (hX C j).1
  obtain ⟨ε, ψ, hψ, hspan, hmod⟩ := hO hAC C j j' τ₀ τ₀' J hL hL' hJ hSC hd
  obtain ⟨h, hh⟩ := hP C j τ₀ J hL hJ
  have hCε := (hC C j τ₀ J ε ψ hL hJ hψ).2
  have hB1 := hB (∏ i, τ₀ i ^ C.α i) h ε ψ (ChartEquationNorm.constantCoeffAlgHom n) hL.2.2 hψ (ChartEquationNorm.isOpenUnitBallPoint_constantCoeffAlgHom V n)
  rw [← hh] at hB1
  have h0 : ChartEquationNorm.constantCoeffAlgHom n (J (C.definingEquation p)) = j (C.definingEquation p) := hJ.1 _
  rw [h0] at hB1
  have hd' : chartDistance V C j j' = ballRadius V ε := by
    rw [chartDistance_congr V C j j' (ψ.toRingHom.comp J) (by simpa using hspan) (fun s => by simpa using hmod s), hCε]
  rw [hd', ChartEquationNorm.untiltNorm_eq_of_span_eq V hspan.symm]
  exact hB1

theorem ne_zero_of_isLift_of_mem_logCoords (V : PerfectCompleteValuation p O) {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hj : IsLift V C j τ₀) {i : Fin n} (hi : i ∈ C.xs) : τ₀ i ≠ 0 := by
  intro h0
  apply hj.2.1
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [h0]
  exact zero_pow (by have := C.α_pos i hi; omega)

theorem untiltNorm_logFactor_eq_and_coord_sub_le (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (C : StrictLogChart p n S) (j j₂ : S →+* WittVector p O)
    (τ₀ τ₂ : Fin n → O) (hj : IsLift V C j τ₀) (hj₂ : IsLift V C j₂ τ₂) {ξ ξ' : WittVector p O}
    (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ') (hjj : ∀ s, j₂ s - j s ∈ Ideal.span {ξ}) (i : Fin n) :
    untiltNorm V ξ' (j₂ (C.logFactor i)) = untiltNorm V ξ' (j (C.logFactor i)) ∧ 0 < untiltNorm V ξ' (j (C.logFactor i)) ∧
      untiltNorm V ξ' (j₂ (C.coord i) - j (C.coord i)) ≤ untiltNorm V ξ' ξ * untiltNorm V ξ' (j (C.logFactor i)) := by
  obtain ⟨htm, hmul, -, -, hzero, -, hcong, -, -, hunit, -⟩ := hN ξ hξ
  obtain ⟨htm', hmul', -, -, -, hle1', -, -, -, hunit', -⟩ := hN ξ' hξ'
  by_cases hi : i ∈ C.xs
  · have hν : ∀ k : S →+* WittVector p O, k (C.logFactor i) = k (C.coord i) := fun k => by simp [StrictLogChart.logFactor, hi]
    rw [hν, hν]
    obtain ⟨w, hw, hjt⟩ := hj.1 i hi
    obtain ⟨w₂, hw₂, hj₂t⟩ := hj₂.1 i hi
    have hτ0 : V.v (τ₀ i) ≠ 0 := fun h => ne_zero_of_isLift_of_mem_logCoords V hj hi (V.eq_zero _ h)
    have hτ : V.v (τ₂ i) = V.v (τ₀ i) := by
      have := hcong _ _ (hjj (C.coord i))
      rwa [hjt, hj₂t, hmul, hmul, htm, htm, hunit _ hw, hunit _ hw₂, mul_one, mul_one] at this
    obtain ⟨e, he⟩ := V.dvd_of_le (τ₂ i) (τ₀ i) hτ.le
    have hdiff : j₂ (C.coord i) - j (C.coord i) = WittVector.teichmuller p (τ₀ i) *
        (WittVector.teichmuller p e * w₂ - w) := by
      rw [hjt, hj₂t, he, map_mul]; ring
    have hz : WittVector.teichmuller p e * w₂ - w ∈ Ideal.span {ξ} := by
      have hm : WittVector.teichmuller p (τ₀ i) * (WittVector.teichmuller p e * w₂ - w) ∈ Ideal.span {ξ} := by
        rw [← hdiff]; exact hjj _
      have h0 := (hzero _).2 hm
      rw [hmul, htm] at h0
      exact (hzero _).1 ((mul_eq_zero.1 h0).resolve_left hτ0)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hjt, hj₂t, hmul', hmul', htm', htm', hunit' _ hw, hunit' _ hw₂, hτ]
    · rw [hjt, hmul', htm', hunit' _ hw, mul_one]; exact pos_iff_ne_zero.2 hτ0
    · rw [hdiff, ← hz, hmul', hmul', hjt, hmul', htm', hunit' _ hw, mul_one]
      calc _ ≤ V.v (τ₀ i) * (1 * untiltNorm V ξ' ξ) := by gcongr; exact hle1' z
        _ = _ := by ring
  · have hν : ∀ k : S →+* WittVector p O, k (C.logFactor i) = 1 := fun k => by simp [StrictLogChart.logFactor, hi]
    rw [hν, hν, hunit' 1 isUnit_one]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (hjj (C.coord i))
    refine ⟨rfl, one_pos, ?_⟩
    rw [← hz, hmul', mul_one]
    calc _ ≤ 1 * untiltNorm V ξ' ξ := by gcongr; exact hle1' z
      _ = _ := one_mul _

theorem distIndependentOfLift_of_liftEquationIsDistinguished (V : PerfectCompleteValuation p O) (hB1 : UntiltNormLeBoundaryValueMulDist V n S) (hN : UntiltNormIsValuation V) (h12 : UntiltNormSymmUltrametric V)
    (hLD : LiftEquationIsDistinguished V n S) : DistIndependentOfLift V n S := by
  intro hAC C j j₂ j' j'₂ τ₀ τ₂ τ₀' τ₂' hj hj₂ hj' hj'₂ hjj hj'j hSC hd
  have hξ := hLD C j τ₀ hj
  have hξ' := hLD C j' τ₀' hj'
  have hξ'₂ := hLD C j'₂ τ₂' hj'₂
  have hB := hB1 hAC C j j' τ₀ τ₀' hj hj' hSC hd
  have hU := LogCoordinateNorm.untiltNorm_eq_of_span_eq V (LogCoordinateNorm.span_singleton_eq_of_sub_mem_span V hN h12 hξ' hξ'₂ (hj'j _))
  have hD := untiltNorm_logFactor_eq_and_coord_sub_le V hN C j j₂ τ₀ τ₂ hj hj₂ hξ hξ' hjj
  obtain ⟨-, -, hadd', -, -, -, hcong', -, -, -, -⟩ := hN _ hξ'
  unfold chartDistance at hB ⊢
  rw [← hU]
  have hfun : (fun i => untiltNorm V (j' (C.definingEquation p)) (j'₂ (C.coord i) - j₂ (C.coord i)) /
        untiltNorm V (j' (C.definingEquation p)) (j₂ (C.logFactor i))) =
      fun i => untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j₂ (C.coord i)) / untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)) := by
    funext i
    rw [(hD i).1, hcong' _ _ ?_]
    rw [show j'₂ (C.coord i) - j₂ (C.coord i) - (j' (C.coord i) - j₂ (C.coord i)) = j'₂ (C.coord i) - j' (C.coord i) by ring]
    exact hj'j _
  rw [hfun]
  refine LogCoordinateNorm.sup_div_eq_of_le_max (fun i => untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)))
    (fun i => untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j₂ (C.coord i)))
    (fun i => untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)))
    (fun i => untiltNorm V (j' (C.definingEquation p)) (j₂ (C.coord i) - j (C.coord i))) _ hj.2.2 (fun i => (hD i).2.1)
    (fun i => ((hD i).2.2).trans (mul_le_mul_of_nonneg_right hB zero_le)) (fun i => ?_) (fun i => ?_)
  · rw [show j' (C.coord i) - j₂ (C.coord i) = (j' (C.coord i) - j (C.coord i)) - (j₂ (C.coord i) - j (C.coord i)) by ring]
    exact LogCoordinateNorm.untiltNorm_sub_le_max V hN hξ' _ _
  · rw [show j' (C.coord i) - j (C.coord i) = (j' (C.coord i) - j₂ (C.coord i)) + (j₂ (C.coord i) - j (C.coord i)) by ring]
    exact hadd' _ _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates
