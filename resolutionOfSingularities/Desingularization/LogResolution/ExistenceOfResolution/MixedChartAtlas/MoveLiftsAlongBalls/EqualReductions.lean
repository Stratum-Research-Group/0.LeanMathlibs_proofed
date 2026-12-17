import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOver
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOverSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductionsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReduction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReductionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.EqualReductions
section

section

open NNReal MvPolynomial

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {r' : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.reduction_congr (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j j' : S →+* WittVector p O} {τ ξ : Fin n → O}
    {ξe : Fin r' → O}
    {ϖ : O} (hdiv : Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ} ≤ Ideal.span {ϖ})
    {ρ ρ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r' →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ}}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsReduction C j ξ ξe (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ) ρ) (hR' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsReduction C j' ξ ξe (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ) ρ')
    (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasEqualReductions C j j' ϖ)
    (hU : ∀ i ∉ C.xs, Ideal.Quotient.factor hdiv (ρ (algebraMap _ _
        (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)))) =
      Ideal.Quotient.factor hdiv (ρ' (algebraMap _ _
        (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C))))) :
    (Ideal.Quotient.factor hdiv).comp ρ = (Ideal.Quotient.factor hdiv).comp ρ' := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.torsorLaurentRing_hom_ext C
  · intro s
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing]
    rw [hR.1 s, hR'.1 s, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq,
      ← neg_sub]
    exact (Ideal.neg_mem_iff _).2 (hE.1 s)
  · intro x
    rcases x with i | e
    · by_cases hi : i ∈ C.xs
      · obtain ⟨l, hl, hρ⟩ := hR.2.1 i hi
        obtain ⟨l', hl', hρ'⟩ := hR'.2.1 i hi
        simp only [RingHom.comp_apply]
        rw [hρ, hρ', Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (hE.2 i hi)
        haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
        have key : (l - l' - l' * z * ϖ) * WittVector.constantCoeff (j (C.coord i)) = 0 := by
          linear_combination hl - hl' - l' * hz
        have := (mul_eq_zero.mp key).resolve_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.theta_coord_ne_zero V C hL hi)
        exact Ideal.mem_span_singleton'.2 ⟨l' * z, by linear_combination -this⟩
      · exact hU i hi
    · simp only [RingHom.comp_apply]
      rw [hR.2.2 e, hR'.2.2 e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.hasEqualReductions_of (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j j' : S →+* WittVector p O} {τ' ξ : Fin n → O}
    {ξe : Fin r' → O}
    {ϖ : O} (hdiv : Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ} ≤ Ideal.span {ϖ})
    {ρ ρ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r' →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ}}
    (hL' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ') (hA' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τ' ξ)
    (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsReduction C j ξ ξe (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ) ρ) (hR' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsReduction C j' ξ ξe (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ) ρ')
    (hq : (Ideal.Quotient.factor hdiv).comp ρ = (Ideal.Quotient.factor hdiv).comp ρ') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasEqualReductions C j j' ϖ := by
  refine ⟨fun s => ?_, fun i hi => ?_⟩
  · have := RingHom.congr_fun hq (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing (p := p) (r' := r') C s)
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing] at this
    rw [hR.1 s, hR'.1 s, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq] at this
    rw [← neg_sub]
    exact (Ideal.neg_mem_iff _).2 this
  · obtain ⟨l, hl, hρ⟩ := hR.2.1 i hi
    obtain ⟨l', hl', hρ'⟩ := hR'.2.1 i hi
    have := RingHom.congr_fun hq
      (algebraMap _ _ (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)))
    simp only [RingHom.comp_apply] at this
    rw [hρ, hρ', Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at this
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 this
    have hv : V.v l' * V.v (WittVector.constantCoeff (j' (C.coord i))) =
        V.v (WittVector.constantCoeff (j' (C.coord i))) := by
      rw [← map_mul, hl', _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.v_theta_coord_eq V C hL' hi, hA' i hi]
    have h0 : V.v (WittVector.constantCoeff (j' (C.coord i))) ≠ 0 :=
      fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.theta_coord_ne_zero V C hL' hi (V.eq_zero _ h)
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isUnit_of_v_eq_one V ((mul_eq_right₀ h0).1 hv))
    exact Ideal.mem_span_singleton'.2 ⟨u * c, by
      linear_combination (u * WittVector.constantCoeff (j (C.coord i))) * hc + u * hl - u * hl' +
        (WittVector.constantCoeff (j' (C.coord i)) - WittVector.constantCoeff (j (C.coord i))) * hu⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.EqualReductions
