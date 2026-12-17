import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.SeminormEstimates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.TeichmullerRescaling
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasicSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerSpanMembership
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.ReesPrimesOverIntLocalization
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.untiltNorm_eq_valuation_mul {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {n : ℕ}
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    {Φ G H K' : MvPowerSeries (Fin n) (WittVector p O)}
    {a : O} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (ψ Φ))
    (hGH : H * algebraMap (WittVector p O) _ (WittVector.teichmuller p a) + K' * Φ = G) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ Φ) (ψ G) = V.v a * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ Φ) (ψ H) := by
  obtain ⟨hT, hmul, -, -, -, -, hcg, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
  have e : ψ G - ψ H * WittVector.teichmuller p a = ψ K' * ψ Φ := by
    rw [← hGH, map_add, map_mul, map_mul, AlgHom.commutes]; simp
  rw [hcg (ψ G) (ψ H * WittVector.teichmuller p a)
      (by rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)),
    hmul, hT, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.valuation_constantCoeff_lt_one_iff_of_isOpenUnitBallPoint {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {n : ℕ} (b : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V b ψ) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (H : MvPowerSeries (Fin n) (WittVector p O)) :
    V.v (WittVector.constantCoeff (ψ H)) < 1 ↔
      V.v (WittVector.constantCoeff (MvPowerSeries.constantCoeff H)) < 1 := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.valuation_constantCoeff_lt_one_iff_of_sub
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ hψ H
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.untiltNorm_lt_one_iff hξ _).1 (lt_of_le_of_lt h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one V hψ.1))

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.lt_untiltMaxNorm_pow_iff_of_mem_polydisc (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (M : Submonoid ℤ) [IsLocalization M Λ] (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (ρ : Fin D.n → ℝ) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K)
    (j : D.S →+* WittVector p O)
    (hT : ∀ f ∈ T, f ∈ D.R) (hP : D.IsChartLiftOf V P j) (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1)
    (hconst : ∀ Q j', D.IsChartLiftOf V Q j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) D.C j j' ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm Q T = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T)
    (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j' : D.S →+* WittVector p O) (hQ : D.IsChartLiftOf V Q j')
    (hin : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) D.C j j' ρ)
    (d : ℕ) (h : K) (hh : h ∈ D.R)
    (hi : h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ d : Submodule D.R K) : Set K)) :
    P.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d ↔ Q.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d := by
  classical
  set c := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T with hcdef
  have hc0 : 0 ≤ c := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg T P.seminorm (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_nonneg P x)
  have hc1 : c ≤ 1 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg T P.seminorm zero_le_one (fun f hf => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift_le V D P j hP ⟨f, hT f hf⟩)
  rcases (pow_nonneg hc0 d).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact ⟨fun h1 => absurd h1 (not_lt.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_nonneg P h)), fun h1 => absurd h1 (not_lt.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_nonneg Q h))⟩
  obtain ⟨a, ha⟩ := V.exists_val ⟨c ^ d, pow_nonneg hc0 d⟩ (by exact_mod_cast hpos)
    (by show c ^ d ≤ 1; exact pow_le_one₀ hc0 hc1)
  have har : (V.v a : ℝ) = c ^ d := by rw [ha]; rfl
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at har; push_cast at har; linarith
  obtain ⟨J, hG⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) D.n D.S D.C j).1
  have hL : ∃ τ₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V D.C j τ₀ := by obtain ⟨-, -, hL, -⟩ := hP; exact hL
  obtain ⟨τ₀, hL⟩ := hL
  obtain ⟨h0, hΦ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.equationEqDistinguishedPowerSeries V D.C j τ₀ J hL hG
  have hπ : V.v (∏ i, τ₀ i ^ D.C.α i) < 1 := hL.2.2
  choose r hr using fun i => V.exists_val ⟨ρ i, (hρ i).1.le⟩ (by exact_mod_cast (hρ i).1)
    (by exact_mod_cast (hρ i).2)
  have hr' : ∀ i, (V.v (r i) : ℝ) = ρ i := fun i => by rw [hr i]; rfl
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨h, hh⟩)
  set Φr := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r (J (D.C.equation p)) with hΦr
  have hΦr' : Φr = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ₀ i ^ D.C.α i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r h0) := by rw [hΦr, hΦ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.rescaleTeichmuller_substitution]
  have hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r (J s) ∈ Ideal.span ({algebraMap (WittVector p O) _ (WittVector.teichmuller p a), Φr} :
      Set (MvPowerSeries (Fin D.n) (WittVector p O))) := by
    rw [hΦr']
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaUnitBall V D.n _ _ _ a hπ ha0 (fun ε ψ hψ => ?_)
    rw [← hΦr', hΦr, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.apply_rescaleTeichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.apply_rescaleTeichmuller]
    have hψ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.isOpenUnitBallPoint_rescale r ε ψ hψ
    have hε' : ∀ i, (V.v (r i * ε i) : ℝ) < ρ i := fun i => by
      rw [map_mul, NNReal.coe_mul, hr' i]
      have h1 : (V.v (ε i) : ℝ) < 1 := by exact_mod_cast hψ.1 i
      have h2 := (hρ i).1
      nlinarith
    obtain ⟨hΛ'', ⟨τ'', hL''⟩, hd'', hin''⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.ballPoint_comp_isChartLift V M D P j hP J hG ρ _ _ hψ' hε'
    obtain ⟨Q'', hQ''⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsUntiltPointOfChartLift_of_untiltFieldIsValued V Λ K kb Kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) hAC D _ τ'' hΛ'' hL'' hd''
    have hcQ := hconst Q'' _ hQ'' hin''
    have hRQ : ∀ x ∈ D.R, x ∈ Q''.R := by
      obtain ⟨hR'', -⟩ := hQ''; exact fun x hx => hR'' ⟨x, hx⟩
    have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_le_pow_of_mem_integralClosure Q'' D.R hRQ (fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift_le V D Q'' _ hQ'' ⟨x, hx⟩) T hT hc0
      (fun f hf => by rw [← hcQ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem T Q''.seminorm hf) d h hh hi
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift V D Q'' _ hQ'' ⟨h, hh⟩ s hs, ← har] at hb
    exact_mod_cast hb
  obtain ⟨H, K', hGH⟩ := Ideal.mem_span_pair.1 hW
  have hdc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries.constantCoeffAlgHom D.n Φr) := by rw [hΦr']; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries.isDistinguished_apply_distinguishedPowerSeries V _ _ hπ _
  have e1 : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries.constantCoeffAlgHom D.n (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r (J x)) = j x := fun x => by
    show MvPowerSeries.constantCoeff _ = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.constantCoeff_rescaleTeichmuller, hG.1 x]
  have hPv : P.seminorm h = ((V.v a * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries.constantCoeffAlgHom D.n Φr) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries.constantCoeffAlgHom D.n H) : ℝ≥0) : ℝ) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift V D P j hP ⟨h, hh⟩ s hs, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.untiltNorm_eq_valuation_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries.constantCoeffAlgHom D.n) hdc hGH, hΦr, e1, e1]
  obtain ⟨b, ψb, hψb, hspan, hcong⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.exists_ballPoint_of_mem_polydisc V hAC D P j hP J hG ρ r hr' hρ Q j' hQ hin
  have hdb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (ψb Φr) := by rw [hΦr']; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries.isDistinguished_apply_distinguishedPowerSeries V _ _ hπ _
  have hdQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (D.C.equation p)) := by obtain ⟨-, -, -, hd, -⟩ := hQ; exact hd
  have hQv : Q.seminorm h = ((V.v a * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψb Φr) (ψb H) : ℝ≥0) : ℝ) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift V D Q j' hQ ⟨h, hh⟩ s hs, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.untiltNorm_eq_valuation_mul ψb hdb hGH]
    obtain ⟨-, -, -, -, -, -, hcg, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hdQ
    rw [hcg (j' s) (ψb (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r (J s))) (hcong s), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.untiltNorm_congr_span V hspan.symm]
  rw [hPv, hQv, ← har]
  have hapos : (0 : ℝ) < V.v a := har ▸ hpos
  push_cast
  rw [mul_lt_iff_lt_one_right hapos, mul_lt_iff_lt_one_right hapos, NNReal.coe_lt_one, NNReal.coe_lt_one,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.untiltNorm_lt_one_iff hdc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.untiltNorm_lt_one_iff hdb, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.valuation_constantCoeff_lt_one_iff_of_isOpenUnitBallPoint b ψb hψb hdb H]
  exact Iff.rfl
end

end

section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.reesPrimesConstantOnPolydisc_of_isLocalization_int (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc V Λ kb := by
  intro hAC K Kb _ _ _ _ _ _ D T ρ P j _ hT _ hP hρ hconst Q j' hQ hin
  have hcQ := hconst Q j' hQ hin
  refine ⟨fun d h hh hi hlt => ?_, fun d h hh hi hlt => ?_⟩
  · rw [hcQ]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.lt_untiltMaxNorm_pow_iff_of_mem_polydisc V M hAC D T ρ P j hT hP hρ hconst Q j' hQ hin d h hh hi).1 hlt
  · rw [hcQ] at hlt
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.lt_untiltMaxNorm_pow_iff_of_mem_polydisc V M hAC D T ρ P j hT hP hρ hconst Q j' hQ hin d h hh hi).2 hlt

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.ReesPrimesOverIntLocalization
