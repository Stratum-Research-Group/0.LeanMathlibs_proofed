import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.DistinguishedPowerSeriesSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.DistinguishedPowerSeriesSpanSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftOfQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftOfQuotientSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.BallRescaling
section
open MvPowerSeries NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.rescale_X_eq_C_mul_X {n : ℕ} (a : Fin n → WittVector p O) (i : Fin n) :
    MvPowerSeries.rescale a (MvPowerSeries.X i) = MvPowerSeries.C (a i) * MvPowerSeries.X i := by
  classical
  ext m
  rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h; rw [Finsupp.prod_single_index (by simp)]; simp
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.apply_rescaleTeichmuller {n : ℕ} (r : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (f : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r f) = (ψ.comp (MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i)))) f := by
  rw [AlgHom.comp_apply, MvPowerSeries.rescaleAlgHom_apply]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.isOpenUnitBallPoint_comp_rescaleAlgHom {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {n : ℕ} (r ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V (fun i => r i * ε i)
      (ψ.comp (MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i)))) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) (hψ.1 i)
  · rw [AlgHom.comp_apply, MvPowerSeries.rescaleAlgHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.rescale_X_eq_C_mul_X, map_mul,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, hψ.2 i]
    exact (map_mul (WittVector.teichmuller p) (r i) (ε i)).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.rescaleTeichmuller_one {n : ℕ} (f : MvPowerSeries (Fin n) (WittVector p O)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller (n := n) (1 : O) f = f := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller
  rw [show (fun _ : Fin n => WittVector.teichmuller p (1 : O)) = 1 from funext fun _ => map_one _,
    MvPowerSeries.rescale_one]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.constantCoeff_mem_span_singleton {n : ℕ} {P x : MvPowerSeries (Fin n) (WittVector p O)} (hx : x ∈ Ideal.span {P}) :
    constantCoeff x ∈ Ideal.span {constantCoeff P} := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  exact Ideal.mem_span_singleton'.2 ⟨constantCoeff k, (map_mul _ _ _).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_ball_bound (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (T : Finset S)
    (j : S →+* WittVector p O) (τ : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J)
    (r : Fin n → ℝ) (ρ : Fin n → O) (hρ0 : ∀ i, ρ i ≠ 0) (hr : ∀ i, (V.v (ρ i) : ℝ) = r i)
    (h5 : ∀ (j'' : S →+* WittVector p O) (τ'' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j'' τ'' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j'' (C.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) C j j'' r →
      (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j'' (C.equation p)) (j'' f) : ℝ)) = ⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j f) : ℝ))
    (s0 : ℝ≥0) (hs0 : (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j f) : ℝ)) = s0)
    (a : S) (m : ℕ) (ha : ∀ (j'' : S →+* WittVector p O) (τ'' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j'' τ'' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j'' (C.equation p)) →
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j'' (C.equation p)) (j'' a) : ℝ) ≤ (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j'' (C.equation p)) (j'' f) : ℝ)) ^ m)
    (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (J (C.equation p)))) (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (J a))) ≤ s0 ^ m := by
  have hψ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.isOpenUnitBallPoint_comp_rescaleAlgHom ρ ε ψ hψ
  have hε : ∀ i, (V.v (ρ i * ε i) : ℝ) < r i := by
    intro i
    rw [← hr i, map_mul]; push_cast
    have hpos : (0 : ℝ) < V.v (ρ i) := by
      exact_mod_cast pos_iff_ne_zero.2 (fun h0 => hρ0 i (V.eq_zero _ h0))
    have h1 : (V.v (ε i) : ℝ) < 1 := by exact_mod_cast hψ.1 i
    calc (V.v (ρ i) : ℝ) * V.v (ε i) < V.v (ρ i) * 1 := mul_lt_mul_of_pos_left h1 hpos
      _ = _ := mul_one _
  obtain ⟨hLQ, hDQ, hin⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.isPointLift_comp_and_memUntiltPolydisc V C j τ hL J hG r _ _ hψ' hε
  have e1 := h5 _ τ hLQ hDQ hin
  have e2 := ha _ τ hLQ hDQ
  rw [e1, hs0] at e2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.apply_rescaleTeichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.apply_rescaleTeichmuller]
  exact_mod_cast e2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_sub_teichmuller_pow_mul_mem_span_of_untiltNorm_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (π₀ c : O) (h F : MvPowerSeries (Fin n) (WittVector p O))
    (ρ : Fin n → O) (m : ℕ)
    (hπ : V.v π₀ < 1) (hc : c ≠ 0)
    (hb : ∀ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h))) (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ F)) ≤ V.v c ^ m) :
    ∃ q, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ F - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p c) ^ m * q ∈
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  have hcm : c ^ m ≠ 0 := pow_ne_zero m hc
  have hW := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaOpenBall V n π₀ 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ F) (c ^ m) hπ hcm
    one_ne_zero (fun ε ψ hψ _ => by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries, map_pow]; exact hb ε ψ hψ)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.rescaleTeichmuller_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.rescaleTeichmuller_one, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries] at hW
  obtain ⟨α, β, e⟩ := Ideal.mem_span_pair.1 hW
  refine ⟨α, ?_⟩
  have e' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ F - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p c) ^ m * α = β * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) := by
    rw [← e, map_pow, map_pow]; ring
  rw [e']; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.isUnit_quotient_mk_of_untiltNorm_eq_pow (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (π₀ c : O) (h F q : MvPowerSeries (Fin n) (WittVector p O))
    (ρ : Fin n → O) (m : ℕ)
    (hπ : V.v π₀ < 1) (hc : c ≠ 0)
    (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ F - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p c) ^ m * q ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)})
    (hn : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (constantCoeff F) = V.v c ^ m) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) q) := by
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_distinguishedPowerSeries]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V _ _ hπ
  obtain ⟨hT, hmul, -, -, -, -, hcg, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.constantCoeff_mem_span_singleton hq
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_rescaleTeichmuller] at h1
  rw [map_sub, map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_rescaleTeichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap] at h1
  have h2 := hcg _ _ h1
  rw [hn, hmul, ← map_pow (WittVector.teichmuller p) c m, hT, map_pow] at h2
  have hne : V.v c ^ m ≠ 0 := pow_ne_zero m (fun h0 => hc (V.eq_zero _ h0))
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (constantCoeff q) = 1 :=
    ((mul_eq_left₀ hne).1 h2.symm)
  obtain ⟨w, k, hw, hqk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal V n π₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ h) q hπ
    (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_rescaleTeichmuller]; exact hu)
  have : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) q = Ideal.Quotient.mk _ w := by
    rw [Ideal.Quotient.eq, hqk, add_sub_cancel_left, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [this]; exact hw.map _

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.BallRescaling
