import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.SeminormEstimates
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.SmallTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.TeichmullerRescaling
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.rescale_X {n : ℕ} (a : Fin n → WittVector p O) (i : Fin n) :
    MvPowerSeries.rescale a (MvPowerSeries.X i) = MvPowerSeries.C (a i) * MvPowerSeries.X i := by
  classical
  ext m
  rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h; rw [Finsupp.prod_single_index (by simp)]; simp
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.apply_rescaleTeichmuller {n : ℕ} (r : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (f : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r f) = (ψ.comp (MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i)))) f := by
  rw [AlgHom.comp_apply, MvPowerSeries.rescaleAlgHom_apply]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.isOpenUnitBallPoint_rescale {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {n : ℕ} (r ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V (fun i => r i * ε i)
      (ψ.comp (MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i)))) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) (hψ.1 i)
  · rw [AlgHom.comp_apply, MvPowerSeries.rescaleAlgHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.rescale_X, map_mul,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, hψ.2 i]
    exact (map_mul (WittVector.teichmuller p) (r i) (ε i)).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.rescaleTeichmuller_substitution {n : ℕ} (r : Fin n → O) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r h) := by
  have e : ∀ f, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r f =
      MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i)) f :=
    fun f => (MvPowerSeries.rescaleAlgHom_apply _ _).symm
  rw [e, e]; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.constantCoeff_rescaleTeichmuller {n : ℕ} (r : Fin n → O) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r f) = MvPowerSeries.constantCoeff f := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_rescale]
  simp
end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.powerSeriesLift_algebraMap (M : Submonoid ℤ) [IsLocalization M Λ] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (j : D.S →+* WittVector p O)
    (J : D.S →+* MvPowerSeries (Fin D.n) (WittVector p O)) (a : Λ) :
    J (D.algΛ a) = MvPowerSeries.C (j (D.algΛ a)) := by
  have := IsLocalization.ringHom_ext M (j := J.comp D.algΛ) (k := (MvPowerSeries.C).comp (j.comp D.algΛ))
    (RingHom.ext_int _ _)
  exact RingHom.congr_fun this a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.ballPoint_comp_isChartLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (M : Submonoid ℤ) [IsLocalization M Λ] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O) (hP : D.IsChartLiftOf V P j)
    (J : D.S →+* MvPowerSeries (Fin D.n) (WittVector p O))
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension D.C j J) (ρ : Fin D.n → ℝ) (ε : Fin D.n → O)
    (ψ : MvPowerSeries (Fin D.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) (hε : ∀ i, (V.v (ε i) : ℝ) < ρ i) :
    (∀ a : Λ, (ψ.toRingHom.comp J) (D.algΛ a) = algebraMap Λ (WittVector p O) a) ∧
    (∃ τ₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V D.C (ψ.toRingHom.comp J) τ₀) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((ψ.toRingHom.comp J) (D.C.equation p)) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) D.C j (ψ.toRingHom.comp J) ρ := by
  obtain ⟨-, hΛ, ⟨τ₀, hL⟩, -, -, -⟩ := hP
  have hL' := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.isPointLift_comp_powerSeriesExtension V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V) D.C j τ₀ J hG ψ hψ hL
  have hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((ψ.toRingHom.comp J) (D.C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V D.n D.S D.C _ τ₀ hL'
  refine ⟨fun a => ?_, ⟨τ₀, hL'⟩, hd', fun s => ?_, fun i => ?_⟩
  · show ψ (J (D.algΛ a)) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.powerSeriesLift_algebraMap M D j J a, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, hΛ a]
  · have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hd' hψ (J s)
    rw [hG.1 s] at h1
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.untiltNorm_lt_one_iff hd' _).1 (lt_of_le_of_lt h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one V hψ.1))
  · have e : (ψ.toRingHom.comp J) (D.C.coord i) - j (D.C.coord i) =
        j (D.C.logCoordOrOne i) * WittVector.teichmuller p (ε i) := by
      show ψ (J (D.C.coord i)) - _ = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.powerSeriesExtension_coord_eq D.C j J hG ψ hψ i]; ring
    obtain ⟨hT, hmul, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd'
    rw [e, hmul, hT]
    have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_pos_nu V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hd' D.C j τ₀ hL i
    push_cast
    rw [mul_comm (ρ i)]
    exact mul_lt_mul_of_pos_left (hε i) (by exact_mod_cast hpos)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.exists_ballPoint_of_mem_polydisc (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O) (hP : D.IsChartLiftOf V P j)
    (J : D.S →+* MvPowerSeries (Fin D.n) (WittVector p O))
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension D.C j J) (ρ : Fin D.n → ℝ) (r : Fin D.n → O) (hr : ∀ i, (V.v (r i) : ℝ) = ρ i)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1) (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j' : D.S →+* WittVector p O) (hQ : D.IsChartLiftOf V Q j')
    (hin : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) D.C j j' ρ) :
    ∃ (b : Fin D.n → O) (ψb : MvPowerSeries (Fin D.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V b ψb ∧
      Ideal.span {ψb (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r (J (D.C.equation p)))} = Ideal.span {j' (D.C.equation p)} ∧
      ∀ s, j' s - ψb (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r (J s)) ∈ Ideal.span {j' (D.C.equation p)} := by
  obtain ⟨-, -, ⟨τ₀, hL⟩, -, -, -⟩ := hP
  obtain ⟨-, -, ⟨τ₀', hL'⟩, hd', -, -⟩ := hQ
  obtain ⟨hsc, hrad⟩ := hin
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨hT, hmul, -, -, -, -, hcg, -⟩ := hN _ hd'
  have hdV : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V D.C j j' < 1 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
    rw [Finset.sup_lt_iff zero_lt_one]
    intro i _
    have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_pos_nu V hN hd' D.C j τ₀ hL i
    rw [div_lt_one hpos]
    have h1 := hrad i
    have h2 : ρ i * (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (D.C.equation p)) (j (D.C.logCoordOrOne i)) : ℝ) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (D.C.equation p)) (j (D.C.logCoordOrOne i)) : ℝ) :=
      mul_le_of_le_one_left (by positivity) (hρ i).2
    exact_mod_cast lt_of_lt_of_le h1 h2
  obtain ⟨ε, ψ, hψ, hspan, hcong⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne V D.n D.S hAC D.C j j' τ₀ τ₀' J hL hL' hG hsc hdV
  have hερ : ∀ i, (V.v (ε i) : ℝ) < ρ i := by
    intro i
    have h1 := hcong (D.C.coord i)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.powerSeriesExtension_coord_eq D.C j J hG ψ hψ i] at h1
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (D.C.equation p)) (j' (D.C.coord i) - j (D.C.coord i)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (D.C.equation p)) (j (D.C.logCoordOrOne i) * WittVector.teichmuller p (ε i)) :=
      hcg _ _ (by convert h1 using 1; ring)
    have h3 := hrad i
    rw [h2, hmul, hT] at h3
    have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_pos_nu V hN hd' D.C j τ₀ hL i
    push_cast at h3
    rw [mul_comm (ρ i)] at h3
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  have hb : ∀ i, ∃ b, ε i = r i * b ∧ V.v b < 1 := by
    intro i
    have hle : V.v (ε i) ≤ V.v (r i) := by
      have := (hερ i).le; rw [← hr i] at this; exact_mod_cast this
    obtain ⟨b, hb⟩ := V.dvd_of_le (ε i) (r i) hle
    refine ⟨b, hb, ?_⟩
    have hrpos : (0 : ℝ) < V.v (r i) := by rw [hr i]; exact (hρ i).1
    have h1 := hερ i
    rw [hb, map_mul, ← hr i] at h1
    push_cast at h1
    have : (V.v b : ℝ) < 1 := by
      by_contra hc; push Not at hc
      nlinarith
    exact_mod_cast this
  choose b hb using hb
  obtain ⟨ψb, hψb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint V D.n b (fun i => (hb i).2)
  have hε : ε = fun i => r i * b i := funext fun i => (hb i).1
  subst hε
  have heq : ψ = ψb.comp (MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointUnique V D.n _ ψ _ hψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.isOpenUnitBallPoint_rescale r b ψb hψb)
  refine ⟨b, ψb, hψb, ?_, fun s => ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.apply_rescaleTeichmuller, ← heq]; exact hspan
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.apply_rescaleTeichmuller, ← heq]; exact hcong s
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.TeichmullerRescaling
