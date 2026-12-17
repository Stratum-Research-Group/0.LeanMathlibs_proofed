import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CompletionTiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BallPointNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.NormalizedBlowupChartPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem rescale_X {n : ℕ} (a : Fin n → WittVector p O) (i : Fin n) :
    MvPowerSeries.rescale a (MvPowerSeries.X i) = MvPowerSeries.C (a i) * MvPowerSeries.X i := by
  classical
  ext m
  rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h; rw [Finsupp.prod_single_index (by simp)]; simp
  · simp

theorem apply_rescaleByPolyradius {n : ℕ} (r : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (f : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r f) =
      (ψ.comp (MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i)))) f := by
  rw [AlgHom.comp_apply, MvPowerSeries.rescaleAlgHom_apply]; rfl

theorem isOpenUnitBallPoint_comp_rescale {V : PerfectCompleteValuation p O} {n : ℕ} (r ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) :
    IsOpenUnitBallPoint V (fun i => r i * ε i)
      (ψ.comp (MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i)))) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) (hψ.1 i)
  · rw [AlgHom.comp_apply, MvPowerSeries.rescaleAlgHom_apply, rescale_X, map_mul,
      Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, hψ.2 i]
    exact (map_mul (WittVector.teichmuller p) (r i) (ε i)).symm

theorem rescaleByPolyradius_distinguishedPowerSeries {n : ℕ} (r : Fin n → O) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r (distinguishedPowerSeries π₀ h) = distinguishedPowerSeries π₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r h) := by
  have e : ∀ f, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r f =
      MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i)) f :=
    fun f => (MvPowerSeries.rescaleAlgHom_apply _ _).symm
  rw [e, e]; simp only [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]

theorem constantCoeff_rescaleByPolyradius {n : ℕ} (r : Fin n → O) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries.constantCoeff (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r f) = MvPowerSeries.constantCoeff f := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_rescale]
  simp
end

section
variable {n : ℕ} {S : Type u} [CommRing S]

theorem apply_coord_of_isFormalExpansionMap (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) {V : PerfectCompleteValuation p O}
    {ε : Fin n → O} (hψ : IsOpenUnitBallPoint V ε ψ) (i : Fin n) :
    ψ (J (C.coord i)) = j (C.coord i) + j (C.logFactor i) * WittVector.teichmuller p (ε i) := by
  rw [hG.2 i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hψ.2 i]; rfl

theorem untiltNorm_logFactor_pos (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O) (τ₀ : Fin n → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (i : Fin n) :
    0 < untiltNorm V ξ (j (C.logFactor i)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
  split_ifs with hi
  · obtain ⟨w, hw, he⟩ := hL.1 i hi
    rw [he, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_teichmuller_mul_of_isUnit hN hξ _ hw]
    have hne : τ₀ i ≠ 0 := by
      intro h0; apply hL.2.1
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega)
    exact pos_iff_ne_zero.2 (fun h => hne (V.eq_zero _ h))
  · rw [map_one, hunit 1 isUnit_one]; exact zero_lt_one
end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {m : ℕ} {t : Fin m → Λ}

theorem exists_isLift_inOpenPolydiscUntilt_of_isOpenUnitBallPoint (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hP : D.IsChartLift V P j)
    (J : D.S →+* MvPowerSeries (Fin D.n) (WittVector p O))
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap D.C j J) (ρ : Fin D.n → ℝ) (ε : Fin D.n → O)
    (ψ : MvPowerSeries (Fin D.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) (hε : ∀ i, (V.v (ε i) : ℝ) < ρ i) :
    (∃ τ₀, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V D.C (ψ.toRingHom.comp J) τ₀) ∧ IsDistinguished V ((ψ.toRingHom.comp J) (D.C.definingEquation p)) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) D.C j (ψ.toRingHom.comp J) ρ := by
  obtain ⟨-, ⟨τ₀, hL⟩, -, -, -⟩ := hP
  have hL' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V D.C (ψ.toRingHom.comp J) τ₀ :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V D.n D.S D.C j τ₀ J ε ψ hL hG hψ).1
  have hd' : IsDistinguished V ((ψ.toRingHom.comp J) (D.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V D.n D.S D.C _ τ₀ hL'
  refine ⟨⟨τ₀, hL'⟩, hd', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ballPointIsNear V D.n D.S D.C j J ε ψ hG hψ, fun i => ?_⟩
  have e : (ψ.toRingHom.comp J) (D.C.coord i) - j (D.C.coord i) =
      j (D.C.logFactor i) * WittVector.teichmuller p (ε i) := by
    show ψ (J (D.C.coord i)) - _ = _
    rw [apply_coord_of_isFormalExpansionMap D.C j J hG ψ hψ i]; ring
  obtain ⟨hT, hmul, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd'
  rw [e, hmul, hT]
  have hpos := untiltNorm_logFactor_pos V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hd' D.C j τ₀ hL i
  push_cast
  rw [mul_comm (ρ i)]
  exact mul_lt_mul_of_pos_left (hε i) (by exact_mod_cast hpos)

theorem exists_isOpenUnitBallPoint_of_inOpenPolydiscUntilt (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hP : D.IsChartLift V P j)
    (J : D.S →+* MvPowerSeries (Fin D.n) (WittVector p O))
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap D.C j J) (ρ : Fin D.n → ℝ) (r : Fin D.n → O) (hr : ∀ i, (V.v (r i) : ℝ) = ρ i)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t) (j' : D.S →+* WittVector p O)
    (hQ : D.IsChartLift V Q j')
    (hin : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) D.C j j' ρ) :
    ∃ (b : Fin D.n → O)
      (ψb : MvPowerSeries (Fin D.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O), IsOpenUnitBallPoint V b ψb ∧
      Ideal.span {ψb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r (J (D.C.definingEquation p)))} = Ideal.span {j' (D.C.definingEquation p)} ∧
      ∀ s, j' s - ψb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r (J s)) ∈ Ideal.span {j' (D.C.definingEquation p)} := by
  obtain ⟨-, ⟨τ₀, hL⟩, -, -, -⟩ := hP
  obtain ⟨-, ⟨τ₀', hL'⟩, hd', -, -⟩ := hQ
  obtain ⟨hnear, hrad⟩ := hin
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨hT, hmul, -, -, -, -, hcg, -⟩ := hN _ hd'
  have hdV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V D.C j j' < 1 := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    rw [Finset.sup_lt_iff zero_lt_one]
    intro i _
    have hpos := untiltNorm_logFactor_pos V hN hd' D.C j τ₀ hL i
    rw [div_lt_one hpos]
    have h1 := hrad i
    have h2 : ρ i * (untiltNorm V (j' (D.C.definingEquation p)) (j (D.C.logFactor i)) : ℝ) ≤ (untiltNorm V (j' (D.C.definingEquation p)) (j (D.C.logFactor i)) : ℝ) :=
      mul_le_of_le_one_left (by positivity) (hρ i).2
    exact_mod_cast lt_of_lt_of_le h1 h2
  obtain ⟨ε, ψ, hψ, hspan, hcong⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointSurjective V D.n D.S hAC D.C j j' τ₀ τ₀' J hL hL' hG hnear hdV
  have hερ : ∀ i, (V.v (ε i) : ℝ) < ρ i := by
    intro i
    have h1 := hcong (D.C.coord i)
    rw [apply_coord_of_isFormalExpansionMap D.C j J hG ψ hψ i] at h1
    have h2 : untiltNorm V (j' (D.C.definingEquation p)) (j' (D.C.coord i) - j (D.C.coord i)) =
        untiltNorm V (j' (D.C.definingEquation p)) (j (D.C.logFactor i) * WittVector.teichmuller p (ε i)) :=
      hcg _ _ (by convert h1 using 1; ring)
    have h3 := hrad i
    rw [h2, hmul, hT] at h3
    have hpos := untiltNorm_logFactor_pos V hN hd' D.C j τ₀ hL i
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
  obtain ⟨ψb, hψb⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint V D.n b (fun i => (hb i).2)
  have hε : ε = fun i => r i * b i := funext fun i => (hb i).1
  subst hε
  have heq : ψ = ψb.comp (MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i))) :=
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointUnique V D.n _ ψ _ hψ (isOpenUnitBallPoint_comp_rescale r b ψb hψb)
  refine ⟨b, ψb, hψb, ?_, fun s => ?_⟩
  · rw [apply_rescaleByPolyradius, ← heq]; exact hspan
  · rw [apply_rescaleByPolyradius, ← heq]; exact hcong s
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm
