import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolyradiusRescaling
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesConditionOnPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltNormTeichmullerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_apply_eq_v_mul_of_add_mul_eq {V : PerfectCompleteValuation p O} {n : ℕ}
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    {Φ G H K' : MvPowerSeries (Fin n) (WittVector p O)}
    {a : O} (hd : IsDistinguished V (ψ Φ))
    (hGH : H * algebraMap (WittVector p O) _ (WittVector.teichmuller p a) + K' * Φ = G) :
    untiltNorm V (ψ Φ) (ψ G) = V.v a * untiltNorm V (ψ Φ) (ψ H) := by
  obtain ⟨hT, hmul, -, -, -, -, hcg, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
  have e : ψ G - ψ H * WittVector.teichmuller p a = ψ K' * ψ Φ := by
    rw [← hGH, map_add, map_mul, map_mul, AlgHom.commutes]; simp
  rw [hcg (ψ G) (ψ H * WittVector.teichmuller p a)
      (by rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)),
    hmul, hT, mul_comm]

theorem v_constantCoeff_apply_lt_one_iff_of_isOpenUnitBallPoint {V : PerfectCompleteValuation p O} {n : ℕ} (b : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V b ψ) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (H : MvPowerSeries (Fin n) (WittVector p O)) :
    V.v (WittVector.constantCoeff (ψ H)) < 1 ↔
      V.v (WittVector.constantCoeff (MvPowerSeries.constantCoeff H)) < 1 := by
  apply v_constantCoeff_lt_one_iff_of_sub_lt_one
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ hψ H
  exact (untiltNorm_lt_one_iff hξ _).1 (lt_of_le_of_lt h1 (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one V hψ.1))

section
variable {K Kb : Type u} [Field K] [Field Kb]

theorem seminorm_lt_untiltMaxNorm_pow_iff_of_inOpenPolydisc (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Algebra Λ K] [Algebra kb Kb] {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) (hAC : MonicPolynomialsHaveRoots V)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (T : Finset K) (ρ : Fin D.n → ℝ) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (hT : ∀ f ∈ T, f ∈ D.R) (hP : D.IsChartLift V P j) (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1)
    (hconst : ∀ (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t) j', D.IsChartLift V Q j' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) D.C j j' ρ →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.untiltMaxNorm Q T = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.untiltMaxNorm P T)
    (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t) (j' : D.S →+* WittVector p O) (hQ : D.IsChartLift V Q j')
    (hin : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) D.C j j' ρ)
    (d : ℕ) (h : K) (hh : h ∈ D.R)
    (hi : h ∈ idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ d : Submodule D.R K) : Set K)) :
    P.seminorm h < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.untiltMaxNorm P T ^ d ↔ Q.seminorm h < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.untiltMaxNorm P T ^ d := by
  classical
  set c := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.untiltMaxNorm P T with hcdef
  have hc0 : 0 ≤ c := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg T P.seminorm (fun x => seminorm_nonneg P x)
  have hc1 : c ≤ 1 :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg T P.seminorm zero_le_one
      (fun f hf => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D P j hP ⟨f, hT f hf⟩)
  rcases (pow_nonneg hc0 d).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact ⟨fun h1 => absurd h1 (not_lt.2 (seminorm_nonneg P h)), fun h1 => absurd h1 (not_lt.2 (seminorm_nonneg Q h))⟩
  obtain ⟨a, ha⟩ := V.exists_val ⟨c ^ d, pow_nonneg hc0 d⟩ (by exact_mod_cast hpos)
    (by show c ^ d ≤ 1; exact pow_le_one₀ hc0 hc1)
  have har : (V.v a : ℝ) = c ^ d := by rw [ha]; rfl
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at har; push_cast at har; linarith
  obtain ⟨J, hG⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) D.n D.S D.C j).1
  have hL : ∃ τ₀, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V D.C j τ₀ := by obtain ⟨-, hL, -⟩ := hP; exact hL
  obtain ⟨τ₀, hL⟩ := hL
  obtain ⟨h0, hΦ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.formalExpansionEquationIsDistinguishedSeries V D.C j τ₀ J hL hG
  have hπ : V.v (∏ i, τ₀ i ^ D.C.α i) < 1 := hL.2.2
  choose r hr using fun i => V.exists_val ⟨ρ i, (hρ i).1.le⟩ (by exact_mod_cast (hρ i).1)
    (by exact_mod_cast (hρ i).2)
  have hr' : ∀ i, (V.v (r i) : ℝ) = ρ i := fun i => by rw [hr i]; rfl
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨h, hh⟩)
  set Φr := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r (J (D.C.definingEquation p)) with hΦr
  have hΦr' : Φr = distinguishedPowerSeries (∏ i, τ₀ i ^ D.C.α i) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r h0) := by rw [hΦr, hΦ, rescaleByPolyradius_distinguishedPowerSeries]
  have hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r (J s) ∈
      Ideal.span ({algebraMap (WittVector p O) _ (WittVector.teichmuller p a), Φr} :
        Set (MvPowerSeries (Fin D.n) (WittVector p O))) := by
    rw [hΦr']
    refine Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaUnitBall V D.n _ _ _ a hπ ha0 (fun ε ψ hψ => ?_)
    rw [← hΦr', hΦr, apply_rescaleByPolyradius, apply_rescaleByPolyradius]
    have hψ' := isOpenUnitBallPoint_comp_rescale r ε ψ hψ
    have hε' : ∀ i, (V.v (r i * ε i) : ℝ) < ρ i := fun i => by
      rw [map_mul, NNReal.coe_mul, hr' i]
      have h1 : (V.v (ε i) : ℝ) < 1 := by exact_mod_cast hψ.1 i
      have h2 := (hρ i).1
      nlinarith
    obtain ⟨⟨τ'', hL''⟩, hd'', hin''⟩ := exists_isLift_inOpenPolydiscUntilt_of_isOpenUnitBallPoint V D P j hP J hG ρ _ _ hψ' hε'
    obtain ⟨Q'', hQ''⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUntiltPointOfLiftOfBoundaryParameters_of_valuation V Λ K kb Kb hB (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC D _ τ''
      hL'' hd''
    have hcQ := hconst Q'' _ hQ'' hin''
    have hRQ : ∀ x ∈ D.R, x ∈ Q''.R := by
      obtain ⟨hR'', -⟩ := hQ''; exact fun x hx => hR'' ⟨x, hx⟩
    have hb := seminorm_le_pow_of_mem_idealIntegralClosure Q'' D.R hRQ (fun x hx => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D Q'' _ hQ'' ⟨x, hx⟩) T hT hc0
      (fun f hf => by rw [← hcQ]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem T Q''.seminorm hf) d h hh hi
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D Q'' _ hQ'' ⟨h, hh⟩ s hs, ← har] at hb
    exact_mod_cast hb
  obtain ⟨H, K', hGH⟩ := Ideal.mem_span_pair.1 hW
  have hdc : IsDistinguished V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.constantCoeffAlgHom D.n Φr) := by
    rw [hΦr']; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.isDistinguished_apply_distinguishedPowerSeries V _ _ hπ _
  have e1 : ∀ x, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.constantCoeffAlgHom D.n (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r (J x)) = j x := fun x => by
    show MvPowerSeries.constantCoeff _ = _
    rw [constantCoeff_rescaleByPolyradius, hG.1 x]
  have hPv : P.seminorm h = ((V.v a * untiltNorm V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.constantCoeffAlgHom D.n Φr)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.constantCoeffAlgHom D.n H) : ℝ≥0) : ℝ) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P j hP ⟨h, hh⟩ s hs, ← untiltNorm_apply_eq_v_mul_of_add_mul_eq (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.constantCoeffAlgHom D.n) hdc hGH,
      hΦr, e1, e1]
  obtain ⟨b, ψb, hψb, hspan, hcong⟩ := exists_isOpenUnitBallPoint_of_inOpenPolydiscUntilt V hAC D P j hP J hG ρ r hr' hρ Q j' hQ hin
  have hdb : IsDistinguished V (ψb Φr) := by rw [hΦr']; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.isDistinguished_apply_distinguishedPowerSeries V _ _ hπ _
  have hdQ : IsDistinguished V (j' (D.C.definingEquation p)) := by obtain ⟨-, -, hd, -⟩ := hQ; exact hd
  have hQv : Q.seminorm h = ((V.v a * untiltNorm V (ψb Φr) (ψb H) : ℝ≥0) : ℝ) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D Q j' hQ ⟨h, hh⟩ s hs, ← untiltNorm_apply_eq_v_mul_of_add_mul_eq ψb hdb hGH]
    obtain ⟨-, -, -, -, -, -, hcg, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hdQ
    rw [hcg (j' s) (ψb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r (J s))) (hcong s), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_congr_span V hspan.symm]
  rw [hPv, hQv, ← har]
  have hapos : (0 : ℝ) < V.v a := har ▸ hpos
  push_cast
  rw [mul_lt_iff_lt_one_right hapos, mul_lt_iff_lt_one_right hapos, NNReal.coe_lt_one, NNReal.coe_lt_one,
    untiltNorm_lt_one_iff hdc, untiltNorm_lt_one_iff hdb, v_constantCoeff_apply_lt_one_iff_of_isOpenUnitBallPoint b ψb hψb hdb H]
  exact Iff.rfl
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem reesPrimesConstantOnPolydisc_of_frobeniusLiftBase (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : ReesPrimesConstantOnPolydisc V Λ kb hB := by
  intro hAC K Kb _ _ _ _ _ _ D T ρ P j _ hT _ hP hρ hconst Q j' hQ hin
  have hcQ := hconst Q j' hQ hin
  refine ⟨fun d h hh hi hlt => ?_, fun d h hh hi hlt => ?_⟩
  · rw [hcQ]
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm.seminorm_lt_untiltMaxNorm_pow_iff_of_inOpenPolydisc V Λ kb hB hAC D T ρ P j hT hP hρ hconst Q j' hQ hin d h hh hi).1 hlt
  · rw [hcQ] at hlt
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm.seminorm_lt_untiltMaxNorm_pow_iff_of_inOpenPolydisc V Λ kb hB hAC D T ρ P j hT hP hρ hconst Q j' hQ hin d h hh hi).2 hlt

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
