import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltPointOfEval
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltReesPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltMaxNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem tiltMaxNorm_le_one (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb)
    (τ : D.S →+* O) (hτ : D.IsChartForm V τP τ) (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm τP Tb ≤ 1 := by
  obtain ⟨w, hwv, -, hle1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.exists_localSeminorm_of_isChartForm V D τP τ hτ
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm
  exact Real.iSup_le (fun f => Real.iSup_le (fun hf => by rw [← hwv]; exact hle1 f (hTb f hf)) zero_le_one)
    zero_le_one

theorem v_sub_lt_tiltMaxNorm_pow_of_inOpenPolydiscTilt (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) (ρ : Fin D.n → ℝ) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartForm V τP τ) (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1)
    (hconst : ∀ τQ τ', D.IsChartForm V τQ τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscTilt (V := V) D.C τ τ' ρ →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm τQ Tb = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm τP Tb)
    (τ' : D.S →+* O) (hin : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscTilt (V := V) D.C τ τ' ρ) (d : ℕ) (h : Kb) (hR : h ∈ D.Rb)
    (hi : h ∈ idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb))
    (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ιb ⟨h, hR⟩) (hB : 0 < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm τP Tb ^ d) :
    (V.v (τ' s - τ s) : ℝ) < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm τP Tb ^ d := by
  obtain ⟨_, htp, -⟩ := id hτ
  obtain ⟨j, hj, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift (p := p) (O := O) D.n D.S D.C τ
  obtain ⟨J, hG⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) D.n D.S D.C j).1
  have hr : ∀ i, ∃ r : O, (V.v r : ℝ) = ρ i := fun i => by
    obtain ⟨r, hr⟩ := V.exists_val (Real.toNNReal (ρ i)) (Real.toNNReal_pos.2 (hρ i).1)
      (Real.toNNReal_le_one.2 (hρ i).2)
    exact ⟨r, by rw [hr, Real.coe_toNNReal _ (hρ i).1.le]⟩
  choose r hr using hr
  have hB1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm τP Tb ^ d ≤ 1 :=
    pow_le_one₀ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg Tb _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.seminorm_nonneg V τP))
      (tiltMaxNorm_le_one V D τP τ hτ Tb hTb)
  obtain ⟨a, ha⟩ := V.exists_val (Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm τP Tb ^ d)) (Real.toNNReal_pos.2 hB)
    (Real.toNNReal_le_one.2 hB1)
  have ha' : (V.v a : ℝ) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm τP Tb ^ d := by rw [ha, Real.coe_toNNReal _ hB.le]
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, map_zero] at ha'; simp at ha'; linarith
  have hbd : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ →
      V.v (WittVector.constantCoeff (ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r (J s)))) ≤ V.v a := by
    intro ε ψ hψ
    have hψ' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm.isOpenUnitBallPoint_comp_rescale r ε ψ hψ
    obtain ⟨τQ, hτQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfChartPoint V Λ K kb Kb D _ (isTiltPoint_tiltPointOfEval V hj hG hψ' htp)
    have hp := inOpenPolydiscTilt_tiltPointOfEval V hj hG htp ρ r hr hρ ε hψ.1 hψ'
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τQ _ hτQ ⟨h, hR⟩ s hs
    have h2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.seminorm_le_tiltMaxNorm_pow_of_mem_idealIntegralClosure V D τQ _ hτQ Tb hTb d h hR hi
    rw [hconst τQ _ hτQ hp, h1] at h2
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm.apply_rescaleByPolyradius]
    have : (V.v (tiltPointOfEval J (ψ.comp (MvPowerSeries.rescaleAlgHom fun i => WittVector.teichmuller p (r i))) s) : ℝ)
        ≤ V.v a := by
      rw [ha']; exact h2
    exact_mod_cast this
  obtain ⟨b, hb, hsig⟩ := exists_tiltPointOfEval_eq_of_inOpenPolydiscTilt V hj hG htp ρ r hr hρ τ' hin
  obtain ⟨ψ, hψ⟩ := ChartDistanceProperties.existsBallPoint V D.n b hb
  have hm := v_apply_sub_constantCoeff_lt_of_forall_le V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r (J s)) a ha0 hbd hψ
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm.constantCoeff_rescaleByPolyradius, hG.1 s, constantCoeff_apply_of_isTeichmullerLift hj, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm.apply_rescaleByPolyradius] at hm
  have e : WittVector.constantCoeff
      ((ψ.comp (MvPowerSeries.rescaleAlgHom fun i => WittVector.teichmuller p (r i))) (J s)) = τ' s := by
    rw [← hsig ψ hψ]; rfl
  rw [e] at hm
  rw [← ha']
  exact_mod_cast hm
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltChartPoints

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltChartPoints in
theorem tiltReesPrimesEqOfMaxNormConstOnPolydisc_of_frobeniusLiftBase (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : TiltReesPrimesEqOfMaxNormConstOnPolydisc V Λ kb hB := by
  intro _ K Kb _ _ _ _ _ _ D Tb ρ τP τ _ hTb _ hτ hρ hconst τQ τ' hτQ hin
  have hc0 : 0 ≤ tiltMaxNorm τP Tb := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg Tb _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.seminorm_nonneg V τP)
  have hQ := hconst τQ τ' hτQ hin
  have main : ∀ (d : ℕ) (h : Kb) (hR : h ∈ D.Rb),
      h ∈ idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb) →
      0 < tiltMaxNorm τP Tb ^ d → ∃ s : D.S, τP.seminorm h = (V.v (τ s) : ℝ) ∧ τQ.seminorm h = (V.v (τ' s) : ℝ) ∧
        (V.v (τ' s - τ s) : ℝ) < tiltMaxNorm τP Tb ^ d := by
    intro d h hR hi hB
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨h, hR⟩)
    exact ⟨s, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ hτ ⟨h, hR⟩ s hs,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τQ τ' hτQ ⟨h, hR⟩ s hs,
      v_sub_lt_tiltMaxNorm_pow_of_inOpenPolydiscTilt V D Tb hTb ρ τP τ hτ hρ hconst τ' hin d h hR hi s hs hB⟩
  refine ⟨fun d h hR hi hlt => ?_, fun d h hR hi hlt => ?_⟩
  · rw [hQ]
    rcases (pow_nonneg hc0 d).lt_or_eq with hB | hB
    · obtain ⟨s, hP, hQv, hk⟩ := main d h hR hi hB
      rw [hP] at hlt
      rw [hQv]
      have e : τ' s = τ s + (τ' s - τ s) := by ring
      have := Valuation.map_add V.v (τ s) (τ' s - τ s)
      rw [← e] at this
      have : (V.v (τ' s) : ℝ) ≤ max (V.v (τ s) : ℝ) (V.v (τ' s - τ s) : ℝ) := by exact_mod_cast this
      exact lt_of_le_of_lt this (max_lt hlt hk)
    · rw [← hB] at hlt; exact absurd hlt (not_lt.2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.seminorm_nonneg V τP h))
  · rw [hQ] at hlt
    rcases (pow_nonneg hc0 d).lt_or_eq with hB | hB
    · obtain ⟨s, hP, hQv, hk⟩ := main d h hR hi hB
      rw [hQv] at hlt
      rw [hP]
      have e : τ s = τ' s - (τ' s - τ s) := by ring
      have := Valuation.map_sub V.v (τ' s) (τ' s - τ s)
      rw [← e] at this
      have : (V.v (τ s) : ℝ) ≤ max (V.v (τ' s) : ℝ) (V.v (τ' s - τ s) : ℝ) := by exact_mod_cast this
      exact lt_of_le_of_lt this (max_lt hlt hk)
    · rw [← hB] at hlt; exact absurd hlt (not_lt.2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.seminorm_nonneg V τQ h))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
