import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltMaxNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceNearTeichmuller
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt.apply_coord_ne_zero_of_mem_logCoords {n : ℕ} {S : Type u} [CommRing S] (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O)
    (ht : IsTiltPoint V C τ) (i : Fin n) (hi : i ∈ C.xs) : τ (C.coord i) ≠ 0 := by
  intro h0
  apply ht.1
  unfold boundaryMonomialAt
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt.untiltNorm_logFactor_pos {n : ℕ} {S : Type u} [CommRing S] (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O)
    (jτ : S →+* WittVector p O) (hj : IsTeichmullerLift C τ jτ) (ht : IsTiltPoint V C τ) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (i : Fin n) :
    0 < untiltNorm V ξ (jτ (C.logFactor i)) := by
  obtain ⟨hT, -, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
  split_ifs with hi
  · rw [hj.2 i, hT]
    exact pos_iff_ne_zero.2 (fun h0 => apply_coord_ne_zero_of_mem_logCoords V C τ ht i hi (V.eq_zero _ h0))
  · rw [map_one, hunit 1 isUnit_one]; exact one_pos

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field kb]
  [CharP kb p] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt.untiltReesCondition_teichmullerPartner_and_symm (V : PerfectCompleteValuation p O) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) (hReesPrimesConstantOnPolydisc : ReesPrimesConstantOnPolydisc V Λ kb hB)
    (hAC : MonicPolynomialsHaveRoots V) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb) (hch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R) (hMP : D.IsMatchedWithPolyCondition V t T Tb)
    (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hP : D.IsChartLift V P j) (Pτ : UntiltPoint V Λ K t)
    (jτ : D.S →+* WittVector p O)
    (hPτ : D.IsChartLift V Pτ jτ) (τ : D.S →+* O) (hjτ : IsTeichmullerLift D.C τ jτ) (htp : IsTiltPoint V D.C τ)
    (hc : Corresponds V D.C j τ) : UntiltReesCondition D.R T Pτ P ∧ UntiltReesCondition D.R T P Pτ := by
  obtain ⟨hTR, -, hTne, -, -, -, -, r₀, γ, I, hrI, hαγ, -, hpolyU, -⟩ := hMP
  obtain ⟨-, ⟨τ₀, hL⟩, hD, -, -⟩ := id hP
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hDτ : IsDistinguished V (jτ (D.C.definingEquation p)) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V D.n D.S D.C τ jτ htp hjτ).2
  obtain ⟨hsc, hdv⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.correspondenceIffNearTeichmullerLift_of_untiltNormIsValuation V D.n D.S hN hAC D.C j jτ τ₀ τ hL hD htp hjτ).1 hc
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance at hdv
  set g : ℝ≥0 := V.v (∏ l, τ (D.C.coord l) ^ γ l) with hg
  have hgu : untiltNorm V (jτ (D.C.definingEquation p)) (jτ (∏ l, D.C.coord l ^ γ l)) = g := by
    have : jτ (∏ l, D.C.coord l ^ γ l) = WittVector.teichmuller p (∏ l, τ (D.C.coord l) ^ γ l) := by
      simp only [map_prod, map_pow, hjτ.2]
    rw [this, (hN _ hDτ).1]
  have hw : V.v (boundaryMonomialAt D.C τ) = g ^ r₀ := by
    rw [hg, ← map_pow, ← Finset.prod_pow]
    unfold boundaryMonomialAt
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hαγ l, pow_mul']
  have hw0 : 0 < V.v (boundaryMonomialAt D.C τ) := pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0))
  have hw1 : V.v (boundaryMonomialAt D.C τ) < 1 := htp.2
  have hg0 : 0 < g := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [hw, h, zero_pow (by omega)] at hw0
    exact lt_irrefl 0 hw0
  have hg1 : g < 1 := by
    by_contra hge
    push Not at hge
    rw [hw] at hw1
    exact absurd (one_le_pow₀ hge : 1 ≤ g ^ r₀) (not_le.2 hw1)
  let ρ : Fin D.n → ℝ := fun i => if i ∈ I then (untiltNorm V (jτ (D.C.definingEquation p)) (jτ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1
  have hwρ : ∀ i, (V.v (boundaryMonomialAt D.C τ) : ℝ) < ρ i := by
    intro i
    simp only [ρ]
    split_ifs with hi
    · rw [hgu, hw]
      have h3 : 3 ≤ r₀ := by have := Finset.card_pos.2 ⟨i, hi⟩; omega
      exact_mod_cast pow_lt_self_of_lt_one₀ hg0 hg1 (by omega)
    · exact_mod_cast hw1
  have hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1 := by
    intro i
    simp only [ρ]
    split_ifs
    · rw [hgu]; exact ⟨by exact_mod_cast hg0, by exact_mod_cast hg1.le⟩
    · exact ⟨one_pos, le_rfl⟩
  have hin : InOpenPolydiscUntilt (V := V) D.C jτ j ρ := by
    refine ⟨hsc, fun i => ?_⟩
    have hb := untiltNorm_logFactor_pos V D.C τ jτ hjτ htp hD i
    have hle : untiltNorm V (j (D.C.definingEquation p)) (j (D.C.coord i) - jτ (D.C.coord i)) /
        untiltNorm V (j (D.C.definingEquation p)) (jτ (D.C.logFactor i)) ≤ V.v (boundaryMonomialAt D.C τ) :=
      le_trans (Finset.le_sup (f := fun i => untiltNorm V (j (D.C.definingEquation p)) (j (D.C.coord i) - jτ (D.C.coord i)) /
        untiltNorm V (j (D.C.definingEquation p)) (jτ (D.C.logFactor i))) (Finset.mem_univ i)) hdv
    rw [div_le_iff₀ hb] at hle
    calc (untiltNorm V (j (D.C.definingEquation p)) (j (D.C.coord i) - jτ (D.C.coord i)) : ℝ)
        ≤ (V.v (boundaryMonomialAt D.C τ) : ℝ) * untiltNorm V (j (D.C.definingEquation p)) (jτ (D.C.logFactor i)) := by exact_mod_cast hle
      _ < ρ i * untiltNorm V (j (D.C.definingEquation p)) (jτ (D.C.logFactor i)) :=
          mul_lt_mul_of_pos_right (hwρ i) (by exact_mod_cast hb)
  exact hReesPrimesConstantOnPolydisc hAC K Kb D T ρ Pτ jτ hch hTR hTne hPτ hρ
    (fun Q j' hQ hQin => hpolyU Pτ Q jτ j' hPτ hQ hQin) P j hP hin

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt
