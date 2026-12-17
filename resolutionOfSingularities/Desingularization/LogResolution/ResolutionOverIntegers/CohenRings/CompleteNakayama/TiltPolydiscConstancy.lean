import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TeichmullerLiftOfUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondencePreservesPolydiscs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem tiltPolydiscConstOfUntiltPolydiscConst_of_chartAxioms (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ)
    (hBΛ : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hPF : ValuativePointProperties Λ) : TiltPolydiscConstOfUntiltPolydiscConst V Λ kb hB := by
  intro hAC Kh Kb _ _ _ _ _ _ jj T O' Ob J Jb hM D hD r₀ γ I hI2 hα hUn τP τQ τ τ' w w' hτP hτQ hwP hwQ hwt hpoly
  obtain ⟨hOC, -, -, -, -, hH1⟩ := hM
  obtain ⟨P0, j, hP0, hcP, htP⟩ := TiltPolydiscConstOfUntiltPolydiscConst.exists_untiltPoint_isTeichmullerLift V hB D τP τ hτP
  obtain ⟨Q0, j', hQ0, hcQ, -⟩ := TiltPolydiscConstOfUntiltPolydiscConst.exists_untiltPoint_isTeichmullerLift V hB D τQ τ' hτQ
  obtain ⟨P, wP, hP, hPw, hwPt⟩ := TiltPolydiscConstOfUntiltPolydiscConst.exists_isChartLift_liesOver_boundaryTube V hBΛ hVa hId hPF T hD hP0
  obtain ⟨Q, wQ, hQ, hQw, hwQt⟩ := TiltPolydiscConstOfUntiltPolydiscConst.exists_isChartLift_liesOver_boundaryTube V hBΛ hVa hId hPF T hD hQ0
  have hDj : IsDistinguished V (j (D.C.definingEquation p)) := hP.2.2.1
  have hrad : (fun i => if i ∈ I then (untiltNorm V (j (D.C.definingEquation p)) (j (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) =
      (fun i => if i ∈ I then (V.v (τ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) := by
    funext i
    split_ifs
    · have e : j (∏ l, D.C.coord l ^ γ l) = WittVector.teichmuller p (τ (∏ l, D.C.coord l ^ γ l)) := by
        simp only [map_prod, map_pow, htP.2]
      rw [e, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hDj).1]
    · rfl
  have htilt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V D.C τ := hτP.2.1
  have hxal : boundaryMonomialAt D.C τ = (τ (∏ l, D.C.coord l ^ γ l)) ^ r₀ := by
    simp only [boundaryMonomialAt, map_prod, map_pow]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hα i, ← pow_mul, mul_comm]
  have hv0 : 0 < V.v (boundaryMonomialAt D.C τ) := pos_iff_ne_zero.2 fun h0 => htilt.1 (V.eq_zero _ h0)
  have hv1 : V.v (boundaryMonomialAt D.C τ) < 1 := htilt.2
  have hρ : ∀ i, (V.v (boundaryMonomialAt D.C τ) : ℝ) < (if i ∈ I then (V.v (τ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) ∧
      (if i ∈ I then (V.v (τ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) ≤ 1 := by
    intro i
    split_ifs with hi
    · have hr : 1 < r₀ := by have := Finset.card_pos.2 ⟨i, hi⟩; omega
      rw [hxal, map_pow] at hv0 hv1 ⊢
      have hc1 : V.v (τ (∏ l, D.C.coord l ^ γ l)) < 1 := by
        by_contra h
        replace h := not_lt.1 h
        exact absurd (one_le_pow₀ h : 1 ≤ V.v (τ (∏ l, D.C.coord l ^ γ l)) ^ r₀) (not_le.2 hv1)
      have hc0 : 0 < V.v (τ (∏ l, D.C.coord l ^ γ l)) := by
        refine pos_iff_ne_zero.2 fun h => ?_
        rw [h, zero_pow (by omega)] at hv0; exact absurd hv0 (lt_irrefl _)
      exact ⟨by exact_mod_cast pow_lt_self_of_lt_one₀ hc0 hc1 hr, by exact_mod_cast V.le_one _⟩
    · exact ⟨by exact_mod_cast hv1, le_rfl⟩
  obtain ⟨τ₀, hL⟩ := hP.2.1
  obtain ⟨τ₀', hL'⟩ := hQ.2.1
  have hU2 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.correspondencePreservesPolydiscs_of_untiltNormIsValuation V D.n D.S (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC D.C j j' τ₀ τ₀' τ τ'
    (fun i => if i ∈ I then (V.v (τ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) hL hL' hP.2.2.1 hQ.2.2.1 hcP hcQ
    (fun i => (hρ i).1) (fun i => (hρ i).2)).2 hpoly
  rw [← hrad] at hU2
  obtain ⟨hwX, hπ, R, ⟨hRs, hRb⟩, hc⟩ := hwPt
  obtain ⟨-, -, Rb, ⟨hRbO, -⟩, hcb⟩ := hwt
  have hCP : T.Corresponds P τP := ⟨D, hD, j, τ, hP, hτP, hcP⟩
  have hRO : R ∈ O' := (hOC.2.2 P τP R Rb hCP ⟨(T.chR D hD).2.1 hRs, wP, hPw, hc⟩
    ⟨hOC.2.1.1 hRbO, w, hwP, hcb⟩).2 hRbO
  have hwPO : wP ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' := ⟨hwX, hπ, R, ⟨hRO, hRb⟩, hc⟩
  obtain ⟨hwQX, hπQ, -⟩ := hwQt
  have hcQR : wQ.IsCentredAt R := TiltPolydiscConstOfUntiltPolydiscConst.isCentredAt_of_lt_one_iff (hBΛ.spec_iff.1 hRs).2 hc
    (fun x hx => by rw [hQw.1]; exact hQ.1 ⟨x, hx⟩)
    (fun a ha => by rw [hQw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D Q j' hQ ⟨a, ha⟩)
    (fun a ha => by rw [hPw.2, hQw.2]; exact TiltPolydiscConstOfUntiltPolydiscConst.seminorm_lt_one_iff_of_isNear V D hP hQ hU2.1 ⟨a, ha⟩)
  have hwQO : wQ ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' := ⟨hwQX, hπQ, R, ⟨hRO, hRb⟩, hcQR⟩
  have hCQ : T.Corresponds Q τQ := ⟨D, hD, j', τ', hQ, hτQ, hcQ⟩
  rw [← hH1 Q τQ wQ w' hCQ hQw hwQ hwQO, hUn P Q j j' wP wQ hP hQ hPw hQw hwPO hU2,
    hH1 P τP wP w hCP hPw hwP hwPO]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
