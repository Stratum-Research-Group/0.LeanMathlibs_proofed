import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedToChartExpansionData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation

universe u

theorem moveOfChartSimilarityUnderPointHyp (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : MoveOfChartSimilarityUnderPointHyp Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hs r' R D P' Q'' jP' jQ τP' τQ β jβ hP' hQ hChartLiftP hLQ hβ
    hmv hdist hSim
  obtain ⟨hN, hAC, hStd, -, -, hCy⟩ := hs
  have hM := hStd.2.2.2
  have hLB' := MoveBallIsometry.isLift_comp_logLift Vp D.B.L hChartLiftP.2.1
  have hLBQ := MoveBallIsometry.isLift_comp_logLift Vp D.B.L hLQ.2.1
  have hπPB := v_monomial_logLift_eq Vp D.B.L hChartLiftP.2.1
  have hπQB := v_monomial_logLift_eq Vp D.B.L hLQ.2.1
  obtain ⟨hLβ, hdβ⟩ := isLift_and_chartDistance_of_isMoveLift Vp D.cB.C N hN hLBQ hmv hdist
  have hπ1 : Vp.v (∏ i, τQ i ^ D.c.C.α i) < 1 := hLQ.2.1.2.2
  have hπ0 : 0 < Vp.v (∏ i, τQ i ^ D.c.C.α i) :=
    pos_iff_ne_zero.2 fun h => hLQ.2.1.2.1 (Vp.eq_zero _ h)
  have hsupβ : Finset.univ.sup (fun i => Vp.v (β i)) < 1 :=
    (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hβ i
  have hpowN : Vp.v (∏ i, τQ i ^ D.c.C.α i) ^ N ≤ 1 := pow_le_one₀ zero_le hπ1.le
  have d1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.cB.C (jQ.comp D.B.L.Φ) jβ < Vp.v (∏ i, τQ i ^ D.c.C.α i) ^ N := by
    rw [hdβ, hπQB]; exact mul_lt_of_lt_one_right (pow_pos hπ0 N) hsupβ
  have d1' := d1.trans_le hpowN
  have hDU := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric Vp D.cB.n D.cB.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap D.cB.n D.cB.S) hAC D.cB.C
  have step1 := (hDU _ _ _ _ _ _ hLBQ hLβ hLβ hmv.1 hmv.1 d1' d1').1
  have d2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.cB.C jβ (jP'.comp D.B.L.Φ) < Vp.v (∏ i, τQ i ^ D.c.C.α i) ^ N := by
    refine lt_of_le_of_lt hSim.2.1 ?_
    rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hπ0 N) hπ1
  have d2' := d2.trans_le hpowN
  have step2 := (hDU _ _ _ _ _ _ hLβ hLB' hLBQ hSim.1 (ClosedMoveSupremum.isNear_symm_of_isLift hLBQ hLβ hmv.1) d2'
    (by rw [step1]; exact d1')).2
  have hdPQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.cB.C (jP'.comp D.B.L.Φ) (jQ.comp D.B.L.Φ) < Vp.v (∏ i, τQ i ^ D.c.C.α i) ^ N :=
    lt_of_le_of_lt step2 (max_lt d2 (by rw [step1]; exact d1))
  have hπeq : Vp.v (∏ i, τP' i ^ D.c.C.α i) = Vp.v (∏ i, τQ i ^ D.c.C.α i) := by
    have := v_monomial_eq_of_chartDistance_lt_one Vp D.cB.C hLβ hLB' d2'
    rwa [hπPB, hπQB] at this
  have hU := v_monomial_le_untiltIdealNorm hCy X'.F hM D.c hChartLiftP
  rw [hπeq] at hU
  have hrad : Vp.v (∏ i, τQ i ^ D.c.C.α i) ^ N ≤
      Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P' ^ N) := by
    rw [Real.le_toNNReal_iff_coe_le (pow_nonneg ((NNReal.coe_nonneg _).trans hU) N), NNReal.coe_pow]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) hU N
  have hball : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom Λ K K') P' Q''
      (Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P' ^ N)) true := by
    refine ⟨D.cB, jP'.comp D.B.L.Φ, jQ.comp D.B.L.Φ, _, _, isChartLift_base_of_isLift D.c D.cB D.B.L.Φ D.hΦ hChartLiftP hLB',
      isChartLift_base_of_isLift D.c D.cB D.B.L.Φ D.hΦ hLQ hLBQ,
      ClosedMoveSupremum.isNear_trans (ClosedMoveSupremum.isNear_symm_of_isLift hLβ hLB' hSim.1) (ClosedMoveSupremum.isNear_symm_of_isLift hLBQ hLβ hmv.1), ?_⟩
    rw [if_pos rfl]
    exact lt_of_lt_of_le hdPQ hrad
  have htilt : ∀ a, ∃ (vb c : O), IsTiltAt P' (X'.v a) vb ∧ IsTiltAt Q'' (X'.v a) (vb * c) ∧
      (if true then Vp.v (c - 1) < 1 else Vp.v c = 1) := by
    intro a
    obtain ⟨W1, hW1, e1⟩ := exists_isUnit_var_eq_teichmuller_mul Vp D.mono hLQ.2.1 a
    obtain ⟨W2, hW2, e2⟩ := exists_isUnit_var_eq_teichmuller_mul Vp D.mono hChartLiftP.2.1 a
    have hq : Vp.v (∏ i, τQ i ^ D.B.av a i) ≠ 0 := by
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      rw [map_pow]
      by_cases hi : i ∈ D.c.C.xs
      · refine pow_ne_zero _ fun h => hLQ.2.1.2.1 (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
        rw [Vp.eq_zero _ h]; exact zero_pow (by have := D.c.C.α_pos i hi; omega)
      · rw [D.mono a i hi, pow_zero]; exact one_ne_zero
    have hξ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ D.cB.C _ _ hLB'
    have hs := hSim.2.2 a
    simp only [RingHom.comp_apply] at hs hξ
    rw [e1, e2] at hs
    obtain ⟨vb, c, h1, h2, h3⟩ := exists_tilt_pair_of_untiltNorm_sub_le Vp hAC hξ P'.dist Q''.dist hq hW1 hW2 hπ1 hs
    refine ⟨vb, c, ?_, ?_, by rw [if_pos rfl]; exact h3⟩
    · obtain ⟨a', ev, hι⟩ := D.hv a
      obtain ⟨h, he⟩ := hChartLiftP.2.2 a' (D.B.v a) hι.symm
      have hx : X'.v a ∈ P'.R := by rw [← ev]; exact h
      refine ⟨hx, ?_⟩
      rw [show P'.η ⟨X'.v a, hx⟩ = P'.η ⟨_, h⟩ from congrArg P'.η (Subtype.ext ev.symm), ← he, e2]
      exact congrArg _ (Ideal.Quotient.eq.2 h1)
    · obtain ⟨a', ev, hι⟩ := D.hv a
      obtain ⟨h, he⟩ := hLQ.2.2 a' (D.B.v a) hι.symm
      have hx : X'.v a ∈ Q''.R := by rw [← ev]; exact h
      refine ⟨hx, ?_⟩
      rw [show Q''.η ⟨X'.v a, hx⟩ = Q''.η ⟨_, h⟩ from congrArg Q''.η (Subtype.ext ev.symm), ← he, e1]
      exact congrArg _ (Ideal.Quotient.eq.2 h2)
  exact ⟨mem_untiltTube_space_of_mem_untiltTube X'.F hM hP', mem_untiltTube_space_of_mem_untiltTube X'.F hM hQ, hball, htilt⟩

theorem moveOfGradedChartSimilarityUnderPointHyp (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : MoveOfGradedChartSimilarityUnderPointHyp Λ p κ red s t φ :=
  fun hW K K' _ _ _ _ _ _ _ _ F₀ N _ X' V O _ _ _ Vp hs r' R D => moveOfChartSimilarityUnderPointHyp Λ p κ red s t φ hW K K' F₀ N X' V O Vp hs r' R D.toWeakerDatum

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
