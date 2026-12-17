import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.MoveLiftBaseMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ValuationLiftHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.existsOpenMoveOfWittLift (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsOpenMoveOfWittLift Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hN hBase hAC hStd R D S₁ _ G₀ ξ hξ J β τ hβ hbv
    hFFn hτ P hP hChartLiftP ηQ hηB hηv
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hD := (hC ξ hξ).2.1
  have hM' := hStd.2.2.2
  obtain ⟨hmv, hLQl, hDψ, hdV⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.isMoveLift_comp_baseMap Vp G₀ hN J β τ hbv hChartLiftP.2.1
  have hBaseLift := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallIsometry.isLift_comp_logLift Vp D.B.L hChartLiftP.2.1
  have hLPB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.isChartLift_base_of_isLift D.c D.cB D.B.L.Φ D.hΦ hChartLiftP hBaseLift
  have hηA : ∀ a : D.cB.A, ∃ sB, Ideal.Quotient.mk _ sB = D.cB.fch.ι a ∧
      untiltFieldNorm Vp ξ (ηQ (algebraMap K K' (a : K))) = untiltNorm Vp ξ (J (G₀.ψ sB)) := fun a => by
    obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι a)
    exact ⟨sB, hsB, by rw [hηB a sB hsB, (hC ξ hξ).2.2.2.2.2.1, (hC ξ hξ).1]⟩
  have hΛ : ∀ c : Λ, algebraMap Λ K' c = algebraMap K K' ((algebraMap Λ D.cB.A c : D.cB.A) : K) := fun c =>
    IsScalarTower.algebraMap_apply Λ K K' c
  have hb : ∀ c : Λ, untiltFieldNorm Vp ξ (ηQ (algebraMap Λ K' c)) ≤ 1 := fun c => by
    obtain ⟨sB, -, e⟩ := hηA (algebraMap Λ D.cB.A c)
    rw [hΛ, e]; exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.1 _
  have hadm : ∀ i, untiltFieldNorm Vp ξ (ηQ (algebraMap Λ K' (t i))) < 1 := fun i => by
    obtain ⟨sB, hsB, e⟩ := hηA (algebraMap Λ D.cB.A (t i))
    rw [hΛ, e, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.norm_lt_one_iff_valuation_constantCoeff_lt_one hξ, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.norm_lt_one_iff_valuation_constantCoeff_lt_one hDψ]
    have h1 : untiltNorm Vp P.ξ (((J.comp G₀.ι₁).comp D.B.L.Φ) sB) < 1 := by
      have e1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.seminorm_eq_untiltNorm_lift hC hLPB _ sB hsB
      have e2 : P.seminorm (algebraMap Λ K' (t i)) < 1 := by
        unfold UntiltPoint.seminorm
        rw [dif_pos (P.R.algebraMap_mem (t i))]
        exact_mod_cast P.adm i
      rw [hΛ] at e2
      exact_mod_cast e1.symm.trans_lt e2
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.norm_lt_one_iff_valuation_constantCoeff_lt_one P.dist, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.norm_lt_one_iff_valuation_constantCoeff_lt_one hDψ] at h1
    have e3 : J (G₀.ψ sB) = ((J.comp G₀.ψ) sB - ((J.comp G₀.ι₁).comp D.B.L.Φ) sB) + ((J.comp G₀.ι₁).comp D.B.L.Φ) sB := by
      rw [sub_add_cancel]; rfl
    obtain ⟨ϖ', hϖ', hs'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear hmv.1
    obtain ⟨x, y, exy⟩ := Ideal.mem_span_pair.1 (hs' sB)
    obtain ⟨hTm, hmul, hadd, -, hzero, hle1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hDψ
    rw [e3, ← exy]
    refine lt_of_le_of_lt (hadd _ _) (max_lt (lt_of_le_of_lt (hadd _ _) (max_lt ?_ ?_)) h1)
    · rw [hmul, hTm]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle1 _)) hϖ'
    · exact ((hzero _).2 (Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self _))).trans_lt zero_lt_one
  set Q : UntiltPoint Vp Λ K' t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.untiltPointOfFieldMap ξ hξ hD ηQ hadm hb with hQdef
  have hQv : ∀ h, Q.seminorm h = (untiltFieldNorm Vp ξ (ηQ h) : ℝ) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.untiltPointOfFieldMap_seminorm ξ hξ hD ηQ hadm hb
  refine ⟨Q, rfl, hQv, ?_⟩
  have hLQB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.cB (IsScalarTower.toAlgHom Λ K K') Q (J.comp G₀.ψ) (fun i => ∏ l, τ l ^ D.B.L.a i l) := by
    refine ⟨fun a ha => ⟨Algebra.mem_top, ?_⟩, hLQl, fun a s hs => ⟨Algebra.mem_top, (hηB a s hs).symm⟩⟩
    obtain ⟨sB, -, e⟩ := hηA ⟨a, ha⟩
    rw [hQv]
    exact_mod_cast e.trans_le ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.1 _)
  have hπ0 : 0 < Vp.v (∏ i, τ i ^ D.c.C.α i) := pos_iff_ne_zero.2 fun h => hChartLiftP.2.1.2.1 (Vp.eq_zero _ h)
  have hπB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.v_monomial_logLift_eq Vp D.B.L hChartLiftP.2.1
  have hsupβ : Finset.univ.sup (fun i => Vp.v (β i)) < 1 :=
    (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hβ i
  have hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.cB.C ((J.comp G₀.ι₁).comp D.B.L.Φ) (J.comp G₀.ψ) < Vp.v (∏ i, τ i ^ D.c.C.α i) ^ N := by
    rw [hdV, hπB]; exact mul_lt_of_lt_one_right (pow_pos hπ0 N) hsupβ
  have hU := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.v_monomial_le_untiltIdealNorm hC X'.F hM' D.c hChartLiftP
  have hrad : Vp.v (∏ i, τ i ^ D.c.C.α i) ^ N ≤ Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P ^ N) := by
    rw [Real.le_toNNReal_iff_coe_le (pow_nonneg ((NNReal.coe_nonneg _).trans hU) N), NNReal.coe_pow]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) hU N
  have hball : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom Λ K K') P Q
      (Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P ^ N)) true := by
    refine ⟨D.cB, _, _, _, _, hLPB, hLQB, hmv.1, ?_⟩
    rw [if_pos rfl]
    exact lt_of_lt_of_le hd hrad
  have htilt : ∀ a, ∃ (vb c : O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsTiltAt P (X'.v a) vb ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsTiltAt Q (X'.v a) (vb * c) ∧
      Vp.v (c - 1) < 1 := by
    intro a
    have hfac : (J.comp G₀.ι₁) (D.B.v a) = WittVector.teichmuller p (∏ i, τ i ^ D.B.av a i) *
        J (G₀.ι₁ (D.B.uv a)) := by
      simp only [RingHom.comp_apply, D.B.hv a, map_mul, map_prod, map_pow, hτ]
    have hW : IsUnit (J (G₀.ι₁ (D.B.uv a))) := (D.B.uv_unit a).map (J.comp G₀.ι₁)
    have key : ∃ vb c : O, (J.comp G₀.ι₁) (D.B.v a) - WittVector.teichmuller p vb ∈ Ideal.span {P.ξ} ∧
        (J.comp G₀.ι₁) (D.B.v a) - WittVector.teichmuller p (vb * c) ∈ Ideal.span {ξ} ∧ Vp.v (c - 1) < 1 := by
      rw [hfac]
      by_cases hq : Vp.v (∏ i, τ i ^ D.B.av a i) = 0
      · refine ⟨0, 1, ?_, ?_, ?_⟩
        · rw [Vp.eq_zero _ hq]; simp
        · rw [Vp.eq_zero _ hq]; simp
        · rw [sub_self, map_zero]; exact zero_lt_one
      · have hs : untiltNorm Vp P.ξ (WittVector.teichmuller p (∏ i, τ i ^ D.B.av a i) * J (G₀.ι₁ (D.B.uv a)) -
            WittVector.teichmuller p (∏ i, τ i ^ D.B.av a i) * J (G₀.ι₁ (D.B.uv a))) ≤
            0 * untiltNorm Vp P.ξ (WittVector.teichmuller p (∏ i, τ i ^ D.B.av a i) * J (G₀.ι₁ (D.B.uv a))) := by
          rw [sub_self, zero_mul, ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ P.dist).2.2.2.2.1 0).2 (zero_mem _)]
        exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.exists_tilt_pair_of_untiltNorm_sub_le Vp hAC P.dist P.dist hξ hq hW hW zero_lt_one hs
    obtain ⟨vb, c, h1, h2, h3⟩ := key
    refine ⟨vb, c, ?_, ⟨Algebra.mem_top, ?_⟩, h3⟩
    · obtain ⟨a', ev, hv2⟩ := D.hv a
      obtain ⟨h, he⟩ := hChartLiftP.2.2 a' (D.B.v a) hv2.symm
      have hx : X'.v a ∈ P.R := by rw [← ev]; exact h
      refine ⟨hx, ?_⟩
      rw [show P.η ⟨X'.v a, hx⟩ = P.η ⟨_, h⟩ from congrArg P.η (Subtype.ext ev.symm), ← he]
      exact congrArg _ (Ideal.Quotient.eq.2 h1)
    · change ηQ (X'.v a) = _
      rw [hηv a]
      exact congrArg _ (Ideal.Quotient.eq.2 h2)
  have hPX := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.mem_untiltTube_space_of_mem_untiltTube X'.F hM' hP
  have hLQb := isChartLift_restrictUntiltPoint D.cB hLQB
  have hLPb := isChartLift_restrictUntiltPoint D.cB hLPB
  have hQlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π Q < 1 := by
    refine lt_of_le_of_lt (Real.sSup_le ?_ (NNReal.coe_nonneg
      (Vp.v (∏ i, (fun i => ∏ l, τ l ^ D.B.L.a i l) i ^ D.cB.C.α i)))) (by exact_mod_cast hLQl.2.2)
    rintro y ⟨R', hR', hcR', g, hg, rfl⟩
    rw [X'.piEq R' hR'] at hg
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_le_of_mem_spanIn hC Q hcR'.1 (fun f hf => (hcR'.2 f hf).1) (fun _ _ => Algebra.mem_top)
      (NNReal.coe_nonneg _) ?_ g hg
    rintro _ ⟨f, ⟨R₀, hR₀, hd, hf⟩, rfl⟩
    rw [← restrictUntiltPoint_seminorm]
    exact seminorm_le_of_mem_of_isChartLift hC F₀.var D.cB hLQb hR₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isCenter_of_dominates _ (isCenter_restrictUntiltPoint_comapBase hcR') hd) hf
  have hτv : ∀ a, Q.seminorm (X'.v a) = P.seminorm (X'.v a) := by
    intro a
    obtain ⟨vb, c, h1, h2, h3⟩ := htilt a
    rw [seminorm_eq_of_isTiltAt hC h1, seminorm_eq_of_isTiltAt hC h2, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.v_eq_one_of_v_sub_one_lt_one h3, mul_one]
  have hwP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P ∈ X'.F.tube X'.F.X := ⟨hPX.1, hPX.2.1, hPX.2.2.1⟩
  obtain ⟨-, wPb, hResP, -, hcondP⟩ := (X'.tube _).1 hwP
  have eP : idealNorm F₀.X F₀.π wPb = idealNorm F₀.X F₀.π (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC (restrictUntiltPoint (K := K) P)) :=
    idealNorm_congr hResP.1 (fun f => (hResP.2 f).trans (restrictUntiltPoint_seminorm P f).symm)
  have e1 : idealNorm F₀.X F₀.π (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC (restrictUntiltPoint (K := K) Q)) = idealNorm F₀.X F₀.π wPb := by
    rw [eP, idealNorm_toLocalSeminorm, idealNorm_toLocalSeminorm, untiltIdealNorm_eq_of_isChartLift hC F₀.var D.cB hLQb, untiltIdealNorm_eq_of_isChartLift hC F₀.var D.cB hLPb]
  have hwQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC Q ∈ X'.F.tube X'.F.X := by
    refine (X'.tube _).2 ⟨top_mem_of_isNormalVariety X'.F.var, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC (restrictUntiltPoint (K := K) Q), ⟨rfl, fun f => restrictUntiltPoint_seminorm Q f⟩,
      ?_, ?_⟩
    · obtain ⟨Rb, hRb, hcb⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_isCenter_mem_spec_of_isChartLift hC D.cB hLQb
      refine ⟨?_, ?_, Rb, D.cB.sub hRb, hcb⟩
      · show comapBase (⊤ : Subalgebra Λ K') ∈ F₀.X
        rw [comapBase_top]; exact top_mem_of_isNormalVariety F₀.var
      · show (1 : K) ∈ F₀.π (comapBase (⊤ : Subalgebra Λ K'))
        rw [comapBase_top]; exact one_mem_top_of_isCoherentIdeal F₀.var F₀.idl
    · rw [e1]
      have e2 : (fun i => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC Q).v (X'.v i)) = fun i => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).v (X'.v i) :=
        funext hτv
      rw [e2]; exact hcondP
  obtain ⟨-, -, R', hR', hcR'⟩ := hwQ
  refine ⟨hPX, ⟨top_mem_of_isNormalVariety X'.F.var, one_mem_top_of_isCoherentIdeal X'.F.var X'.F.idl, ⟨R', hR', hcR'⟩, hQlt⟩, hball, fun a => ?_⟩
  obtain ⟨vb, c, h1, h2, h3⟩ := htilt a
  exact ⟨vb, c, h1, h2, by rw [if_pos rfl]; exact h3⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
