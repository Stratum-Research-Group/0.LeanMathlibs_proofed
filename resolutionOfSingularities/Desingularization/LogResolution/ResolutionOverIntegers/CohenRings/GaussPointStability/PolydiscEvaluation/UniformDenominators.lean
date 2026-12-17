import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.GradedResidueFunction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.UniformDenominators
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin (exists_not_mem_mul_mem_of_mem_localizationAt exists_eval_eq_monomial_of_forall_exists_ne_zero unitMonomial IsGradedEvaluation)
universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.TeichmullerMonomialLift in
theorem regularFunctionsHaveUniformDenominators {k : Type u} [CommRing k] [IsLocalRing k] (hEv : ExistsEvalAtPolydiscPoint k) (hR : ChartRingLeLaurentSubalgebra k) (hL : ExistsLaurentRepresentation k) (hM : ClosedMoveIsPolydiscPoint k)
    (hP : PolydiscPointIsClosedMove k) : RegularFunctionsHaveUniformDenominators k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt S f hf
  classical
  obtain ⟨E, hE⟩ := hL K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt S
  have hRaL := hR K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt S
  have hEvS := hEv K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt S
  have hPtS := hP K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt S
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V S.c.C S.j S.τ := S.lift.2.1
  have hπ0 : S.tiltUniformizer ≠ 0 := hlift.2.1
  have hbl : ∀ q : PolydiscPoint p O S.c.n l, IsOpenUnitBallPoint V q.1 q.2.1 →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V S.c.C (q.2.1.toRingHom.comp S.J) S.τ := fun q hq =>
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J q.1 q.2.1 hlift S.isFormalExpansionMap hq).1
  have hdist : ∀ q : PolydiscPoint p O S.c.n l, IsOpenUnitBallPoint V q.1 q.2.1 → IsDistinguished V (q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)) := by
    intro q hq
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V S.c.n S.c.S S.c.C _ S.τ (hbl q hq)
    rw [RingHom.comp_apply, S.phi] at h1
    exact h1
  have hvb : ∀ i, S.vb i ≠ 0 := by
    intro i h0
    obtain ⟨hm, he⟩ := S.tilt i
    apply S.vne i
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
    rw [dif_pos hm, he, h0, WittVector.teichmuller_zero, map_zero, map_zero]
    exact_mod_cast ((hCy _ P.dist).2.2.2.2.1 0).2 rfl
  have hLQ : ∀ (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) (q : PolydiscPoint p O S.c.n l), IsOpenUnitBallPoint V q.1 q.2.1 →
      IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Q q → laurentSubalgebra (k := k) S.c X'.v ≤ Q.R := by
    intro Q q hq hPolydiscPoint
    have hv : ∀ i, X'.v i ∈ Q.R ∧ (X'.v i)⁻¹ ∈ Q.R := by
      intro i
      obtain ⟨hm, he⟩ := hPolydiscPoint.2.2 i
      refine ⟨hm, inv_mem_support_of_eval_ne_zero Q hm ?_⟩
      rw [he]
      apply algebraMap_mk_ne_zero_of_not_mem_span
      have := teichmuller_mul_not_mem_span V Q.dist (c := S.vb i * (q.2.2 i : O))
        (fun h => hvb i ((Units.mul_left_eq_zero _).1 h)) isUnit_one
      simpa using this
    have hpi : (toExtensionField (K' := K') S.c (boundaryMonomial S.c))⁻¹ ∈ Q.R := by
      obtain ⟨hm, he⟩ := hPolydiscPoint.2.1 (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm
      refine inv_mem_support_of_eval_ne_zero Q hm ?_
      rw [he]
      obtain ⟨w, hw, hwe⟩ := exists_isUnit_lift_monomial_eq_teichmuller_mul V S.c.C _ S.τ (hbl q hq)
      apply algebraMap_mk_ne_zero_of_not_mem_span
      have h2 : q.2.1 (S.J S.c.C.monomial) = WittVector.teichmuller p S.tiltUniformizer * w := hwe
      rw [h2]
      exact teichmuller_mul_not_mem_span V Q.dist hπ0 hw
    rw [laurentSubalgebra, Algebra.adjoin_le_iff]
    rintro x (((⟨a, rfl⟩ | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact (hPolydiscPoint.2.1 a (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.liftFromChartRing S.c a) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.mk_liftFromChartRing S.c a)).1
    · exact hpi
    · exact (hv i).1
    · exact (hv i).2
  have hmemQ : ∀ (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) (q : PolydiscPoint p O S.c.n l), IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Q q →
      q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {Q.ξ} := by
    intro Q q hPolydiscPoint
    rw [← hPolydiscPoint.1]
    exact Ideal.mem_span_singleton_self _
  have hval : ∀ (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) (q : PolydiscPoint p O S.c.n l), IsOpenUnitBallPoint V q.1 q.2.1 →
      IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Q q → S.chartRing ≤ Q.R →
      (∀ e' : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V Q.ξ, IsEvalAt V S.c S.J S.vb X'.v q Q.ξ e' →
        ∀ a ∈ S.chartRing, ∀ (hQ : a ∈ Q.R) (hL : a ∈ laurentSubalgebra (k := k) S.c X'.v), Q.η ⟨a, hQ⟩ = e' ⟨a, hL⟩) →
      ∀ a ∈ S.chartRing, Q.seminorm a = laurentNormAt V S.tiltUniformizer S.h (E a) q := by
    intro Q q hq hPolydiscPoint hRaQ hagree a ha
    have hL := hRaL ha
    obtain ⟨e', he'⟩ := hEvS q hq Q.ξ Q.dist (hmemQ Q q hPolydiscPoint)
    have h1 := hE a ha hL q hq _ Q.dist (hmemQ Q q hPolydiscPoint) e' he'
    have h2 := hagree e' he' a ha (hRaQ ha) hL
    exact seminorm_eq_untiltNorm hCy Q (hRaQ ha) (h2.trans h1) hPolydiscPoint.1
  have hd0 : IsDistinguished V ((constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h)) := hdist (centerTorusPoint S.c.n 1) (isOpenUnitBallPoint_constantCoeffAlgHom V _)
  have : IsAlgClosed (ResidueField V) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.isAlgClosed_residueField V hac
  have H := isGradedEvaluation_residueFunction S hE hRaL hEvS hd0
  have hcov : ∀ t : Fin l → (ResidueField V)ˣ, ∃ b ∈ S.chartRing, f * b ∈ S.chartRing ∧ residueFunction V E b t ≠ 0 := by
    intro t
    set q := centerTorusPoint S.c.n (fun i => liftResidueUnit V (t i)) with hq_def
    have hq : IsOpenUnitBallPoint V q.1 q.2.1 := isOpenUnitBallPoint_constantCoeffAlgHom V _
    obtain ⟨e, he⟩ := hEvS q hq _ hd0 (Ideal.mem_span_singleton_self _)
    have hrad : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V q.1 ≤ V.v S.ρ := by simp [q, centerTorusPoint, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius]
    obtain ⟨Q, -, hmv, hPolydiscPoint, hRaQ, hagree, -, -⟩ := hPtS q ⟨hq, hrad⟩ _ hd0 rfl e he
    obtain ⟨R, hR, hc⟩ := hmv.2.1.2.2.1
    have hfR := hf Q hmv R hR hc
    obtain ⟨𝔭, h𝔭, rfl⟩ := S.cen Q hmv R hR hc
    obtain ⟨b, hbp, hfb⟩ := exists_not_mem_mul_mem_of_mem_localizationAt h𝔭 hfR
    refine ⟨b, b.2, hfb, ?_⟩
    have hbR : (b : K') ∈ localizationAt _ 𝔭 := Algebra.subset_adjoin (Or.inl b.2)
    have hbi : (b : K')⁻¹ ∈ localizationAt _ 𝔭 := Algebra.subset_adjoin (Or.inr ⟨b, hbp, rfl⟩)
    have hb0 : (b : K') ≠ 0 := fun h0 => hbp (by rw [show b = 0 from Subtype.ext h0]; exact 𝔭.zero_mem)
    have hU : IsUnitIn (localizationAt _ 𝔭) (b : K') := ⟨hbR, hb0, hbi⟩
    have hv1 : Q.seminorm b = 1 := le_antisymm (hc.2 b hbR).1 (not_lt.mp fun h => ((hc.2 b hbR).2.mp h) hU)
    have hv2 := hval Q q hq hPolydiscPoint hRaQ hagree b b.2
    rw [hv1] at hv2
    have hn : untiltNorm V ((constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.evalLaurent (E b) q) = 1 := by
      have h3 : (laurentNormAt V S.tiltUniformizer S.h (E b) q : ℝ) = 1 := hv2.symm
      exact_mod_cast h3
    rw [residueFunction_eq_wittResidue_liftResidueUnit S]
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.untiltNorm_eq_one_iff V hd0 _).mp hn
  obtain ⟨s, hs, hfs, d, μ, hμ, hst⟩ := exists_eval_eq_monomial_of_forall_exists_ne_zero H f hcov
  have hs0 : s ≠ 0 := by
    rintro rfl
    have h1 := hst 1
    rw [H.map_zero] at h1
    simp [unitMonomial] at h1
    exact hμ h1.symm
  refine ⟨f * s, hfs, s, hs, hs0, rfl, fun Q hQ => ?_⟩
  obtain ⟨q, ⟨hq, -⟩, hPolydiscPoint⟩ := hM K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hPt S Q hQ
  have hLQ' := hLQ Q q hq hPolydiscPoint
  let e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V Q.ξ :=
    Q.η.comp (Subalgebra.inclusion hLQ').toRingHom
  have hev : IsEvalAt V S.c S.J S.vb X'.v q Q.ξ e := by
    refine ⟨fun a s hs hL => ?_, fun i hi => ?_⟩
    · obtain ⟨hm, he⟩ := hPolydiscPoint.2.1 a s hs
      exact he
    · obtain ⟨hm, he⟩ := hPolydiscPoint.2.2 i
      exact he
  have hL := hRaL hs
  have h1 := hE s hs hL q hq _ Q.dist (hmemQ Q q hPolydiscPoint) e hev
  rw [seminorm_eq_untiltNorm hCy Q (hLQ' hL) h1 hPolydiscPoint.1]
  have h2 : untiltNorm V (q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.evalLaurent (E s) q) = 1 := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.untiltNorm_eq_one_iff V (hdist q hq), wittResidue_evalLaurent_eq_residueFunction V E s q hq, hst]
    exact mul_ne_zero hμ (Units.ne_zero _)
  rw [h2]
  simp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
