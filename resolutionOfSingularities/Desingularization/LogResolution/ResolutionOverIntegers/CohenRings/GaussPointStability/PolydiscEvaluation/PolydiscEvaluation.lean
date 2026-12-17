import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.FormalExpansionOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointEvaluation
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
universe u

namespace TeichmullerMonomialLift
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_eq_of_span_eq (V : PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) : untiltNorm V ξ x = untiltNorm V ξ' x := by
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  rw [Ideal.span_insert, Ideal.span_insert, h]

theorem teichmuller_mul_not_mem_span (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {c : O} (hc : c ≠ 0)
    {w : WittVector p O} (hw : IsUnit w) : WittVector.teichmuller p c * w ∉ Ideal.span {ξ} := by
  intro hm
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have h1 : WittVector.teichmuller p c ∈ Ideal.span {ξ} := by
    obtain ⟨u, rfl⟩ := hw
    have := Ideal.mul_mem_right (↑u⁻¹ : WittVector p O) _ hm
    simpa [mul_assoc] using this
  have h2 := (hN.2.2.2.2.1 _).2 h1
  rw [hN.1 c] at h2
  exact hc (V.eq_zero c h2)

theorem algebraMap_mk_ne_zero_of_not_mem_span (V : PerfectCompleteValuation p O) {ξ x : WittVector p O} (hx : x ∉ Ideal.span {ξ}) :
    algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x) ≠ 0 := by
  intro h0
  apply hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (IsFractionRing.injective (UntiltRing V ξ) (UntiltField V ξ)) (by rw [h0, map_zero])

theorem inv_mem_support_of_eval_ne_zero {k K : Type u} [CommRing k] [Field K] [Algebra k K]
    {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k} (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K t) {x : K} (hx : x ∈ Q.R) (h : Q.η ⟨x, hx⟩ ≠ 0) : x⁻¹ ∈ Q.R :=
  (not_not.mp (mt (Q.ker ⟨x, hx⟩).2 h)).2.2

theorem seminorm_eq_untiltNorm {k K : Type u} [CommRing k] [Field K] [Algebra k K]
    {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k} (hCy : UntiltFieldIsValued V) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K t) {a : K} (ha : a ∈ Q.R) {x ξ : WittVector p O}
    (he : Q.η ⟨a, ha⟩ = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ x))
    (hs : Ideal.span {ξ} = Ideal.span {Q.ξ}) : Q.seminorm a = (untiltNorm V ξ x : ℝ) := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hCy Q.ξ Q.dist
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
  rw [dif_pos ha, he, h6, h1, untiltNorm_eq_of_span_eq V hs]

theorem exists_isUnit_lift_monomial_eq_teichmuller_mul (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ : Fin n → O) (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) : ∃ w : WittVector p O, IsUnit w ∧
      j (∏ i, C.coord i ^ C.α i) = WittVector.teichmuller p (∏ i, τ i ^ C.α i) * w := by
  classical
  have hw : ∀ i, ∃ w : (WittVector p O)ˣ,
      j (C.coord i) ^ C.α i = WittVector.teichmuller p (τ i) ^ C.α i * (w : WittVector p O) := by
    intro i
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hj.1 i hi
      obtain ⟨u, rfl⟩ := hw
      exact ⟨u ^ C.α i, by rw [he, mul_pow, Units.val_pow_eq_pow_val]⟩
    · exact ⟨1, by rw [C.α_zero i hi]; simp⟩
  choose w hwe using hw
  refine ⟨((∏ i, w i : (WittVector p O)ˣ) : WittVector p O), Units.isUnit _, ?_⟩
  rw [map_prod, map_prod, Units.coe_prod]
  simp only [map_pow]
  rw [Finset.prod_congr rfl (fun i _ => hwe i), Finset.prod_mul_distrib]
end TeichmullerMonomialLift

structure PolydiscEvaluationHypotheses (k : Type u) [CommRing k] [IsLocalRing k] : Prop where
  setupEx : TubePointsHaveSetup k
  evEx : ExistsEvalAtPolydiscPoint k
  raInL : ChartRingLeLaurentSubalgebra k
  exists_laurentRepresentation : ExistsLaurentRepresentation k
  gaussNorm_ne_zero : GaussNormNeZeroOfNeZero k
  moveToPt : ClosedMoveIsPolydiscPoint k
  ptToMove : PolydiscPointIsClosedMove k
  unifDen : RegularFunctionsHaveUniformDenominators k

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.TeichmullerMonomialLift in
theorem chartRingClosedMovesArePolydiscPoints {k : Type u} [CommRing k] [IsLocalRing k] (H : PolydiscEvaluationHypotheses k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscPointEvaluation.ChartRingClosedMovesArePolydiscPoints k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb _hbig P hP
  classical
  obtain ⟨S⟩ := H.setupEx K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP
  obtain ⟨E, hE⟩ := H.exists_laurentRepresentation K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP S
  have hRaL := H.raInL K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP S
  have hEv := H.evEx K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP S
  have hPt := H.ptToMove K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP S
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V S.c.C S.j S.τ := S.lift.2.1
  have hπ0 : S.tiltUniformizer ≠ 0 := hlift.2.1
  have hπ1 : V.v S.tiltUniformizer < 1 := hlift.2.2
  have hN1 : 1 ≤ N := hb.1
  have hρ0 : S.ρ ≠ 0 := by
    intro h0
    have h1 := S.ρval
    rw [h0, V.v.map_zero] at h1
    exact hπ0 (V.eq_zero _ (pow_eq_zero_iff (by omega) |>.mp h1.symm))
  have hρ1 : V.v S.ρ < 1 := by
    rw [S.ρval]
    exact pow_lt_one₀ (by positivity) hπ1 (by omega)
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
      obtain ⟨hm, he⟩ := hPolydiscPoint.2.1 (boundaryMonomial S.c) S.c.C.monomial (toQuotient_boundaryMonomial S.c).symm
      refine inv_mem_support_of_eval_ne_zero Q hm ?_
      rw [he]
      obtain ⟨w, hw, hwe⟩ := exists_isUnit_lift_monomial_eq_teichmuller_mul V S.c.C _ S.τ (hbl q hq)
      apply algebraMap_mk_ne_zero_of_not_mem_span
      have h2 : q.2.1 (S.J S.c.C.monomial) = WittVector.teichmuller p S.tiltUniformizer * w := hwe
      rw [h2]
      exact teichmuller_mul_not_mem_span V Q.dist hπ0 hw
    rw [laurentSubalgebra, Algebra.adjoin_le_iff]
    rintro x (((⟨a, rfl⟩ | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact (hPolydiscPoint.2.1 a (liftFromChartRing S.c a) (mk_liftFromChartRing S.c a)).1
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
    obtain ⟨e', he'⟩ := hEv q hq Q.ξ Q.dist (hmemQ Q q hPolydiscPoint)
    have h1 := hE a ha hL q hq _ Q.dist (hmemQ Q q hPolydiscPoint) e' he'
    have h2 := hagree e' he' a ha (hRaQ ha) hL
    exact seminorm_eq_untiltNorm hCy Q (hRaQ ha) (h2.trans h1) hPolydiscPoint.1
  refine ⟨S.c.n, S.tiltUniformizer, S.ρ, S.h, S.chartRing, E, hπ1, hρ0, hρ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha Q hQ R hR hc
    obtain ⟨pp, -, rfl⟩ := S.cen Q hQ R hR hc
    exact Algebra.subset_adjoin (Or.inl ha)
  · intro Q hQ
    obtain ⟨q, ⟨hq, hr⟩, hPolydiscPoint⟩ := H.moveToPt K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP S Q hQ
    refine ⟨q, hq, hr, fun a ha => ?_⟩
    have hLQ' := hLQ Q q hq hPolydiscPoint
    let e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V Q.ξ :=
      Q.η.comp (Subalgebra.inclusion hLQ').toRingHom
    have hev : IsEvalAt V S.c S.J S.vb X'.v q Q.ξ e := by
      refine ⟨fun a s hs hL => ?_, fun i hi => ?_⟩
      · obtain ⟨hm, he⟩ := hPolydiscPoint.2.1 a s hs
        exact he
      · obtain ⟨hm, he⟩ := hPolydiscPoint.2.2 i
        exact he
    have hL := hRaL ha
    have h1 := hE a ha hL q hq _ Q.dist (hmemQ Q q hPolydiscPoint) e hev
    exact seminorm_eq_untiltNorm hCy Q (hLQ' hL) h1 hPolydiscPoint.1
  · intro q hq hr hne
    have hd := hdist q hq
    obtain ⟨e, he⟩ := hEv q hq _ hd (Ideal.mem_span_singleton_self _)
    obtain ⟨Q, -, hmv, hPolydiscPoint, hRaQ, hagree, hTop, -⟩ := hPt q ⟨hq, hr⟩ _ hd rfl e he
    refine ⟨Q, hmv, hTop ?_, hval Q q hq hPolydiscPoint hRaQ hagree⟩
    intro a ha hL h0
    by_contra han
    apply hne a ha han
    have h1 : e ⟨a, hL⟩ = _ := hE a ha hL q hq _ hd (Ideal.mem_span_singleton_self _) e he
    have h2 : evalLaurent (E a) q ∈ Ideal.span {q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)} := by
      by_contra hx
      exact algebraMap_mk_ne_zero_of_not_mem_span V hx (h1.symm.trans h0)
    exact ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd).2.2.2.2.1 _).2 h2
  · intro q hq hr hγ
    have hd := hdist q hq
    obtain ⟨e, he⟩ := hEv q hq _ hd (Ideal.mem_span_singleton_self _)
    obtain ⟨Q, -, -, hPolydiscPoint, hRaQ, hagree, -, hop⟩ := hPt q ⟨hq, hr.le⟩ _ hd rfl e he
    exact ⟨Q, hop hr hγ, hval Q q hq hPolydiscPoint hRaQ hagree⟩
  · exact H.gaussNorm_ne_zero K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP S E hE
  · exact H.unifDen K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP S

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
