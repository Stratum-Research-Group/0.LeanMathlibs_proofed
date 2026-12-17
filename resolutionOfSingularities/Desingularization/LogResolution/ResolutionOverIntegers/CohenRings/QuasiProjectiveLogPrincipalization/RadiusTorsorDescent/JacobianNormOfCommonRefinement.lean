import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianNormOneConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianNormOfIdealForm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianOfComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ChartLiftsOfUntilts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianBoundedOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
universe u
namespace JacobianNormOne
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem chartLift_sub_mem_span_definingEquation {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t}
    {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hL : IsChartLift c (AlgHom.id Λ K) P j τ) (hL' : IsChartLift c (AlgHom.id Λ K) P j' τ') (s : c.S) :
    j' s - j s ∈ Ideal.span {j (c.C.definingEquation p)} := by
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hY : IsDistinguished Vp (j (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1
  obtain ⟨-, -, -, hle, hzero, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hY
  have hsp : Ideal.span {P.ξ} = Ideal.span {j (c.C.definingEquation p)} := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionUniqueness.span_untiltGenerator_eq_span_definingEquation hL
  obtain ⟨ϖ, h1, h2, h3⟩ : ∃ ϖ : O, Vp.v ϖ < 1 ∧ Vp.v (∏ i, τ i ^ c.C.α i) ≤ Vp.v ϖ ∧
      Vp.v (∏ i, τ' i ^ c.C.α i) ≤ Vp.v ϖ := by
    rcases le_total (Vp.v (∏ i, τ i ^ c.C.α i)) (Vp.v (∏ i, τ' i ^ c.C.α i)) with h | h
    exacts [⟨_, hL'.2.1.2.2, h, le_rfl⟩, ⟨_, hL.2.1.2.2, le_rfl, h⟩]
  obtain ⟨u, hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionUniqueness.teichmuller_dvd_monomial hL.2.1 h2
  obtain ⟨u', hu'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionUniqueness.teichmuller_dvd_monomial hL'.2.1 h3
  have hm : ∀ k : ℕ, untiltNorm Vp (j (c.C.definingEquation p)) (j' s - j s) ≤ Vp.v ϖ ^ k := by
    intro k
    obtain ⟨a, y, hy⟩ := (c.fch.modπ k).1 s
    have h0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionUniqueness.sub_mem_span_untiltGenerator hCy hL hL' a (s - c.C.monomial ^ k * y)
      (by rw [map_sub, ← hy, sub_sub_cancel])
    rw [hsp] at h0
    have hv : Vp.v (ϖ ^ k) = Vp.v ϖ ^ k := map_pow _ _ _
    rw [← hv]
    refine (hle _ _).2 ?_
    have e : j' s - j s = (j' (s - c.C.monomial ^ k * y) - j (s - c.C.monomial ^ k * y)) +
        WittVector.teichmuller p (ϖ ^ k) * (u' ^ k * j' y - u ^ k * j y) := by
      simp only [map_sub, map_mul, map_pow, hu, hu']; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.span_mono ?_ h0) (Ideal.mul_mem_right _ _ (Ideal.subset_span ?_))
    · simp
    · simp
  have h0 : untiltNorm Vp (j (c.C.definingEquation p)) (j' s - j s) = 0 :=
    le_antisymm (ge_of_tendsto' (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1) hm) bot_le
  exact (hzero _).1 h0

theorem untiltNorm_isChartLift_eq {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t}
    {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hL : IsChartLift c (AlgHom.id Λ K) P j τ) (hL' : IsChartLift c (AlgHom.id Λ K) P j' τ') (s : c.S) :
    untiltNorm Vp (j' (c.C.definingEquation p)) (j' s) = untiltNorm Vp (j (c.C.definingEquation p)) (j s) := by
  have hY : IsDistinguished Vp (j (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1
  obtain ⟨-, -, -, -, -, -, hcong, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hY
  have hsp : Ideal.span {j (c.C.definingEquation p)} = Ideal.span {j' (c.C.definingEquation p)} :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionUniqueness.span_untiltGenerator_eq_span_definingEquation hL).symm.trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionUniqueness.span_untiltGenerator_eq_span_definingEquation hL')
  rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp hsp (j' s)]
  exact hcong _ _ (chartLift_sub_mem_span_definingEquation hL hL' s)

theorem untiltNorm_logLift_definingEquation {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] {C : StrictLogChart p n S} {C' : StrictLogChart p n' S'}
    (M : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (j : S' →+* WittVector p O) (x : WittVector p O) :
    untiltNorm Vp (j (M.Φ (C.definingEquation p))) x = untiltNorm Vp (j (C'.definingEquation p)) x := by
  rw [M.map_equation_eq_unit_mul, map_mul]
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp (Ideal.span_singleton_mul_left_unit (M.v_unit.map j) _) x

theorem untiltNorm_isChartLift_map_logLift {π : IdealSheaf Λ K} {U U' : PointSpace Λ K} {c' : ZariskiChart p π U} {c'' : ZariskiChart p π U'}
    (M : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c'.C c''.C) (hA : c'.A ≤ c''.A)
    (hM : ∀ (a : K) (ha : a ∈ c'.A) (ha' : a ∈ c''.A) (s : c'.S), Ideal.Quotient.mk _ s = c'.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (M.Φ s) = c''.fch.ι ⟨a, ha'⟩) {P : UntiltPoint Vp Λ K t}
    {j' : c'.S →+* WittVector p O} {τ' : Fin c'.n → O} (hj' : IsChartLift c' (AlgHom.id Λ K) P j' τ')
    {j'' : c''.S →+* WittVector p O} {τ'' : Fin c''.n → O} (hj'' : IsChartLift c'' (AlgHom.id Λ K) P j'' τ'')
    (D : c'.S) : untiltNorm Vp (j' (c'.C.definingEquation p)) (j' D) = untiltNorm Vp (j'' (c''.C.definingEquation p)) (j'' (M.Φ D)) := by
  obtain ⟨τ₀, h₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.BallShrinking.exists_isChartLift_comp_logLift (AlgHom.id Λ K) c' c'' M (fun a ha => hA ha)
    (fun a ha ha'' s hs => hM a ha ha'' s hs) hj''
  rw [untiltNorm_isChartLift_eq h₀ hj' D, RingHom.comp_apply, RingHom.comp_apply, untiltNorm_logLift_definingEquation]

theorem logLift_compatible_comp {π : IdealSheaf Λ K} {U U' U'' : PointSpace Λ K} {c : ZariskiChart p π U} {c' : ZariskiChart p π U'}
    {c'' : ZariskiChart p π U''} {L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C} {M : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c'.C c''.C}
    {N : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C} (hN : N.Φ = M.Φ.comp L.Φ) (hA : c.A ≤ c'.A)
    (hL : ∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩)
    (hM : ∀ (a : K) (ha : a ∈ c'.A) (ha' : a ∈ c''.A) (s : c'.S), Ideal.Quotient.mk _ s = c'.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (M.Φ s) = c''.fch.ι ⟨a, ha'⟩) :
    ∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c''.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (N.Φ s) = c''.fch.ι ⟨a, ha'⟩ := by
  intro a ha ha'' s hs
  rw [hN, RingHom.comp_apply]
  exact hM a (hA ha) ha'' (L.Φ s) (hL a ha (hA ha) s hs)

theorem mem_boundaryPoints_of_liesOver {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {V W : PointSpace Λ K} (hWV : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V) {P : UntiltPoint Vp Λ K t}
    (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F W) : P ∈ boundaryPoints (Vp := Vp) (t := t) F V := by
  obtain ⟨⟨hPX, hP1, ⟨R', hR'W, hc⟩, hlt⟩, hlt'⟩ := hP
  obtain ⟨R, hRV, hdom⟩ := hWV R' hR'W
  exact ⟨⟨hPX, hP1, ⟨R, hRV, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.isCenter_of_dominates hc hdom⟩, hlt⟩, hlt'⟩

theorem liesOver_refl (W : PointSpace Λ K) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W W := fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

set_option maxHeartbeats 800000 in
theorem untiltNorm_jacobian_eq_of_common_refinement (hAC : MonicPolynomialsHaveRoots Vp) (hI : JacobianNormEqOneAtPoints (Vp := Vp) (t := t) F) {V W : PointSpace Λ K} (hV : IsSncInvariantOpen F V)
    (hW : IsSncInvariantOpen F W) {P : UntiltPoint Vp Λ K t} (hPW : P ∈ boundaryPoints (Vp := Vp) (t := t) F W)
    (hPV : P ∈ boundaryPoints (Vp := Vp) (t := t) F V)
    (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (h : c.n = c'.n) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C)
    (D : c'.S) (hA : c.A ≤ c'.A) (hL : (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩)) (hD : IsJacobianElement Vp c c' h L D)
    {j' : c'.S →+* WittVector p O} {τ' : Fin c'.n → O} (hj' : IsChartLift c' (AlgHom.id Λ K) P j' τ')
    (c₃' : ZariskiChart p (frameBoundaryIdeal F) W) (h' : c'.n = c₃'.n) (M : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c'.C c₃'.C) (hA' : c'.A ≤ c₃'.A)
    (hM : (∀ (a : K) (ha : a ∈ c'.A) (ha' : a ∈ c₃'.A) (s : c'.S), Ideal.Quotient.mk _ s = c'.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (M.Φ s) = c₃'.fch.ι ⟨a, ha'⟩))
    (c₃ : ZariskiChart p (frameBoundaryIdeal F) V) (hk : c.n = c₃.n) (Kl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c₃.C) (hAK : c.A ≤ c₃.A)
    (hK : (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c₃.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (Kl.Φ s) = c₃.fch.ι ⟨a, ha'⟩))
    (c₄' : ZariskiChart p (frameBoundaryIdeal F) W) (hq : c₃.n = c₄'.n) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c₃.C c₄'.C) (hAQ : c₃.A ≤ c₄'.A)
    (hQ : (∀ (a : K) (ha : a ∈ c₃.A) (ha' : a ∈ c₄'.A) (s : c₃.S), Ideal.Quotient.mk _ s = c₃.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (Q.Φ s) = c₄'.fch.ι ⟨a, ha'⟩))
    (hm : c₃'.n = c₄'.n) (M₃ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c₃'.C c₄'.C) (hAM : c₃'.A ≤ c₄'.A)
    (hM₃ : (∀ (a : K) (ha : a ∈ c₃'.A) (ha' : a ∈ c₄'.A) (s : c₃'.S), Ideal.Quotient.mk _ s = c₃'.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (M₃.Φ s) = c₄'.fch.ι ⟨a, ha'⟩))
    (Dq : c₄'.S) (hDq : IsJacobianElement Vp c₃ c₄' hq Q Dq)
    {j₄ : c₄'.S →+* WittVector p O} {τ₄ : Fin c₄'.n → O} (hj₄ : IsChartLift c₄' (AlgHom.id Λ K) P j₄ τ₄) :
    (untiltNorm Vp (j' (c'.C.definingEquation p)) (j' D) : ℝ) = untiltNorm Vp (j₄ (c₄'.C.definingEquation p)) (j₄ Dq) := by
  obtain ⟨M13, hM13, -⟩ := jacobianNorm_comp Vp t F hAC W W W c' c₃' c₄' h' hm M M₃ hA' hM hAM hM₃
  have hA13 : c'.A ≤ c₄'.A := hA'.trans hAM
  have hc13 := logLift_compatible_comp hM13 hA' hM hM₃
  obtain ⟨D13, hD13⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.exists_isJacobianElement Vp c' c₄' (h'.trans hm) M13
  have e1 := hI hAC W P hPW hW c' c₄' (h'.trans hm) M13 D13 j₄ τ₄ hA13 hc13 hD13 hj₄
  obtain ⟨R1, hR1, hR1n⟩ := jacobianNorm_comp Vp t F hAC V W W c c' c₄' h (h'.trans hm) L M13 hA hL hA13 hc13
  have hcR1 := logLift_compatible_comp hR1 hA hL hc13
  obtain ⟨DR, hDR⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.exists_isJacobianElement Vp c c₄' (h.trans (h'.trans hm)) R1
  have e2 := hR1n D D13 DR P j₄ τ₄ hD hD13 hDR hj₄
  obtain ⟨S1, hS1, hS1n⟩ := jacobianNorm_comp Vp t F hAC V V W c c₃ c₄' hk hq Kl Q hAK hK hAQ hQ
  have hcS1 := logLift_compatible_comp hS1 hAK hK hQ
  obtain ⟨DK, hDK⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.exists_isJacobianElement Vp c c₃ hk Kl
  obtain ⟨DS, hDS⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.exists_isJacobianElement Vp c c₄' (hk.trans hq) S1
  have e3 := hS1n DK Dq DS P j₄ τ₄ hDK hDq hDS hj₄
  obtain ⟨τ3, hl3⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.BallShrinking.exists_isChartLift_comp_logLift (AlgHom.id Λ K) c₃ c₄' Q (fun a ha => hAQ ha)
    (fun a ha ha'' s hs => hQ a ha ha'' s hs) hj₄
  have e4 := hI hAC V P hPV hV c c₃ hk Kl DK (j₄.comp Q.Φ) τ3 hAK hK hDK hl3
  rw [RingHom.comp_apply, RingHom.comp_apply, untiltNorm_logLift_definingEquation] at e4
  have e5 := JacobianElementNorm.untiltNorm_eq_of_isJacobianElement Vp P c c₄' (h.trans (h'.trans hm)) R1 S1 DR DS j₄ τ₄ (hA.trans hA13) hcR1 hcS1
    hDR hDS hj₄
  rw [untiltNorm_isChartLift_map_logLift M13 hA13 hc13 hj' hj₄ D]
  have key := e2.symm.trans (e5.trans e3)
  rw [e1, mul_one, e4, one_mul] at key
  exact key

set_option maxHeartbeats 800000 in
theorem jacobianNormIndependentOfCharts_of_commonRefinement {Λ' : Type u} [CommRing Λ'] [IsLocalRing Λ'] {K' : Type u} [Field K'] [Algebra Λ' K']
    [FaithfulSMul Λ' K'] (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ' →+* κ} {e m : ℕ}
    {s : Fin e → Λ'} {t : Fin m → Λ'} {φ : Λ' →+* Λ'} {j : ℕ} (F : EquivariantBoundaryVariety Λ' K' j) (hB : FrobeniusLiftBase Λ' p κ red s t φ)
    (h1 : ExistsCommonChartRefinement (Vp := Vp) (κ := κ) (red := red) (s := s) (t := t) (φ := φ) F)
    (hI : JacobianNormEqOneAtPoints (Vp := Vp) (t := t) F) : JacobianNormIndependentOfCharts (Vp := Vp) (t := t) F := by
  intro hAC V W hV hW hWV P hP c₁ c₁' h₁ L₁ D₁ j₁ τ₁ c₂ c₂' h₂ L₂ D₂ j₂ τ₂ hA₁ hc₁ hD₁ hj₁ hA₂ hc₂ hD₂ hj₂
  have hWW := liesOver_refl W
  have hVV := liesOver_refl V
  have hPV := mem_boundaryPoints_of_liesOver hWV hP
  have cen1' : ∀ a ∈ c₁'.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha => hj₁.1 a ha
  have cen2' : ∀ a ∈ c₂'.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha => hj₂.1 a ha
  have cen1 : ∀ a ∈ c₁.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha => cen1' a (hA₁ ha)
  have cen2 : ∀ a ∈ c₂.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha => cen2' a (hA₂ ha)
  obtain ⟨c₃', m1, m2, M₁, M₂, j₃, τ₃, hAM1, hM1, hAM2, hM2, hj₃⟩ :=
    h1 hB hAC W W W W hW hW hW hW hWW hWW hWW P hP c₁' c₂' cen1' cen2'
  obtain ⟨c₃, k1, k2, K₁, K₂, j₃v, τ₃v, hAK1, hK1, hAK2, hK2, hj₃v⟩ :=
    h1 hB hAC W V V V hW hV hV hV hWV hVV hVV P hP c₁ c₂ cen1 cen2
  have cen3 : ∀ a ∈ c₃.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha => hj₃v.1 a ha
  have cen3' : ∀ a ∈ c₃'.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha => hj₃.1 a ha
  obtain ⟨c₄', q, m3, Q, M₃, j₄, τ₄, hAQ, hQ, hAM3, hM3, hj₄⟩ :=
    h1 hB hAC W W V W hW hW hV hW hWW hWV hWW P hP c₃ c₃' cen3 cen3'
  obtain ⟨Dq, hDq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.exists_isJacobianElement Vp c₃ c₄' q Q
  rw [untiltNorm_jacobian_eq_of_common_refinement Vp t F hAC hI hV hW hP hPV c₁ c₁' h₁ L₁ D₁ hA₁ hc₁ hD₁ hj₁ c₃' m1 M₁ hAM1 hM1 c₃ k1 K₁ hAK1 hK1 c₄' q Q
      hAQ hQ m3 M₃ hAM3 hM3 Dq hDq hj₄,
    untiltNorm_jacobian_eq_of_common_refinement Vp t F hAC hI hV hW hP hPV c₂ c₂' h₂ L₂ D₂ hA₂ hc₂ hD₂ hj₂ c₃' m2 M₂ hAM2 hM2 c₃ k2 K₂ hAK2 hK2 c₄' q Q
      hAQ hQ m3 M₃ hAM3 hM3 Dq hDq hj₄]
end

end JacobianNormOne
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
