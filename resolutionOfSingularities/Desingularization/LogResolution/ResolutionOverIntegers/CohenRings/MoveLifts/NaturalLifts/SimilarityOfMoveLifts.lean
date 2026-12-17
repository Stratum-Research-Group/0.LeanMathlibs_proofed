import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.DefiningEquationNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedToChartExpansionData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

namespace TwistedMoveLift

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}
variable {F₀ : InvertibleBoundaryVariety k K 0 p tt} {N l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'} {r' : ℕ} {R : Subalgebra k K'}

theorem isChartLift_baseChart_comp (D : LocalExpansionDataOnChartAt p F₀ N X' V Vp r' R) {P : UntiltPoint Vp k K' tt} {j : D.c.S →+* WittVector p O}
    {τ : Fin D.c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') P j τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.cB (IsScalarTower.toAlgHom k K K') P (j.comp D.B.L.Φ) (fun i => ∏ l, τ l ^ D.B.L.a i l) :=
  MoveMonomialValuation.isChartLift_base_of_isLift D.c D.cB D.B.L.Φ D.hΦ hL (MoveBallIsometry.isLift_comp_logLift Vp D.B.L hL.2.1)

theorem sub_teichmuller_mem_span_of_isTiltAt (hC : UntiltFieldIsValued Vp) {π : IdealSheaf k K'} {U : PointSpace k K'} {c : ZariskiChart p π U} {Q : UntiltPoint Vp k K' tt}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K') Q j τ) {s : c.S} {f : K'}
    (hs : ∃ a' : c.A, (a' : K') = f ∧ c.fch.ι a' = Ideal.Quotient.mk _ s) {b : O} (ht : IsTiltAt Q f b) :
    j s - WittVector.teichmuller p b ∈ Ideal.span {Q.ξ} := by
  haveI : IsDomain (UntiltRing Vp Q.ξ) := (hC Q.ξ Q.dist).2.1
  obtain ⟨a', hs, hι⟩ := hs
  obtain ⟨h, e⟩ := hL.2.2 a' s hι.symm
  obtain ⟨h', e'⟩ := ht
  have ee : algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (j s)) =
      algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b)) := by
    rw [e, ← e']; congr 1; exact Subtype.ext hs
  exact Ideal.Quotient.eq.1 (IsFractionRing.injective _ _ ee)

theorem isSimilar_twisted_of_isMoveLift (hC : UntiltFieldIsValued Vp) (D : LocalExpansionDataOnChartAt p F₀ N X' V Vp r' R) {P Q Q₀ : UntiltPoint Vp k K' tt}
    {jP jQ jQ₀ : D.c.S →+* WittVector p O} {τP τQ : Fin D.c.n → O} (hChartLiftP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') P jP τP)
    (hLQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') Q jQ τQ) (hLQ₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') Q₀ jQ₀ τQ)
    (hτ : Vp.v (∏ i, τQ i ^ D.c.C.α i) = Vp.v (∏ i, τP i ^ D.c.C.α i)) (hξ : Q₀.ξ = Q.ξ)
    (htw : ∀ sB, jQ₀ (D.B.L.Φ sB) - jQ (D.B.L.Φ sB) ∈ Ideal.span {Q.ξ})
    (vb : Fin l → O) (htP : ∀ a, IsTiltAt P (X'.v a) (vb a)) (htQ : ∀ a, IsTiltAt Q₀ (X'.v a) (vb a))
    {β : Fin D.cB.n → O} {jβ : D.cB.S →+* WittVector p O} (hmv : IsMoveLift Vp D.cB.C N (jP.comp D.B.L.Φ) β jβ)
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp D.cB.C (jP.comp D.B.L.Φ) (jQ.comp D.B.L.Φ))
    (hLβ : IsLift Vp D.cB.C jβ (fun i => ∏ l, τP l ^ D.B.L.a i l))
    (hrel : ∀ i, jβ (D.cB.C.coord i) - (jQ.comp D.B.L.Φ) (D.cB.C.coord i) ∈ Ideal.span {Q.ξ}) :
    IsSimilar Vp D.cB.C N jβ (jQ₀.comp D.B.L.Φ) (fun a => jP (D.B.v a)) (fun a => jQ₀ (D.B.v a))
      (Vp.v (∏ i, τP i ^ D.c.C.α i)) := by
  have hLB₀ := isChartLift_baseChart_comp D hLQ₀
  have hD₀ : IsDistinguished Vp ((jQ₀.comp D.B.L.Φ) (D.cB.C.definingEquation p)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ D.cB.C _ _ hLB₀.2.1
  have hsp₀ : Ideal.span {(jQ₀.comp D.B.L.Φ) (D.cB.C.definingEquation p)} = Ideal.span {Q.ξ} := by
    rw [span_definingEquation_eq_span_untiltGenerator hC hLB₀, hξ]
  obtain ⟨-, -, -, -, hzero, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD₀
  refine ⟨?_, ?_, fun a => ?_⟩
  · exact ClosedMoveSupremum.isNear_trans (ClosedMoveSupremum.isNear_symm_of_isLift (isChartLift_baseChart_comp D hChartLiftP).2.1 hLβ hmv.1)
      (ClosedMoveSupremum.isNear_trans hsc (isNear_of_sub_mem_span_definingEquation Vp fun sB => by rw [hsp₀]; exact htw sB))
  · refine Finset.sup_le fun i _ => ?_
    have h0 : untiltNorm Vp ((jQ₀.comp D.B.L.Φ) (D.cB.C.definingEquation p))
        ((jQ₀.comp D.B.L.Φ) (D.cB.C.coord i) - jβ (D.cB.C.coord i)) = 0 := by
      rw [hzero, hsp₀]
      have e : (jQ₀.comp D.B.L.Φ) (D.cB.C.coord i) - jβ (D.cB.C.coord i) =
          (jQ₀ (D.B.L.Φ (D.cB.C.coord i)) - jQ (D.B.L.Φ (D.cB.C.coord i))) -
            (jβ (D.cB.C.coord i) - (jQ.comp D.B.L.Φ) (D.cB.C.coord i)) := by
        simp only [RingHom.comp_apply]; ring
      rw [e]; exact Ideal.sub_mem _ (htw _) (hrel i)
    rw [h0, zero_div]; exact zero_le
  · obtain ⟨m, w, hw, hg⟩ := SimilarityReduction.exists_var_eq_teichmuller_mul_unit Vp D.B D.mono hChartLiftP.2.1 a
    have hQa : jQ₀ (D.B.v a) - WittVector.teichmuller p (vb a) ∈
        Ideal.span {(jQ₀.comp D.B.L.Φ) (D.cB.C.definingEquation p)} := by
      rw [hsp₀, ← hξ]; exact sub_teichmuller_mem_span_of_isTiltAt hC hLQ₀ (D.hv a) (htQ a)
    have hPa : jP (D.B.v a) - WittVector.teichmuller p (vb a) ∈ Ideal.span {P.ξ} :=
      sub_teichmuller_mem_span_of_isTiltAt hC hChartLiftP (D.hv a) (htP a)
    have hFFP : jP (D.c.C.definingEquation p) ∈ Ideal.span {P.ξ} := by
      rw [← span_definingEquation_eq_span_untiltGenerator hC hChartLiftP]; exact Ideal.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hFFP
    have hcu : IsUnit c := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd Vp _ _ c P.dist
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp D.c.n D.c.S D.c.C jP τP hChartLiftP.2.1) hc
    obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD₀
    have hFF0 : jQ₀ (D.c.C.definingEquation p) ∈ Ideal.span {(jQ₀.comp D.B.L.Φ) (D.cB.C.definingEquation p)} := by
      rw [hsp₀, ← hξ, ← span_definingEquation_eq_span_untiltGenerator hC hLQ₀]; exact Ideal.mem_span_singleton_self _
    have hξP : untiltNorm Vp ((jQ₀.comp D.B.L.Φ) (D.cB.C.definingEquation p)) P.ξ ≤ Vp.v (∏ i, τP i ^ D.c.C.α i) := by
      have h1 := untiltNorm_definingEquation_le Vp D.c.C hD₀ hLQ₀.2.1 hChartLiftP.2.1 hFF0 hτ.le le_rfl
      rw [hc, hmul, hunit c hcu, mul_one] at h1
      exact h1
    exact untiltNorm_sub_le_of_sub_teichmuller_mem_span Vp hD₀ P.dist hw hg hQa hPa hξP

theorem isNear_and_chartDistance_le_of_isSimilar (hAC : MonicPolynomialsHaveRoots Vp) (hN : 1 ≤ N) (D : LocalExpansionDataOnChartAt p F₀ N X' V Vp r' R) {P Q₀ : UntiltPoint Vp k K' tt}
    {jP jQ₀ : D.c.S →+* WittVector p O} {τP τQ : Fin D.c.n → O} (hChartLiftP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') P jP τP)
    (hLQ₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') Q₀ jQ₀ τQ)
    (hτ : Vp.v (∏ i, τQ i ^ D.c.C.α i) = Vp.v (∏ i, τP i ^ D.c.C.α i))
    {β : Fin D.cB.n → O} (hβ : ∀ b, Vp.v (β b) ≤ 1) {jβ : D.cB.S →+* WittVector p O}
    (hmv : IsMoveLift Vp D.cB.C N (jP.comp D.B.L.Φ) β jβ)
    (hS : IsSimilar Vp D.cB.C N jβ (jQ₀.comp D.B.L.Φ) (fun a => jP (D.B.v a)) (fun a => jQ₀ (D.B.v a))
      (Vp.v (∏ i, τP i ^ D.c.C.α i)))
    {jQ₁ : D.c.S →+* WittVector p O} {τQ₁ : Fin D.c.n → O} (hL₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp D.c.C jQ₁ τQ₁)
    (hS₁ : IsSimilar Vp D.cB.C N jβ (jQ₁.comp D.B.L.Φ) (fun a => jP (D.B.v a)) (fun a => jQ₁ (D.B.v a))
      (Vp.v (∏ i, τP i ^ D.c.C.α i))) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp D.c.C jQ₀ jQ₁ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.c.C jQ₀ jQ₁ ≤ Vp.v (∏ i, τP i ^ D.c.C.α i) := by
  have hπ1 : Vp.v (∏ i, τP i ^ D.c.C.α i) < 1 := hChartLiftP.2.1.2.2
  have hLβ := isLift_of_isMoveLift Vp D.cB.C hN (MoveBallIsometry.isLift_comp_logLift Vp D.B.L hChartLiftP.2.1) hβ hmv
  have hLQ₀B := MoveBallIsometry.isLift_comp_logLift Vp D.B.L hLQ₀.2.1
  have hL₁B := MoveBallIsometry.isLift_comp_logLift Vp D.B.L hL₁
  have hgP := fun a => SimilarityReduction.exists_var_eq_teichmuller_mul_unit Vp D.B D.mono hChartLiftP.2.1 a
  have hgQ₀ := fun a => SimilarityReduction.exists_var_eq_teichmuller_mul_unit Vp D.B D.mono hLQ₀.2.1 a
  have hsym := SimilarityReduction.isSimilar_symm Vp D.cB.C N hAC hπ1 hLβ hLQ₀B hgP hgQ₀ hS
  have htr := SimilarityReduction.isSimilar_trans Vp D.cB.C N hAC hπ1 hLQ₀B hLβ hL₁B hgQ₀ hgP hsym hS₁
  have h := D.rigid hAC jQ₀ jQ₁ τQ τQ₁ hLQ₀.2.1 hL₁
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp D.c.n D.c.S D.c.C jQ₀ τQ hLQ₀.2.1)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp D.c.n D.c.S D.c.C jQ₁ τQ₁ hL₁)
    (by rw [hτ]; exact htr)
  rw [hτ] at h
  exact h

end

end TwistedMoveLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
