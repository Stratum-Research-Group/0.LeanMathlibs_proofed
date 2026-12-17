import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialDominationOfConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogStepPreservation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.MonomialBridgeEquality
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltPointsLiesOver
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor dominatingPart)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
universe u

namespace LongTowerPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower

theorem dominatedByMonomialsOfConstOnUnitBall_of_frobeniusLiftBase {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : k →+* κ} {e mt : ℕ} {sb : Fin e → k} {t : Fin mt → k} {φ : k →+* k} (hBR : FrobeniusLiftBase k p κ red sb t φ)
    (hM2 : MonomialNormOnUnitBall.MonomialNormLeSupOnUnitBall k p κ red sb t φ) {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (hAC : MonicPolynomialsHaveRoots V) (hBoundedSeminormsPullback : BoundedSeminormsArePullbacks V κ) : TorusFrameHypotheses.DominatedByMonomialsOfConstOnUnitBallOfPrincipalBoundary k V t :=
  dominatedByMonomialsOfConstOnUnitBallOfPrincipalBoundary hBR V hAC hBoundedSeminormsPullback hM2

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb mt : ℕ} (sb : Fin eb → k) (t : Fin mt → k) (φ : k →+* k)

theorem equalisationAtEveryLevel_of_hasStableExtension (hFN : FiniteNormalization k) (hM2 : MonomialNormOnUnitBall.MonomialNormLeSupOnUnitBall k p κ red sb t φ) (hG1 : LogStepPreservation.HasStableExtensionOnRadiusTorsor k p κ red sb t φ)
    (hEQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints k t) : LogStepPreservation.EqualisationAtEveryLevel k p κ red sb t φ := by
  classical
  intro hBR K _ _ _ O _ _ _ V B T hG hGV hBO i r₀ D n Vc Wl S hVc hWl hS
  have := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K) : FaithfulSMul k D.K₂)
  have hg1 := hG1 hBR K O V B T hG hGV hBO i r₀ D
  have hBEX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V t D.X2.F := hGV.2.2.2.2 (i+1) D.K₂ D.X2
  have hsc := BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR) hBO.2.1 D.X2
  have hPS := dominatedByMonomialsOfConstOnUnitBall_of_frobeniusLiftBase hBR hM2 V hGV.1 hGV.2.1 D.K₂ (i+1) D.X2.F (D.X2.pEq.trans hBO.1) hsc
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR) (fun R hR => (B.snc R hR).2) D.X2)
  have hext : ∀ W, LogStepPreservation.IsEquivariantSncDomain D V t W → W.Nonempty →
      ∃ s, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (RadiusTorsorTower.IsTorsorStableOn D V t) s ∧ IsOpenSubspace W (normalizedBlowup D.X2.F.X s) := fun W hW hne =>
    hg1 hGV.1 hGV.2.1 hBEX W hW.1.choose hW.1.choose_spec.1 hW.1.choose_spec.2 hne hW.2.1
      (fun R hR => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isLogRegular_of_isStrictNormalCrossingsPrincipal (hW.2.2.1 R hR)) hW.2.2.2
  have hone : ∀ W, LogStepPreservation.IsEquivariantSncDomain D V t W → ∃ mm, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.IsRegularLogBlowupStep D.X2.F W (normalizedBlowup W mm) mm ∧
      ∀ R ∈ normalizedBlowup W mm, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal D.X2.F) R := by
    intro W hW
    by_cases hne : W.Nonempty
    · obtain ⟨s, hs, hWo⟩ := hext W hW hne
      obtain ⟨Vst, hmm, -, -⟩ := hEQ D.K₂ (i+1) D.X2.F hsc 0 (fun _ => s) (fun _ => W)
        (fun _ => ⟨hs.1, hWo, hne, hW.2.1, hW.2.2.1⟩)
      obtain ⟨mm, h1, h2, h3, h4, h5⟩ := hmm 0
      exact ⟨mm, ⟨h1, h2, h3, rfl⟩, h4 ▸ h5⟩
    · refine ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt, ?_, ?_⟩
      · rw [Set.not_nonempty_iff_eq_empty.1 hne]
        exact ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty.isCoherentIdeal_empty _, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty.isHomogeneousIdeal_empty _ _, fun _ h => h.elim, rfl⟩
      · rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty.normalizedBlowup_eq_empty hne]; exact fun _ h => h.elim
  have hps : ∀ (W : PointSpace k D.K₂) (s₀ s : IdealSheaf k D.K₂), LogStepPreservation.IsEquivariantSncDomain D V t W → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (RadiusTorsorTower.IsTorsorStableOn D V t) s₀ →
      IsOpenSubspace Vc (normalizedBlowup D.X2.F.X s₀) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (RadiusTorsorTower.IsTorsorStableOn D V t) s → IsOpenSubspace W (normalizedBlowup D.X2.F.X s) →
      ∀ w₂, w₂ ∈ D.X2.F.normSphere → (∃ R ∈ Vc, w₂.IsCentredAt R) → (∃ R ∈ W, w₂.IsCentredAt R) → LogStepPreservation.IsMutuallyConstant D V t Vc W w₂ →
        IsDominatedByMonomials D.X2.F s₀ s w₂ ∧ IsDominatedByMonomials D.X2.F s s₀ w₂ := by
    intro W s₀ s hW hs₀ hVo hs hWo w₂ hw hc0 hcl hmut
    obtain ⟨P, hP⟩ := hBEX w₂ ⟨hw.1, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.idealNorm_boundaryIdeal_lt_one hw⟩
    obtain ⟨hP0, hPl, hJ⟩ := hmut P hP
    have hpr : ∀ u, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (RadiusTorsorTower.IsTorsorStableOn D V t) u → ∀ R ∈ normalizedBlowup D.X2.F.X u,
        IsPrincipalAt (pullback D.X2.F.X u) R := fun u ht => ((BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hBR hFN).var D.X2.F.var ht.1.1).2.2.1
    refine ⟨hPS s₀ s Vc w₂ P hs₀.1 hs.1 hVo hVc.2.2.1 hw hc0 hP hP0
      ((hJ s hs.1 hs.2).1 (fun R hR => hpr s hs R (hWo.1 hR))),
      hPS s s₀ W w₂ P hs.1 hs₀.1 hWo hW.2.2.1 hw hcl hP hPl
      ((hJ s₀ hs₀.1 hs₀.2).2 (fun R hR => hpr s₀ hs₀ R (hVo.1 hR)))⟩
  by_cases hne0 : ¬ Vc.Nonempty
  · obtain ⟨mm₀, hm0⟩ := hone Vc hVc
    choose mm hmm using fun l => hone (Wl l) (hWl l)
    refine ⟨mm₀, mm, fun _ => ∅, hm0, hmm, fun l => ⟨⟨Set.empty_subset _, fun _ h => h.elim⟩,
      ⟨Set.empty_subset _, fun _ h => h.elim⟩, fun _ h => h.elim, fun w₂ hw => ?_⟩⟩
    obtain ⟨R, hR, -⟩ := (hS l w₂ hw).2.1
    exact (hne0 ⟨R, hR⟩).elim
  push Not at hne0
  obtain ⟨s₀, hs₀, hVo⟩ := hext Vc hVc hne0
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty ({l : Fin n // (Wl l).Nonempty} ≃ Fin m) :=
    ⟨_, ⟨Finite.equivFin _⟩⟩
  have hsl : ∀ l : {l : Fin n // (Wl l).Nonempty},
      ∃ s, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (RadiusTorsorTower.IsTorsorStableOn D V t) s ∧ IsOpenSubspace (Wl l.1) (normalizedBlowup D.X2.F.X s) := fun l => hext _ (hWl l.1) l.2
  choose sL hsL using hsl
  obtain ⟨Vs, hVs0, hVsS⟩ : ∃ Vs : Fin (m+1) → PointSpace k D.K₂, Vs 0 = Vc ∧ ∀ a, Vs a.succ = Wl (e.symm a).1 :=
    ⟨Fin.cons Vc (fun a => Wl (e.symm a).1), Fin.cons_zero _ _, fun a => Fin.cons_succ _ _ a⟩
  obtain ⟨Is, hIs0, hIsS⟩ : ∃ Is : Fin (m+1) → IdealSheaf k D.K₂, Is 0 = s₀ ∧ ∀ a, Is a.succ = sL (e.symm a) :=
    ⟨Fin.cons s₀ (fun a => sL (e.symm a)), Fin.cons_zero _ _, fun a => Fin.cons_succ _ _ a⟩
  have hin : ∀ j, D.X2.F.IsAdmissibleIdeal D.X2.F.X (Is j) ∧ IsOpenSubspace (Vs j) (normalizedBlowup D.X2.F.X (Is j)) ∧ (Vs j).Nonempty ∧
      D.X2.F.G.IsCoveredByHomogeneousCharts (Vs j) ∧ ∀ R ∈ Vs j, IsStrictNormalCrossingsPrincipal (pullback D.X2.F.X D.X2.F.π) R := by
    intro j
    refine Fin.cases ?_ (fun a => ?_) j
    · rw [hVs0, hIs0]; exact ⟨hs₀.1, hVo, hne0, hVc.2.1, hVc.2.2.1⟩
    · rw [hVsS, hIsS]
      exact ⟨(hsL _).1.1, (hsL _).2, (e.symm a).2, (hWl _).2.1, (hWl _).2.2.1⟩
  obtain ⟨Vst, hmm, hcom, hcen⟩ := hEQ D.K₂ (i+1) D.X2.F hsc m Is Vs hin
  choose mmF hmmF using hmm
  obtain ⟨h01, h02, h03, h04, h05⟩ := hmmF 0
  rw [hVs0] at h01 h02 h03 h04
  have hsucc : ∀ l (h : (Wl l).Nonempty), Vs (e ⟨l, h⟩).succ = Wl l ∧ Is (e ⟨l, h⟩).succ = sL ⟨l, h⟩ := by
    intro l h
    rw [hVsS, hIsS, Equiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩
  refine ⟨mmF 0, fun l => if h : (Wl l).Nonempty then mmF (e ⟨l, h⟩).succ else Classical.choose (hone (Wl l) (hWl l)),
    fun l => if h : (Wl l).Nonempty then Vst 0 ∩ Vst (e ⟨l, h⟩).succ else ∅,
    ⟨⟨h01, h02, h03, rfl⟩, fun R hR => h05 R (h04 ▸ hR)⟩, fun l => ?_, fun l => ?_⟩
  · by_cases h : (Wl l).Nonempty
    · simp only [dif_pos h]
      obtain ⟨a1, a2, a3, a4, a5⟩ := hmmF (e ⟨l, h⟩).succ
      rw [(hsucc l h).1] at a1 a2 a3 a4
      exact ⟨⟨a1, a2, a3, rfl⟩, fun R hR => a5 R (a4 ▸ hR)⟩
    · simp only [dif_neg h]
      exact Classical.choose_spec (hone (Wl l) (hWl l))
  · by_cases h : (Wl l).Nonempty
    · simp only [dif_pos h]
      obtain ⟨-, -, -, a4, -⟩ := hmmF (e ⟨l, h⟩).succ
      rw [(hsucc l h).1] at a4
      obtain ⟨c1, c2, c3⟩ := hcom (e ⟨l, h⟩).succ
      rw [← h04, ← a4]
      refine ⟨c1, c2, c3, fun w₂ hw => ?_⟩
      obtain ⟨hwL, ⟨R0, hR0, hc0⟩, ⟨Rl, hRl, hcl⟩, hmut⟩ := hS l w₂ hw
      obtain ⟨p1, p2⟩ := hps (Wl l) s₀ (sL ⟨l, h⟩) (hWl l) hs₀ hVo (hsL ⟨l, h⟩).1 (hsL ⟨l, h⟩).2 w₂ hwL ⟨R0, hR0, hc0⟩
        ⟨Rl, hRl, hcl⟩ hmut
      have ht0 : w₂ ∈ D.X2.F.tube (Vs 0) := by rw [hVs0]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.mem_tube_of_mem_normSphere hwL hR0 hc0
      have htl : w₂ ∈ D.X2.F.tube (Vs (e ⟨l, h⟩).succ) := by
        rw [(hsucc l h).1]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.mem_tube_of_mem_normSphere hwL hRl hcl
      exact hcen (e ⟨l, h⟩).succ w₂ hwL ht0 htl (by rw [hIs0, (hsucc l h).2]; exact p1)
        (by rw [hIs0, (hsucc l h).2]; exact p2)
    · simp only [dif_neg h]
      refine ⟨⟨Set.empty_subset _, fun _ h => h.elim⟩, ⟨Set.empty_subset _, fun _ h => h.elim⟩,
        fun _ h => h.elim, fun w₂ hw => ?_⟩
      obtain ⟨R, hR, -⟩ := (hS l w₂ hw).2.2.1
      exact (h ⟨R, hR⟩).elim

end LongTowerPrincipalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
