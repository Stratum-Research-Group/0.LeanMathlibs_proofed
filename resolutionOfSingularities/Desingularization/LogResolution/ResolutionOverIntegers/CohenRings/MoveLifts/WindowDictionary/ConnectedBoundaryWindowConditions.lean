import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ResolvingBlowupOfComponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BoundaryComponentGluing

universe u

namespace BoundaryComponentGluing

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem windowConditions_of_isBoundaryComponentDecomposition {j n : ℕ} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} {C : Fin n → PointSpace k K}
    {om : UntiltPointRel Vp k K tt} {T : IdealSheaf k K} (E : ComponentSetting F om W V T) (hB : ChartAxioms k) (hN : NormalizedBlowupProperties k) (hD : IsBoundaryComponentDecomposition F V C)
    (hinv : F.G.IsCoveredByHomogeneousCharts V) {stab : PointSpace k K → IdealSheaf k K → Prop} (hstab : ∀ i I, stab V I → stab (withoutOtherPieces V C i) I)
    (hc : ∀ i, WindowConditions F om stab (withoutOtherPieces V C i) T) : WindowConditions F om stab V T :=
  ⟨existsStableIdealOfBallSup_of_components E hD hinv hstab (fun i => (hc i).1), existsStableIdealDominatingPower_of_components E hD hinv (fun i => (hc i).2.1),
    existsStableBlowupOfNormRatio_of_components E hB hD hinv (fun i => (hc i).2.2.1), existsStableResolvingBlowup_of_components E hB hN hD hinv (fun i => (hc i).2.2.2)⟩

theorem windowConditions_of_isBoundaryNonemptyConnected (hC : UntiltFieldIsValued Vp) (hP : ValuativePointProperties k) (hM : ModelProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hB : ChartAxioms k)
    (hN : NormalizedBlowupProperties k) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ExistsBoundaryComponentDecomposition k) (hAC : MonicPolynomialsHaveRoots Vp) {j : ℕ} {F : EquivariantBoundaryVariety k K j} (hBall : BallRestrictsToOpen Vp tt F)
    {om : UntiltPointRel Vp k K tt} {stab : PointSpace k K → IdealSheaf k K → Prop} {eqv : PointSpace k K → Prop}
    (homc : ∀ V, eqv V → ∀ P ∈ boundaryPoints (Vp := Vp) (t := tt) F V, ∀ Q, om P Q → ∃ R ∈ V, IsCenter P R ∧ IsCenter Q R)
    (heqv : ∀ W V V', F.IsBlowupModel W → IsOpenSubspace V W → IsOpenSubspace V' V → eqv V → eqv V')
    (hstab : ∀ W V V' I, F.IsBlowupModel W → IsOpenSubspace V W → IsOpenSubspace V' V → eqv V → stab V I → stab V' I)
    (hcomp : ∀ V T r₀, WindowHypotheses (p := p) F eqv V T r₀ → IsBoundaryNonemptyConnected F V → WindowConditions F om stab V T) :
    ∀ V T r₀, WindowHypotheses (p := p) F eqv V T r₀ → WindowConditions F om stab V T := by
  intro V T r₀ hH
  obtain ⟨⟨W, hW, hVW⟩, hsnc, hinv, heq, hqp, hT, hTπ, hr⟩ := hH
  obtain ⟨n, C, hD⟩ := hZ K F W V hW hVW hinv
  have E : ComponentSetting F om W V T :=
    { hC := hC, hP := hP, hM := hM, hV := hV, hI := hI, hW := hW, hVW := hVW, snc := hsnc, ball := hBall,
      ac := hAC, omc := homc V heq,
      T1 := fun P hPt => by
        obtain ⟨⟨-, -, ⟨R, hR, hc⟩, -⟩, hlt⟩ := id hPt
        exact untiltIdealNorm_lt_one_of_pow_eq_boundaryIdeal hC hP hM hV hW hVW hT hTπ hlt hR hc }
  have hyp : ∀ i, WindowHypotheses (p := p) F eqv (withoutOtherPieces V C i) T r₀ := fun i =>
    ⟨⟨W, hW, isOpenSubspace_trans (hD.2.2.2 i).1 hVW⟩, fun R hR => hsnc R ((hD.2.2.2 i).1.1 hR), (hD.2.2.2 i).2.1,
      heqv W V _ hW hVW (hD.2.2.2 i).1 heq, hqp, isInvertibleMonomialIdeal_of_subset (hD.2.2.2 i).1.1 hT,
      fun R hR => hTπ R ((hD.2.2.2 i).1.1 hR), fun R hR => hr R ((hD.2.2.2 i).1.1 hR)⟩
  exact windowConditions_of_isBoundaryComponentDecomposition E hB hN hD hinv (fun i I hI => hstab W V _ I hW hVW (hD.2.2.2 i).1 heq hI)
    (fun i => hcomp _ T r₀ (hyp i) (hD.2.2.2 i).2.2)

theorem untiltTube_mono {j : ℕ} {F : EquivariantBoundaryVariety k K j} {A B : PointSpace k K} (h : A ⊆ B) {P : UntiltPoint Vp k K tt}
    (hP : P ∈ untiltTube (V := Vp) (t := tt) F A) : P ∈ untiltTube (V := Vp) (t := tt) F B := by
  obtain ⟨h1, h2, ⟨R, hR, hc⟩, h4⟩ := hP
  exact ⟨h1, h2, ⟨R, h hR, hc⟩, h4⟩

end
end BoundaryComponentGluing

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BoundaryComponentGluing

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def BallRestrictsToOpenOfBase : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (O : Type u) [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), F.p = p → BoundaryContainsParameters F t →
    (∀ R ∈ F.X, IsPrincipalAt F.π R) → BoundedSeminormsArePullbacks Vp κ → UntiltFieldIsValued Vp →
    Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp → BallRestrictsToOpen Vp t F

theorem windowConditionsOfConnectedBoundary_of_chartAxioms (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (hN : NormalizedBlowupProperties Λ)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ExistsBoundaryComponentDecomposition Λ) (hBall : BallRestrictsToOpenOfBase Λ p κ red s t φ) : WindowConditionsOfConnectedBoundaryOverBase Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N? l X' O _ _ _ Vp hpr hsc _ hAC hcomp
  have hC := hpr.2.2.2.1
  refine windowConditions_of_isBoundaryNonemptyConnected hC hP hM hV hI hB hN hZ hAC
    (hBall hW K' l X'.F O Vp (X'.pEq.trans F₀.pe) hsc (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hB F₀.pinv X') hpr.2.2.1 hC hpr.2.2.2.2) ?_ ?_ ?_ hcomp
  · intro V heq P hPt Q hmv
    obtain ⟨R, hR, hsg, -⟩ := heq.2 P hPt.1 Q hmv
    exact ⟨R, hR, hsg.1, hsg.2.1⟩
  · intro W V V' hW hVW hop heq
    refine ⟨fun R hR => heq.1 R (hop.1 hR), fun P hPt Q hmv => ?_⟩
    obtain ⟨R, hR, hsg, hm⟩ := heq.2 P (untiltTube_mono hop.1 hPt) Q hmv
    obtain ⟨R0, hR0, hc0⟩ := hPt.2.2.1
    have e : R = R0 := isCenter_unique hC hP (hM.var hW).1 (hVW.1 hR) (hVW.1 (hop.1 hR0)) hsg.1 hc0
    exact ⟨R, by rw [e]; exact hR0, hsg, hm⟩
  · intro W V V' I hW hVW hop heq hs
    obtain ⟨h1, h2, h3, h4⟩ := hs
    refine ⟨fun A hA hsub => h1 A hA (hsub.trans hop.1), fun A hA hi hsub => h2 A hA hi (hsub.trans hop.1),
      fun R hR => h3 R (hop.1 hR), fun P hPt Q hmv => ?_⟩
    obtain ⟨R, hR, hsg, -⟩ := heq.2 P (untiltTube_mono hop.1 hPt) Q hmv
    obtain ⟨R0, hR0, hc0⟩ := hPt.2.2.1
    have e : R = R0 := isCenter_unique hC hP (hM.var hW).1 (hVW.1 hR) (hVW.1 (hop.1 hR0)) hsg.1 hc0
    have hQ : ∃ R ∈ V', IsCenter Q R := ⟨R, by rw [e]; exact hR0, hsg.2.1⟩
    rw [untiltIdealNorm_eq_of_subset hC hP (hM.var hW).1 hop.1 hVW.1 hQ I, untiltIdealNorm_eq_of_subset hC hP (hM.var hW).1 hop.1 hVW.1 ⟨R0, hR0, hc0⟩ I]
    exact h4 P (untiltTube_mono hop.1 hPt) Q hmv

theorem windowConditionsOfConnectedBoundaryTorus_of_chartAxioms (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (hN : NormalizedBlowupProperties Λ)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ExistsBoundaryComponentDecomposition Λ) (hBall : BallRestrictsToOpenOfBase Λ p κ red s t φ) : WindowConditionsOfConnectedBoundaryTorus Λ p κ red s t φ := by
  intro hW K _ _ _ j F O _ _ _ Vp hS hC hR _ hAC hcomp
  refine windowConditions_of_isBoundaryNonemptyConnected hC hP hM hV hI hB hN hZ hAC (hBall hW K j F.toEquivariantBoundaryVariety O Vp F.pe F.algebraMap_mem_boundaryIdeal F.pinv hS hC hR) ?_ ?_ ?_ hcomp
  · intro V _ P _ Q hmv
    exact hmv.elim
  · intro _ _ _ _ _ _ _
    trivial
  · intro W V V' I hW hVW hop _ hs
    obtain ⟨h1, h2, h3⟩ := hs
    exact ⟨fun A hA hsub => h1 A hA (hsub.trans hop.1), fun A hA hi hsub => h2 A hA hi (hsub.trans hop.1),
      fun R hR => h3 R (hop.1 hR)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
