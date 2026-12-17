import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BallCoordinateLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

universe u w

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem isLift_and_isNear_of_valuation_lt_one (V : PerfectCompleteValuation p O) {hCN : AdicCompletionNoetherian.{w}} {C : StrictLogChart p n S} {γ : Fin n → ℕ}
    {τ : S →+* O} {β : Fin n → O}
    {τ1 : completedBallRing C γ →+* O} {jτ : S →+* WittVector p O} {jτ1 : completedBallRing C γ →+* WittVector p O}
    (ht : IsTiltPoint V C τ)
    (hj : IsTeichmullerLift C τ jτ) (hk : ∀ s, τ1 (baseToCompletion C γ s) = τ s) (hb : ∀ i, τ1 (ballCoordinate C γ i) = β i)
    (hj1 : IsTeichmullerLift (completionChart hCN C γ) τ1 jτ1) (h1 : V.v (τ (logMonomial C γ)) < 1) :
    IsLift V C (jτ1.comp (shiftMap hCN C γ)) (fun i => τ (C.coord i)) ∧ IsDistinguished V ((jτ1.comp (shiftMap hCN C γ)) (C.definingEquation p)) ∧
      IsNear V C jτ (jτ1.comp (shiftMap hCN C γ)) ∧ chartDistance V C jτ (jτ1.comp (shiftMap hCN C γ)) ≤ V.v (τ (logMonomial C γ)) := by
  have hsmall : ∀ i, V.v (τ (logMonomial C γ) * β i) ≤ V.v (τ (logMonomial C γ)) := fun i => by
    rw [map_mul]; exact mul_le_of_le_one_right zero_le (V.le_one _)
  have ht1 : IsTiltPoint V (completionChart hCN C γ) τ1 := by unfold IsTiltPoint; rw [monomialValue_extendedChart hk]; exact ht
  have hD : IsDistinguished V ((jτ1.comp (shiftMap hCN C γ)) (C.definingEquation p)) := by
    have h := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V (n + n) (completedBallRing C γ)) (completionChart hCN C γ) τ1 jτ1 ht1 hj1).2
    rwa [extendedChart_definingEquation] at h
  refine ⟨⟨fun i hi => ⟨1 + WittVector.teichmuller p (τ (logMonomial C γ) * β i),
      Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.isUnit_one_add_teichmuller V _ (lt_of_le_of_lt (hsmall i) h1), ?_⟩, ht.1, ht.2⟩, hD, ?_, ?_⟩
  · rw [RingHom.comp_apply, lift_shift_coordinate hk hb hj1 hj, StrictLogChart.logFactor, if_pos hi, hj.2]
    ring
  · refine ⟨τ (logMonomial C γ), h1, fun s => ?_⟩
    have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {(jτ1.comp (shiftMap hCN C γ)) (C.definingEquation p)}))
      (lift_shift_sub_mem_span hk hj1 hj s)
    rw [Ideal.map_span, Set.image_singleton, map_sub] at h2
    exact h2
  · have hN := (ChartDistanceProperties.untiltNormIsValuation V) _ hD
    apply Finset.sup_le
    intro i _
    simp only [RingHom.comp_apply] at hN ⊢
    rw [lift_shift_coordinate hk hb hj1 hj, add_sub_cancel_left, lift_logUnit_eq_teichmuller hj, hN.2.1, hN.1, hN.1]
    apply div_le_of_le_mul₀ zero_le zero_le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hsmall i) zero_le

theorem isDistinguished_prime (V : PerfectCompleteValuation p O) : IsDistinguished V (p : WittVector p O) :=
  ⟨0, 1, by rw [map_zero]; exact zero_lt_one, isUnit_one, by rw [WittVector.teichmuller_zero, zero_add, mul_one]⟩

theorem exists_ballCoordinates_span_eq_of_near (V : PerfectCompleteValuation p O) (hac : MonicPolynomialsHaveRoots V) (hBO : BallPointSurjective V n S) {hCN : AdicCompletionNoetherian.{w}}
    {C : StrictLogChart p n S} {γ : Fin n → ℕ} {τ : S →+* O} {jτ : S →+* WittVector p O}
    (ht : IsTiltPoint V C τ) (hj : IsTeichmullerLift C τ jτ)
    (h0 : τ (logMonomial C γ) ≠ 0) (h1 : V.v (τ (logMonomial C γ)) < 1) {j' : S →+* WittVector p O} {τ₀' : Fin n → O}
    (hL' : IsLift V C j' τ₀') (hIsNear : IsNear V C jτ j') (hd : chartDistance V C jτ j' ≤ V.v (τ (logMonomial C γ))) :
    ∃ β : Fin n → O, ∀ (τ1 : completedBallRing C γ →+* O) (jτ1 : completedBallRing C γ →+* WittVector p O), (∀ s, τ1 (baseToCompletion C γ s) = τ s) →
      (∀ i, τ1 (ballCoordinate C γ i) = β i) → IsTeichmullerLift (completionChart hCN C γ) τ1 jτ1 →
      Ideal.span {jτ1 (shiftMap hCN C γ (C.definingEquation p))} = Ideal.span {j' (C.definingEquation p)} ∧
        ∀ s, j' s - jτ1 (shiftMap hCN C γ s) ∈ Ideal.span {j' (C.definingEquation p)} := by
  obtain ⟨⟨J, hJ⟩, -⟩ := existsUniqueFormalExpansionMap (p := p) (O := O) n S C jτ
  have hL : IsLift V C jτ (fun i => τ (C.coord i)) := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V n S) C τ jτ ht hj).1
  obtain ⟨ε, ψ, hψ, hspan, hcong⟩ := hBO hac C jτ j' _ τ₀' J hL hL' hJ hIsNear (lt_of_le_of_lt hd h1)
  have hdV : chartDistance V C jτ j' = ballRadius V ε := by
    rw [UntiltNormEstimates.chartDistance_congr V C jτ j' (ψ.toRingHom.comp J) hspan hcong]
    exact ((ballPointIsLiftWithDistEqRadius V n S) C jτ _ J ε ψ hL hJ hψ).2
  have hr : ballRadius V ε ≤ V.v (τ (logMonomial C γ)) := hdV ▸ hd
  have hε : ∀ i, V.v (ε i) ≤ V.v (τ (logMonomial C γ)) := fun i =>
    (Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i)).trans hr
  choose β hβ using fun i => V.dvd_of_le (ε i) (τ (logMonomial C γ)) (hε i)
  refine ⟨β, fun τ1 jτ1 hk hb hj1 => ?_⟩
  have hsub := lift_shift_sub_mem_span hk hj1 hj
  have hpsi : ∀ s, ψ (J s) - jτ s ∈ Ideal.span {WittVector.teichmuller p (τ (logMonomial C γ))} := by
    intro s
    have hf : MvPowerSeries.constantCoeff (J s - algebraMap (WittVector p O)
        (MvPowerSeries (Fin n) (WittVector p O)) (jτ s)) = 0 := by
      rw [map_sub, hJ.1 s, ← MvPowerSeries.c_eq_algebraMap]
      simp
    have h := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_of_isOpenUnitBallPoint V _ hf ε ψ hψ _ hε
    rwa [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h
  set ϖ := τ (logMonomial C γ)
  have hI : Ideal.span ({WittVector.teichmuller p ϖ, (p : WittVector p O)} : Set (WittVector p O)) ≤
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := by
    rw [Set.pair_comm]
  have hT := FormallyEtaleTargets.formalEtaleTarget_wittVector V (isDistinguished_prime V) ϖ ϖ h0 h1 hI
  have hsm : Ideal.span {WittVector.teichmuller p ϖ} ≤
      Ideal.span ({WittVector.teichmuller p ϖ, (p : WittVector p O)} : Set (WittVector p O)) :=
    Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have heq : ψ.toRingHom.comp J = jτ1.comp (shiftMap hCN C γ) := by
    obtain ⟨_, _, huniq⟩ := chartLiftsUniquely (p := p) n S C (WittVector p O) _ _ hT
      ((jτ1.comp (shiftMap hCN C γ)).comp C.τ) ((Ideal.Quotient.mk _).comp jτ) (by
        refine RingHom.ext fun r => ?_
        simp only [RingHom.coe_comp, Function.comp_apply]
        rw [Ideal.Quotient.eq, ← neg_mem_iff, neg_sub]
        exact hsm (hsub _))
    refine (huniq _ ⟨?_, ?_⟩).trans (huniq _ ⟨rfl, ?_⟩).symm
    · apply MvPolynomial.ringHom_ext
      · intro z; simp
      · intro i
        simp only [RingHom.coe_comp, Function.comp_apply]
        rw [show C.τ (MvPolynomial.X i) = C.coord i from rfl]
        have e1 := UntiltNormEstimates.comp_formalExpansionMap_coord_eq C jτ J hJ ψ hψ i
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [e1, lift_shift_coordinate hk hb hj1 hj, hβ i]
    · ext s
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [Ideal.Quotient.eq]
      exact hsm (hpsi s)
    · ext s
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [Ideal.Quotient.eq]
      exact hsm (hsub s)
  have e : ∀ s, jτ1 (shiftMap hCN C γ s) = ψ (J s) := fun s => (congrArg (fun f => f s) heq).symm
  refine ⟨?_, fun s => ?_⟩
  · rw [e]; exact hspan
  · rw [e]; exact hcong s

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
