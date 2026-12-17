import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.AdicApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

universe u w

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem lift_gammaMonomial_eq_teichmuller {C : StrictLogChart p n S} {τ : S →+* O} {jτ : S →+* WittVector p O} (hj : IsTeichmullerLift C τ jτ)
    (γ : Fin n → ℕ) :
    jτ (logMonomial C γ) = WittVector.teichmuller p (τ (logMonomial C γ)) := by
  simp only [logMonomial, map_prod, map_pow, hj.2]

theorem lift_logUnit_eq_teichmuller {C : StrictLogChart p n S} {τ : S →+* O} {jτ : S →+* WittVector p O} (hj : IsTeichmullerLift C τ jτ)
    (i : Fin n) :
    jτ (C.logFactor i) = WittVector.teichmuller p (τ (C.logFactor i)) := by
  unfold StrictLogChart.logFactor
  split_ifs
  · exact hj.2 i
  · simp

theorem constantCoeff_apply_of_comp_eq {τ : S →+* O} {j : S →+* WittVector p O} (h : WittVector.constantCoeff.comp j = τ)
    (s : S) :
    WittVector.constantCoeff (j s) = τ s := congrArg (fun f => f s) h

variable {hCN : AdicCompletionNoetherian.{w}} {C : StrictLogChart p n S} {γ : Fin n → ℕ} {τ : S →+* O} {β : Fin n → O}
  {τ1 : completedBallRing C γ →+* O}

theorem lift_comp_canonicalMap_eq {jτ : S →+* WittVector p O} {jτ1 : completedBallRing C γ →+* WittVector p O}
    (hk : ∀ s, τ1 (baseToCompletion C γ s) = τ s)
    (hj1 : IsTeichmullerLift (completionChart hCN C γ) τ1 jτ1) (hj : IsTeichmullerLift C τ jτ) : jτ1.comp (baseToCompletion C γ) = jτ := by
  refine (existsUniqueTeichmullerLift (p := p) (O := O) n S C τ).unique ⟨?_, fun i => ?_⟩ hj
  · ext s
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [constantCoeff_apply_of_comp_eq hj1.1, hk]
  · simp only [RingHom.coe_comp, Function.comp_apply]
    rw [← extendedChart_coordinate_castAdd hCN C γ i, hj1.2, extendedChart_coordinate_castAdd, hk]

theorem lift_ballCoordinate_eq_teichmuller {jτ1 : completedBallRing C γ →+* WittVector p O} (hb : ∀ i, τ1 (ballCoordinate C γ i) = β i)
    (hj1 : IsTeichmullerLift (completionChart hCN C γ) τ1 jτ1)
    (i : Fin n) : jτ1 (ballCoordinate C γ i) = WittVector.teichmuller p (β i) := by
  rw [← extendedChart_coordinate_natAdd hCN C γ i, hj1.2, extendedChart_coordinate_natAdd, hb]

theorem lift_shift_coordinate {jτ : S →+* WittVector p O} {jτ1 : completedBallRing C γ →+* WittVector p O}
    (hk : ∀ s, τ1 (baseToCompletion C γ s) = τ s)
    (hb : ∀ i, τ1 (ballCoordinate C γ i) = β i) (hj1 : IsTeichmullerLift (completionChart hCN C γ) τ1 jτ1) (hj : IsTeichmullerLift C τ jτ)
    (i : Fin n) :
    jτ1 (shiftMap hCN C γ (C.coord i)) =
      jτ (C.coord i) + jτ (C.logFactor i) * WittVector.teichmuller p (τ (logMonomial C γ) * β i) := by
  have hK := lift_comp_canonicalMap_eq hk hj1 hj
  have e : ∀ s, jτ1 (baseToCompletion C γ s) = jτ s := fun s => congrArg (fun f => f s) hK
  simp only [shift_apply_coordinate, jτ1.map_add, map_mul, e, lift_ballCoordinate_eq_teichmuller hb hj1, lift_gammaMonomial_eq_teichmuller hj]
  ring

theorem lift_shift_sub_mem_span {jτ : S →+* WittVector p O} {jτ1 : completedBallRing C γ →+* WittVector p O}
    (hk : ∀ s, τ1 (baseToCompletion C γ s) = τ s)
    (hj1 : IsTeichmullerLift (completionChart hCN C γ) τ1 jτ1) (hj : IsTeichmullerLift C τ jτ) (s : S) :
    jτ1 (shiftMap hCN C γ s) - jτ s ∈ Ideal.span {WittVector.teichmuller p (τ (logMonomial C γ))} := by
  have hK := lift_comp_canonicalMap_eq hk hj1 hj
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (shift_sub_mem_span_gammaMonomial hCN C γ s)
  have e : jτ1 (shiftMap hCN C γ s) - jτ s = jτ1 d * WittVector.teichmuller p (τ (logMonomial C γ)) := by
    rw [← congrArg (fun f => f s) hK, ← lift_gammaMonomial_eq_teichmuller hj, ← congrArg (fun f => f (logMonomial C γ)) hK]
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [← jτ1.map_sub, ← hd, jτ1.map_mul]
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem monomialValue_extendedChart (hk : ∀ s, τ1 (baseToCompletion C γ s) = τ s) : boundaryMonomialAt (completionChart hCN C γ) τ1 = boundaryMonomialAt C τ := by
  unfold boundaryMonomialAt
  have h := prod_extendedChart_pow_exponent hCN C γ (τ1 : completedBallRing C γ →* O)
  simp only [MonoidHom.coe_coe] at h
  rw [h]
  simp only [hk]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
