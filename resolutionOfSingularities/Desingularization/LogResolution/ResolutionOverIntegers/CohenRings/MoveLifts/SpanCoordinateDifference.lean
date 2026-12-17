import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.DefiningEquationTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S]

theorem mk_mem_span_of_mem_span_pair (ξ : WittVector p O) (c : O) {x : WittVector p O}
    (hx : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    Ideal.Quotient.mk (Ideal.span {ξ}) x ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p c)} := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  rw [map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
    mul_zero, add_zero]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem sub_mem_span_of_coord_sub_mem (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j j' : S →+* WittVector p O) {τ₀' : Fin n → O}
    (hL' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ₀')
    {ϖ : O} (hϖ0 : ϖ ≠ 0) (hϖ1 : V.v ϖ < 1) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j')
    (ht : ∀ i, j' (C.coord i) - j (C.coord i) ∈
      Ideal.span ({WittVector.teichmuller p ϖ, j' (C.definingEquation p)} : Set (WittVector p O))) :
    ∀ s, j' s - j s ∈
      Ideal.span ({WittVector.teichmuller p ϖ, j' (C.definingEquation p)} : Set (WittVector p O)) := by
  have hξ : IsDistinguished V (j' (C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C j' τ₀' hL'
  set J : Ideal (WittVector p O) :=
    Ideal.span ({WittVector.teichmuller p ϖ, j' (C.definingEquation p)} : Set (WittVector p O)) with hJdef
  obtain ⟨a, w, ha, -, hξeq⟩ := id hξ
  obtain ⟨ϖ₀, hϖ₀0, hϖ₀1, hda, hdϖ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.exists_common_divisor_valuation_lt_one V a ϖ ha hϖ1
  have hJle : J ≤ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} :
      Set (WittVector p O)) := by
    rw [hJdef, Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.teichmuller_mem_span_p_teichmuller_of_dvd ϖ₀ ϖ hdϖ
    · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.mem_span_p_teichmuller_of_eq_add_mul hξeq hda
  have hT := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.formalEtaleTarget_wittVector V hξ ϖ₀ ϖ hϖ₀0 hϖ₀1 hJle
  let φ : MvPolynomial (Fin n) ℤ →+* WittVector p O :=
    MvPolynomial.eval₂Hom (Int.castRingHom (WittVector p O)) (fun i => j' (C.coord i))
  have hc : ((Ideal.Quotient.mk J).comp j).comp C.τ = (Ideal.Quotient.mk J).comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact (eq_intCast ((((Ideal.Quotient.mk J).comp j).comp C.τ).comp MvPolynomial.C) r).trans
        (eq_intCast (((Ideal.Quotient.mk J).comp φ).comp MvPolynomial.C) r).symm
    · intro i
      simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_X']
      rw [Ideal.Quotient.eq, ← neg_sub]
      exact (Ideal.neg_mem_iff _).2 (ht i)
  obtain ⟨η, ⟨hη1, hη2⟩, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartLiftsUniquely n S C (WittVector p O) _ J hT φ ((Ideal.Quotient.mk J).comp j) hc
  have hηj : ∀ s, η s - j s ∈ J := fun s => by
    rw [← Ideal.Quotient.eq]
    exact congrArg (fun f => f s) hη2
  have hηt : ∀ i, η (C.coord i) = j' (C.coord i) := fun i => by
    have h := congrArg (fun f => f (MvPolynomial.X i)) hη1
    simpa [φ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.coord] using h
  obtain ⟨ϖ₁, hϖ₁1, hs1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear hS
  obtain ⟨ϖ₂, h21, h2ϖ, h2ϖ₁⟩ : ∃ ϖ₂ : O, V.v ϖ₂ < 1 ∧ V.v ϖ ≤ V.v ϖ₂ ∧ V.v ϖ₁ ≤ V.v ϖ₂ := by
    rcases le_total (V.v ϖ) (V.v ϖ₁) with h | h
    · exact ⟨ϖ₁, hϖ₁1, h, le_rfl⟩
    · exact ⟨ϖ, hϖ1, le_rfl, h⟩
  have hsub : ∀ c : O, V.v c ≤ V.v ϖ₂ →
      Ideal.span ({WittVector.teichmuller p c, j' (C.definingEquation p)} : Set (WittVector p O)) ≤
        Ideal.span ({WittVector.teichmuller p ϖ₂, j' (C.definingEquation p)} : Set (WittVector p O)) := by
    intro c hc
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.teichmuller_mem_span_of_le V hc _
    · exact Ideal.subset_span (by simp)
  have hEU := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartMapEqOfCongrTeichmuller V n S C (j' (C.definingEquation p))
    ((Ideal.Quotient.mk (Ideal.span {j' (C.definingEquation p)})).comp η)
    ((Ideal.Quotient.mk (Ideal.span {j' (C.definingEquation p)})).comp j') hξ
    (fun i => by simp only [RingHom.comp_apply, hηt])
    ⟨ϖ₂, h21, fun s => by
      simp only [RingHom.comp_apply]
      rw [← map_sub]
      refine mk_mem_span_of_mem_span_pair _ ϖ₂ ?_
      have h5 : η s - j' s = (η s - j s) + -(j' s - j s) := by ring
      rw [h5]
      exact Ideal.add_mem _ (hsub ϖ h2ϖ (hηj s)) ((Ideal.neg_mem_iff _).2 (hsub ϖ₁ h2ϖ₁ (hs1 s)))⟩
  intro s
  have h := congrArg (fun f => f s) hEU
  simp only [RingHom.comp_apply] at h
  rw [Ideal.Quotient.eq] at h
  have h3 : j' s - j s = -(η s - j' s) + (η s - j s) := by ring
  rw [h3]
  refine Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 ?_) (hηj s)
  have hsubξ : Ideal.span {j' (C.definingEquation p)} ≤ J := Ideal.span_mono (by simp)
  exact hsubξ h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq
