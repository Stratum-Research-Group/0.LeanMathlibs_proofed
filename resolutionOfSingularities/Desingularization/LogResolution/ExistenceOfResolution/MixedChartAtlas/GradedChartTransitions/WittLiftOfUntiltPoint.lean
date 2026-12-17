import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LiftExistenceDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.WittLiftOfUntiltPoint
section

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.DistinguishedTeichmullerLift.exists_teichmuller_mem_span_of_isDistinguished (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    ∃ ϖ : O, ϖ ≠ 0 ∧ Vp.v ϖ < 1 ∧
      ξ ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  have hmem : ∀ ϖ : O, (WittVector.teichmuller p a ∈ Ideal.span
      ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O))) →
      WittVector.teichmuller p a + (p : WittVector p O) * w ∈ Ideal.span
        ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := fun ϖ h =>
    Ideal.add_mem _ h (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  by_cases h0 : a = 0
  · obtain ⟨ϖ, hϖ⟩ := Vp.exists_val (1 / 2) (by norm_num) (by norm_num)
    refine ⟨ϖ, fun h => ?_, ?_, hmem ϖ ?_⟩
    · rw [h, map_zero] at hϖ; norm_num at hϖ
    · rw [hϖ]; norm_num
    · rw [h0, WittVector.teichmuller_zero]; exact Ideal.zero_mem _
  · exact ⟨a, h0, ha, hmem a (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.existsWittLiftOfUntiltPoint : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ExistsWittLiftOfUntiltPoint.{u} := by
  intro p _ O _ _ _ Vp hAC n nB l S SB S₁ _ _ _ C CB B N G ξ hξ η₁
  have hSh := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed Vp hAC ξ hξ
  have hT : ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ, ∃ c : O, y = Ideal.Quotient.mk _ (WittVector.teichmuller p c) := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hSh x
    exact ⟨c, Ideal.Quotient.eq.2 hc⟩
  choose τ hτ using fun i => hT (η₁ (G.ι₁ (C.coord i)))
  choose β hβ using fun b => hT (η₁ (G.bv b))
  obtain ⟨ϖ, h0, h1, hξJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.DistinguishedTeichmullerLift.exists_teichmuller_mem_span_of_isDistinguished Vp ξ hξ
  have hJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete Vp) ϖ h0 h1
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  let φ : MvPolynomial (Fin n) ℤ →+* WittVector p O :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => WittVector.teichmuller p (τ i)
  obtain ⟨j₀, hj₀, hj₀η⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.exists_lift_of_formallyEtale_of_isAdicComplete _ hJ ξ hξJ φ (η₁.comp G.ι₁) (fun q => by
    have : (η₁.comp G.ι₁).comp C.τ = (Ideal.Quotient.mk (Ideal.span {ξ})).comp φ :=
      MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun (RingHom.ext_int
        (((η₁.comp G.ι₁).comp C.τ).comp MvPolynomial.C) (((Ideal.Quotient.mk (Ideal.span {ξ})).comp φ).comp MvPolynomial.C)) z)
        (fun i => by
        simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_X']
        exact hτ i)
    exact RingHom.congr_fun this q)
  let e₁ : MvPolynomial (Fin nB) S →+* S₁ := MvPolynomial.eval₂Hom G.ι₁ G.bv
  let _ : Algebra (MvPolynomial (Fin nB) S) S₁ := e₁.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin nB) S) S₁ := G.etale
  let φ₂ : MvPolynomial (Fin nB) S →+* WittVector p O :=
    MvPolynomial.eval₂Hom j₀ fun b => WittVector.teichmuller p (β b)
  obtain ⟨J, hJφ, hJη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.exists_lift_of_formallyEtale_of_isAdicComplete _ hJ ξ hξJ φ₂ η₁ (fun q => by
    have : η₁.comp e₁ = (Ideal.Quotient.mk (Ideal.span {ξ})).comp φ₂ :=
      MvPolynomial.ringHom_ext (fun s => by
        simp only [RingHom.comp_apply, e₁, φ₂, MvPolynomial.eval₂Hom_C]
        exact (hj₀η s).symm) (fun b => by
        simp only [RingHom.comp_apply, e₁, φ₂, MvPolynomial.eval₂Hom_X']
        exact hβ b)
    exact RingHom.congr_fun this q)
  refine ⟨τ, β, J, fun i => ?_, fun b => ?_, hJη⟩
  · have h := hJφ (MvPolynomial.C (C.coord i))
    have h2 := hj₀ (MvPolynomial.X i)
    change J (e₁ (MvPolynomial.C (C.coord i))) = _ at h
    simp only [e₁, φ₂, MvPolynomial.eval₂Hom_C] at h
    change j₀ (C.τ (MvPolynomial.X i)) = _ at h2
    simp only [φ, MvPolynomial.eval₂Hom_X'] at h2
    rw [h, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord, h2]
  · have h := hJφ (MvPolynomial.X b)
    change J (e₁ (MvPolynomial.X b)) = _ at h
    simp only [e₁, φ₂, MvPolynomial.eval₂Hom_X'] at h
    exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.WittLiftOfUntiltPoint
