import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRingSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltPointLiftExistence
universe u w

section

open NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsLiftOfUntiltPoint_of_axioms (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) {S : Type w} [CommRing S]
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SharpSurjectiveOfAlgClosed V) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.EquationAtLiftIsDistinguished V n S) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsUnitOfDistinguishedDvd V) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittIsAdicComplete V)
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsLiftOfUntiltPoint V n S := by
  intro hAC C ξ η hξ hFF hx hπ
  have hon := hS hAC
  obtain ⟨a, w, ha, hw, hξeq⟩ := id hξ
  have hhalf : (0 : ℝ≥0) < max (V.v a) (1 / 2) := lt_max_of_lt_right (by norm_num)
  obtain ⟨ϖ, hϖ⟩ := V.exists_val (max (V.v a) (1 / 2)) hhalf
    (max_le (V.le_one a) (by norm_num))
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hϖ
    exact absurd hϖ.symm (ne_of_gt hhalf)
  have hϖ1 : V.v ϖ < 1 := by rw [hϖ]; exact max_lt ha (by norm_num)
  obtain ⟨c, hc⟩ := V.dvd_of_le a ϖ (by rw [hϖ]; exact le_max_left _ _)
  have hξJ : ξ ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} :
      Set (WittVector p O)) := by
    rw [hξeq, hc, map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have hτ : ∀ i, ∃ c : O, Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p c)
      = η (C.coord i) := by
    intro i
    obtain ⟨x, hx'⟩ := Ideal.Quotient.mk_surjective (η (C.coord i))
    obtain ⟨c, hc⟩ := hon ξ hξ x
    exact ⟨c, by rw [← hx']; exact (Ideal.Quotient.eq.2 hc).symm⟩
  choose τ₀ hτ₀ using hτ
  let _ := C.τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  let φ : MvPolynomial (Fin n) ℤ →+* WittVector p O :=
    MvPolynomial.eval₂Hom (Int.castRingHom (WittVector p O))
      (fun i => WittVector.teichmuller p (τ₀ i))
  have hφX : ∀ i, φ (MvPolynomial.X i) = WittVector.teichmuller p (τ₀ i) :=
    fun i => MvPolynomial.eval₂Hom_X' _ _ _
  have hη : ∀ q, η (algebraMap (MvPolynomial (Fin n) ℤ) S q) = Ideal.Quotient.mk _ (φ q) := by
    intro q
    have : η.comp C.τ = (Ideal.Quotient.mk (Ideal.span {ξ})).comp φ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        exact RingHom.congr_fun (RingHom.ext_int ((η.comp C.τ).comp MvPolynomial.C)
          (((Ideal.Quotient.mk _).comp φ).comp MvPolynomial.C)) r
      · intro i
        rw [RingHom.comp_apply, RingHom.comp_apply, hφX, hτ₀]; rfl
    exact RingHom.congr_fun this q
  obtain ⟨j, hjφ, hjη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.exists_lift_of_formallyEtale_of_isAdicComplete _
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller V hA ϖ hϖ0 hϖ1) ξ hξJ φ η hη
  have hjt : ∀ i, j (C.coord i) = WittVector.teichmuller p (τ₀ i) :=
    fun i => by rw [← hφX]; exact hjφ _
  have hτne : ∀ i ∈ C.xs, τ₀ i ≠ 0 := by
    intro i hi h0
    apply hx i hi
    rw [← hτ₀ i, h0, WittVector.teichmuller_zero, map_zero]
  have hprod : j (∏ i, C.coord i ^ C.α i) = WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) := by
    simp only [map_prod, map_pow, hjt]
  have hvne : V.v (∏ i, τ₀ i ^ C.α i) ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [map_pow]
    by_cases hi : i ∈ C.xs
    · exact pow_ne_zero _ fun h => hτne i hi (V.eq_zero _ h)
    · rw [C.α_zero i hi, pow_zero]; exact one_ne_zero
  have hN' := hN ξ hξ
  have hv : V.v (∏ i, τ₀ i ^ C.α i) < 1 := by
    rw [← hN'.1, ← hprod]
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η (∏ i, C.coord i ^ C.α i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm
      apply hN'.2.2.2.2.2.2.1
      rw [← Ideal.Quotient.eq, Function.surjInv_eq (f := Ideal.Quotient.mk (Ideal.span {ξ})), hjη]
    rw [← this]; exact hπ
  have hLift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ :=
    ⟨fun i _ => ⟨1, isUnit_one, by rw [hjt, mul_one]⟩, fun h => hvne (by rw [h, map_zero]), hv⟩
  have hdist := hL C j τ₀ hLift
  have hmem : j (C.equation p) ∈ Ideal.span {ξ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hjη, hFF]
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hmem
  have hunit := hU ξ (j (C.equation p)) e hξ hdist (by rw [← he, mul_comm])
  refine ⟨j, τ₀, hLift, hjη, ?_⟩
  rw [← he, mul_comm, Ideal.span_singleton_mul_right_unit hunit]

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltPointLiftExistence
