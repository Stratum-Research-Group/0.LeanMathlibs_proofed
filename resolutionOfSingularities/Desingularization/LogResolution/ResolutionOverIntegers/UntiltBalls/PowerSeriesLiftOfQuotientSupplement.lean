import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AugmentationIdealQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AugmentationIdealQuotientSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftOfQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.QuotientLiftAndChartBallSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLinearDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftOfQuotientSupplement
section

open NNReal MvPowerSeries

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_distinguishedPowerSeries {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) =
      (p : WittVector p O) - WittVector.teichmuller p π₀ * constantCoeff h := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, map_sub, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.exists_constantCoeff_eq_zero_coord_add_mul_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n n' : ℕ} {S' : Type w} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S')
    (j' : S' →+* WittVector p O) (τ' : Fin n' → O) (π₀ : O) (ρ : Fin n → O)
    (h : MvPowerSeries (Fin n) (WittVector p O))
    (σ : S' →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}))
    (hπ : V.v π₀ < 1) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ')
    (hcc : ∀ (s : S') (g : MvPowerSeries (Fin n) (WittVector p O)), Ideal.Quotient.mk _ g = σ s →
      MvPowerSeries.constantCoeff g - j' s ∈ Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)})
    (hball : ∀ i ∈ C'.xs, ∀ (ε : Fin n → O)
      (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (g : MvPowerSeries (Fin n) (WittVector p O)), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ →
      Ideal.Quotient.mk _ g = σ (C'.coord i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h))) (ψ g - j' (C'.coord i)) ≤ V.v (τ' i))
    (i : Fin n') :
    ∃ θ : MvPowerSeries (Fin n) (WittVector p O), constantCoeff θ = 0 ∧
      Ideal.Quotient.mk _ (algebraMap (WittVector p O) _ (j' (C'.coord i)) +
        algebraMap (WittVector p O) _ (j' (C'.logCoordOrOne i)) * θ) = σ (C'.coord i) := by
  set ξ := constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) with hξ
  have hcc' : constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) = ξ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_rescaleTeichmuller ρ _
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (σ (C'.coord i))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hcc _ g hg)
  by_cases hi : i ∈ C'.xs
  · obtain ⟨w, hw, hjw⟩ := hL.1 i hi
    have hτ : τ' i ≠ 0 := fun h0 => hL.2.1 (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [h0]; exact zero_pow (by have := C'.α_pos i hi; omega)))
    have hwin := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaUnitBall V n π₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ h)
      (g - algebraMap (WittVector p O) _ (j' (C'.coord i))) (τ' i) hπ hτ
      (fun ε ψ hψ => by
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries, map_sub, AlgHom.commutes]
        exact hball i hi ε ψ g hψ hg)
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries, Ideal.mem_span_pair] at hwin
    obtain ⟨g1, k, hgk⟩ := hwin
    have hξd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ := by rw [hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_distinguishedPowerSeries]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V π₀ _ hπ
    obtain ⟨_, hmul, _, _, hzero, _⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξd
    have hcg1 : constantCoeff g1 ∈ Ideal.span {ξ} := by
      have e1 := congrArg constantCoeff hgk
      rw [map_add, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap, hcc', map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap] at e1
      have hm : WittVector.teichmuller p (τ' i) * constantCoeff g1 ∈ Ideal.span {ξ} :=
        Ideal.mem_span_singleton.2 ⟨c - constantCoeff k, by linear_combination e1 + hc⟩
      rw [← hzero] at hm ⊢
      have hT := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξd).1 (τ' i)
      rw [hmul, hT] at hm
      have hv : V.v (τ' i) ≠ 0 := fun h0 => hτ (V.eq_zero _ h0)
      exact (mul_eq_zero.1 hm).resolve_left hv
    obtain ⟨c1, hc1⟩ := Ideal.mem_span_singleton.1 hcg1
    have hν : C'.logCoordOrOne i = C'.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
    let C := algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
    have hWi : C w * C (↑hw.unit⁻¹ : WittVector p O) = 1 := by
      rw [← map_mul, hw.mul_val_inv, map_one]
    have hjT : C (j' (C'.coord i)) = C (WittVector.teichmuller p (τ' i)) * C w := by
      rw [hjw, map_mul]
    refine ⟨C (↑hw.unit⁻¹ : WittVector p O) * (g1 - (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) * C c1), ?_, ?_⟩
    · rw [map_mul, map_sub, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap, hcc', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap, hc1, sub_self, mul_zero]
    · rw [hν, ← hg, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-k - C (WittVector.teichmuller p (τ' i)) * C c1, ?_⟩
      linear_combination hgk +
        C (WittVector.teichmuller p (τ' i)) * (g1 - (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) * C c1) * hWi +
        C (↑hw.unit⁻¹ : WittVector p O) * (g1 - (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) * C c1) * hjT
  · have hν : C'.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
    refine ⟨g - algebraMap (WittVector p O) _ (j' (C'.coord i)) -
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) * algebraMap (WittVector p O) _ c, ?_, ?_⟩
    · rw [map_sub, map_sub, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap, hcc', hc, sub_self]
    · rw [hν, map_one, map_one, one_mul, ← hg, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-algebraMap (WittVector p O) _ c, by ring⟩

end

section

open NNReal MvPowerSeries

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsPowerSeriesLiftOfQuotientMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n n' : ℕ) (S' : Type w) [CommRing S'] : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsPowerSeriesLiftOfQuotientMap V n n' S' := by
  intro C' j' τ' J' π₀ ρ h σ hπ hL hJ _hspan _hFF hcc hball
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.isDomain V
  have hξd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_distinguishedPowerSeries]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V π₀ _ hπ
  have hΦ : ∀ a, constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) * a = 0 → a = 0 := fun a ha => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_rescaleTeichmuller] at ha
    exact (mul_eq_zero.1 ha).resolve_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.ne_zero_of_isDistinguished V hξd)
  choose Θ hΘ0 hΘ using _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.exists_constantCoeff_eq_zero_coord_add_mul_eq V C' j' τ' π₀ ρ h σ hπ hL hcc hball
  have ha : HasSubst Θ := hasSubst_of_constantCoeff_zero hΘ0
  refine ⟨Θ, hΘ0, fun s => ?_⟩
  have key : (Ideal.Quotient.mk _).comp ((substAlgHom ha).toRingHom.comp J') = σ := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.ringHom_ext_of_formallyEtale_of_sub_mem C'.τ C'.etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.augmentationIdealQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.iInf_pow_augmentationIdealQuotient_eq_bot _ hΦ) _ _ ?_ ?_
    · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · exact RingHom.congr_fun (RingHom.ext_int
          ((((Ideal.Quotient.mk _).comp ((substAlgHom ha).toRingHom.comp J')).comp C'.τ).comp
            MvPolynomial.C) ((σ.comp C'.τ).comp MvPolynomial.C)) r
      · have ht : C'.τ (MvPolynomial.X i) = C'.coord i := rfl
        simp only [RingHom.comp_apply, ht, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [hJ.2 i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, coe_substAlgHom,
          subst_X ha]
        exact hΘ i
    · intro s
      obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (σ s)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hcc s g hg)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [← hg, ← map_sub]
      have he : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) (subst Θ (J' s) - g) =
          Ideal.Quotient.mk _ (subst Θ (J' s) - g + _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) * algebraMap _ _ c) := by
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨-algebraMap _ _ c, by ring⟩
      rw [he]
      refine Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ?_)
      rw [map_add, map_sub, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.constantCoeff_subst_of_constantCoeff_eq_zero hΘ0, hJ.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_rescaleTeichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap]
      linear_combination -hc
  have := RingHom.congr_fun key s
  simpa [coe_substAlgHom] using this

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftOfQuotientSupplement
