import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AugmentationIdealQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CotangentCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem rescaleByPolyradius_algebraMap {n : ℕ} (ρ : Fin n → O) (x : WittVector p O) :
    rescaleByPolyradius ρ (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x) =
      algebraMap (WittVector p O) _ x := by
  classical
  ext d
  rw [rescaleByPolyradius, coeff_rescale, ← c_eq_algebraMap, coeff_C]
  split_ifs with hd
  · subst hd; simp
  · rw [mul_zero]

theorem rescaleByPolyradius_distinguishedPowerSeries {n : ℕ} (ρ : Fin n → O) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h) = distinguishedPowerSeries π₀ (rescaleByPolyradius ρ h) := by
  rw [distinguishedPowerSeries, distinguishedPowerSeries, map_sub, map_mul, rescaleByPolyradius_algebraMap, rescaleByPolyradius_algebraMap]

theorem constantCoeff_rescaleByPolyradius {n : ℕ} (ρ : Fin n → O) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeff (rescaleByPolyradius ρ f) = constantCoeff f := by
  rw [rescaleByPolyradius, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_rescale]
  simp

theorem constantCoeff_algebraMap {n : ℕ} (x : WittVector p O) :
    constantCoeff (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x) = x := by
  rw [← MvPowerSeries.c_eq_algebraMap, constantCoeff_C]

theorem constantCoeff_distinguishedPowerSeries {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeff (distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * constantCoeff h := by
  rw [distinguishedPowerSeries, map_sub, map_mul, constantCoeff_algebraMap, constantCoeff_algebraMap]

theorem exists_coord_add_logFactor_mul_eq (V : PerfectCompleteValuation p O) {n n' : ℕ} {S' : Type w} [CommRing S'] (C' : StrictLogChart p n' S')
    (j' : S' →+* WittVector p O) (τ' : Fin n' → O) (π₀ : O) (ρ : Fin n → O)
    (h : MvPowerSeries (Fin n) (WittVector p O))
    (σ : S' →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)}))
    (hπ : V.v π₀ < 1) (hL : IsLift V C' j' τ')
    (hcc : ∀ (s : S') (g : MvPowerSeries (Fin n) (WittVector p O)), Ideal.Quotient.mk _ g = σ s →
      MvPowerSeries.constantCoeff g - j' s ∈ Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)})
    (hball : ∀ i ∈ C'.xs, ∀ (ε : Fin n → O)
      (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (g : MvPowerSeries (Fin n) (WittVector p O)), IsOpenUnitBallPoint V ε ψ → Ideal.Quotient.mk _ g = σ (C'.coord i) →
      untiltNorm V (ψ (rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h))) (ψ g - j' (C'.coord i)) ≤ V.v (τ' i))
    (i : Fin n') :
    ∃ θ : MvPowerSeries (Fin n) (WittVector p O), constantCoeff θ = 0 ∧
      Ideal.Quotient.mk _ (algebraMap (WittVector p O) _ (j' (C'.coord i)) +
        algebraMap (WittVector p O) _ (j' (C'.logFactor i)) * θ) = σ (C'.coord i) := by
  set ξ := constantCoeff (distinguishedPowerSeries π₀ h) with hξ
  have hcc' : constantCoeff (rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)) = ξ := constantCoeff_rescaleByPolyradius ρ _
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (σ (C'.coord i))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hcc _ g hg)
  by_cases hi : i ∈ C'.xs
  · obtain ⟨w, hw, hjw⟩ := hL.1 i hi
    have hτ : τ' i ≠ 0 := fun h0 => hL.2.1 (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [h0]; exact zero_pow (by have := C'.α_pos i hi; omega)))
    have hwin := ChartDistanceProperties.windowLemmaUnitBall V n π₀ (rescaleByPolyradius ρ h)
      (g - algebraMap (WittVector p O) _ (j' (C'.coord i))) (τ' i) hπ hτ
      (fun ε ψ hψ => by
        rw [← rescaleByPolyradius_distinguishedPowerSeries, map_sub, AlgHom.commutes]
        exact hball i hi ε ψ g hψ hg)
    rw [← rescaleByPolyradius_distinguishedPowerSeries, Ideal.mem_span_pair] at hwin
    obtain ⟨g1, k, hgk⟩ := hwin
    have hξd : IsDistinguished V ξ := by rw [hξ, constantCoeff_distinguishedPowerSeries]; exact isDistinguishedSubTeichmuller V π₀ _ hπ
    obtain ⟨_, hmul, _, _, hzero, _⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξd
    have hcg1 : constantCoeff g1 ∈ Ideal.span {ξ} := by
      have e1 := congrArg constantCoeff hgk
      rw [map_add, map_mul, map_mul, constantCoeff_algebraMap, hcc', map_sub, constantCoeff_algebraMap] at e1
      have hm : WittVector.teichmuller p (τ' i) * constantCoeff g1 ∈ Ideal.span {ξ} :=
        Ideal.mem_span_singleton.2 ⟨c - constantCoeff k, by linear_combination e1 + hc⟩
      rw [← hzero] at hm ⊢
      have hT := (ChartDistanceProperties.untiltNormIsValuation V ξ hξd).1 (τ' i)
      rw [hmul, hT] at hm
      have hv : V.v (τ' i) ≠ 0 := fun h0 => hτ (V.eq_zero _ h0)
      exact (mul_eq_zero.1 hm).resolve_left hv
    obtain ⟨c1, hc1⟩ := Ideal.mem_span_singleton.1 hcg1
    have hν : C'.logFactor i = C'.coord i := by simp [StrictLogChart.logFactor, hi]
    let C := algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
    have hWi : C w * C (↑hw.unit⁻¹ : WittVector p O) = 1 := by
      rw [← map_mul, hw.mul_val_inv, map_one]
    have hjT : C (j' (C'.coord i)) = C (WittVector.teichmuller p (τ' i)) * C w := by
      rw [hjw, map_mul]
    refine ⟨C (↑hw.unit⁻¹ : WittVector p O) * (g1 - (rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)) * C c1), ?_, ?_⟩
    · rw [map_mul, map_sub, map_mul, constantCoeff_algebraMap, hcc', constantCoeff_algebraMap, hc1, sub_self, mul_zero]
    · rw [hν, ← hg, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-k - C (WittVector.teichmuller p (τ' i)) * C c1, ?_⟩
      linear_combination hgk +
        C (WittVector.teichmuller p (τ' i)) * (g1 - (rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)) * C c1) * hWi +
        C (↑hw.unit⁻¹ : WittVector p O) * (g1 - (rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)) * C c1) * hjT
  · have hν : C'.logFactor i = 1 := by simp [StrictLogChart.logFactor, hi]
    refine ⟨g - algebraMap (WittVector p O) _ (j' (C'.coord i)) -
      (rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)) * algebraMap (WittVector p O) _ c, ?_, ?_⟩
    · rw [map_sub, map_sub, map_mul, constantCoeff_algebraMap, constantCoeff_algebraMap, hcc', hc, sub_self]
    · rw [hν, map_one, map_one, one_mul, ← hg, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-algebraMap (WittVector p O) _ c, by ring⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem chartMapFactorsThroughSubst_of_ringHomEqOfEqOnCoords (V : PerfectCompleteValuation p O) (n n' : ℕ) (S' : Type w) [CommRing S'] (hFE : RingHomEqOfEqOnCoordsModAugmentation V n n' S') :
    ChartMapFactorsThroughSubst V n n' S' := by
  intro C' j' τ' J' π₀ ρ h σ hπ hL hJ _hspan _hFF hcc hball
  have := SchwarzLemmaLinearPart.isDomain V
  choose Θ hΘ0 hΘ using exists_coord_add_logFactor_mul_eq V C' j' τ' π₀ ρ h σ hπ hL hcc hball
  have ha : HasSubst Θ := hasSubst_of_constantCoeff_zero hΘ0
  refine ⟨Θ, hΘ0, fun s => ?_⟩
  have key : (Ideal.Quotient.mk _).comp ((substAlgHom ha).toRingHom.comp J') = σ := by
    refine hFE C' π₀ ρ h hπ _ _ ?_ ?_
    · intro i
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [hJ.2 i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, coe_substAlgHom,
          subst_X ha]
        exact hΘ i
    · intro s
      obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (σ s)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hcc s g hg)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [← hg, ← map_sub]
      have he : Ideal.Quotient.mk (Ideal.span {rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)}) (subst Θ (J' s) - g) =
          Ideal.Quotient.mk _ (subst Θ (J' s) - g + rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h) * algebraMap _ _ c) := by
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨-algebraMap _ _ c, by ring⟩
      rw [he]
      refine Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ?_)
      rw [map_add, map_sub, map_mul, constantCoeff_subst_of_constantCoeff_eq_zero hΘ0, hJ.1, constantCoeff_rescaleByPolyradius, constantCoeff_algebraMap]
      linear_combination -hc
  have := RingHom.congr_fun key s
  simpa [coe_substAlgHom] using this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
