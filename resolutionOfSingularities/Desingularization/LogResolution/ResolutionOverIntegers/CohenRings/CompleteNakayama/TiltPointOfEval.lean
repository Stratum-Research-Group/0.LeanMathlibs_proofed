import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.DistinguishedPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}

noncomputable def tiltPointOfEval (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) : S →+* O :=
  (WittVector.constantCoeff : WittVector p O →+* O).comp (ψ.toRingHom.comp J)

theorem tiltPointOfEval_apply (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (s : S) :
    tiltPointOfEval J ψ s = (WittVector.constantCoeff : WittVector p O →+* O) (ψ (J s)) := rfl

theorem constantCoeff_apply_of_isTeichmullerLift {τ : S →+* O} {j : S →+* WittVector p O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ j) (s : S) :
    (WittVector.constantCoeff : WittVector p O →+* O) (j s) = τ s :=
  RingHom.congr_fun hj.1 s

theorem tiltPointOfEval_coord {τ : S →+* O} {j : S →+* WittVector p O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ j)
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) {e : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V e ψ) (i : Fin n) :
    tiltPointOfEval J ψ (C.coord i) = τ (C.coord i) + τ (C.logFactor i) * e i := by
  rw [tiltPointOfEval_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm.apply_coord_of_isFormalExpansionMap C j J hG ψ hψ i, map_add, map_mul, constantCoeff_apply_of_isTeichmullerLift hj, constantCoeff_apply_of_isTeichmullerLift hj,
    PowerSeriesReductionMap.constantCoeff_teichmuller]

theorem tiltUniformlyNear_tiltPointOfEval {τ : S →+* O} {j : S →+* WittVector p O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ j)
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) {e : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V e ψ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltUniformlyNear V τ (tiltPointOfEval J ψ) := by
  obtain ⟨ϖ, hϖ, hF⟩ := exists_v_lt_one_v_apply_sub_constantCoeff_le V hψ
  refine ⟨ϖ, hϖ, fun s => ?_⟩
  have h := hF (J s)
  rw [hG.1 s, constantCoeff_apply_of_isTeichmullerLift hj] at h
  exact h

theorem v_coord_pos_of_mem_logCoords {τ : S →+* O} (htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) (i : Fin n) (hi : i ∈ C.xs) :
    0 < V.v (τ (C.coord i)) :=
  pos_iff_ne_zero.2 fun h => htp.1 (Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [V.eq_zero _ h, zero_pow (by have := C.α_pos i hi; omega)]))

theorem v_logFactor_pos {τ : S →+* O} (htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) (i : Fin n) :
    0 < V.v (τ (C.logFactor i)) := by
  by_cases hi : i ∈ C.xs
  · have hν : C.logFactor i = C.coord i := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, hi]
    rw [hν]; exact v_coord_pos_of_mem_logCoords V htp i hi
  · have hν : C.logFactor i = 1 := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, hi]
    rw [hν, map_one, map_one]; exact zero_lt_one

theorem isTiltPoint_tiltPointOfEval {τ : S →+* O} {j : S →+* WittVector p O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ j)
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) {e : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V e ψ) (htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C (tiltPointOfEval J ψ) := by
  have hv : ∀ i, V.v (tiltPointOfEval J ψ (C.coord i)) ^ C.α i = V.v (τ (C.coord i)) ^ C.α i := by
    intro i
    by_cases hi : i ∈ C.xs
    · rw [tiltPointOfEval_coord V hj hG hψ i]
      have hν : C.logFactor i = C.coord i := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, hi]
      rw [hν, show τ (C.coord i) + τ (C.coord i) * e i = τ (C.coord i) * (1 + e i) by ring, map_mul,
        Valuation.map_one_add_of_lt _ (hψ.1 i), mul_one]
    · rw [C.α_zero i hi, pow_zero, pow_zero]
  have hx : V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C (tiltPointOfEval J ψ)) = V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, hv i]
  exact ⟨fun h0 => htp.1 (V.eq_zero _ (by rw [← hx, h0, map_zero])), by rw [hx]; exact htp.2⟩

theorem inOpenPolydiscTilt_tiltPointOfEval {τ : S →+* O} {j : S →+* WittVector p O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ j)
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) (htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) (ρ : Fin n → ℝ)
    (r : Fin n → O)
    (hr : ∀ i, (V.v (r i) : ℝ) = ρ i)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1) (b : Fin n → O) (hb : ∀ i, V.v (b i) < 1)
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V (fun i => r i * b i) ψ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscTilt (V := V) C τ (tiltPointOfEval J ψ) ρ := by
  refine ⟨tiltUniformlyNear_tiltPointOfEval V hj hG hψ, fun i => ?_⟩
  rw [tiltPointOfEval_coord V hj hG hψ i, add_sub_cancel_left, map_mul, map_mul]
  have h2 : (V.v (b i) : ℝ) < 1 := by exact_mod_cast hb i
  have h3 : (0 : ℝ) < V.v (τ (C.logFactor i)) := by exact_mod_cast v_logFactor_pos V htp i
  push_cast
  rw [hr i]
  have h4 := mul_pos (hρ i).1 h3
  nlinarith

theorem exists_tiltPointOfEval_eq_of_inOpenPolydiscTilt {τ : S →+* O} {j : S →+* WittVector p O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ j)
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) (htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) (ρ : Fin n → ℝ)
    (r : Fin n → O)
    (hr : ∀ i, (V.v (r i) : ℝ) = ρ i)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1) (τ' : S →+* O)
    (hτ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscTilt (V := V) C τ τ' ρ) :
    ∃ b : Fin n → O, (∀ i, V.v (b i) < 1) ∧
      ∀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
        IsOpenUnitBallPoint V b ψ →
      tiltPointOfEval J (ψ.comp (MvPowerSeries.rescaleAlgHom fun i => WittVector.teichmuller p (r i))) = τ' := by
  have hex : ∀ i, ∃ b, τ' (C.coord i) - τ (C.coord i) = (τ (C.logFactor i) * r i) * b ∧ V.v b < 1 := by
    intro i
    have h1 := hτ'.2 i
    have hpos : (0 : ℝ) < V.v (τ (C.logFactor i) * r i) := by
      rw [map_mul]; push_cast; rw [hr i]
      exact mul_pos (by exact_mod_cast v_logFactor_pos V htp i) (hρ i).1
    have hlt : (V.v (τ' (C.coord i) - τ (C.coord i)) : ℝ) < V.v (τ (C.logFactor i) * r i) := by
      rw [map_mul]; push_cast; rw [hr i]; linarith
    obtain ⟨b, hb⟩ := V.dvd_of_le _ _
      (show V.v (τ' (C.coord i) - τ (C.coord i)) ≤ V.v (τ (C.logFactor i) * r i) by exact_mod_cast hlt.le)
    refine ⟨b, hb, ?_⟩
    have h2 : (V.v (τ' (C.coord i) - τ (C.coord i)) : ℝ) = V.v (τ (C.logFactor i) * r i) * V.v b := by
      rw [hb, map_mul (V.v) (τ (C.logFactor i) * r i) b]; push_cast; ring
    by_contra hc
    push Not at hc
    have : (1 : ℝ) ≤ V.v b := by exact_mod_cast hc
    nlinarith
  choose b hb using hex
  refine ⟨b, fun i => (hb i).2, fun ψ hψ => ?_⟩
  have hψ' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltChartSeminorm.isOpenUnitBallPoint_comp_rescale r b ψ hψ
  obtain ⟨j', hj', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift (p := p) (O := O) n S C τ'
  obtain ⟨ϖ₁, hϖ₁, h₁⟩ := hτ'.1
  obtain ⟨ϖ₂, hϖ₂, h₂⟩ := tiltUniformlyNear_tiltPointOfEval V hj hG hψ'
  obtain ⟨ϖ, hϖ, hle₁, hle₂⟩ : ∃ ϖ : O, V.v ϖ < 1 ∧ V.v ϖ₁ ≤ V.v ϖ ∧ V.v ϖ₂ ≤ V.v ϖ := by
    rcases le_total (V.v ϖ₁) (V.v ϖ₂) with h | h
    · exact ⟨ϖ₂, hϖ₂, h, le_rfl⟩
    · exact ⟨ϖ₁, hϖ₁, le_rfl, h⟩
  have heq := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartMapEqOfCongrTeichmuller V n S C (p : WittVector p O)
    ((Ideal.Quotient.mk (Ideal.span {(p : WittVector p O)})).comp j')
    ((Ideal.Quotient.mk (Ideal.span {(p : WittVector p O)})).comp
      ((ψ.comp (MvPowerSeries.rescaleAlgHom fun i => WittVector.teichmuller p (r i))).toRingHom.comp J))
    (isDistinguished_p V) (fun i => ?_) ⟨ϖ, hϖ, fun s => ?_⟩
  · ext s
    exact ((constantCoeff_eq_of_quotient_mk_eq (RingHom.congr_fun heq s)).symm.trans (constantCoeff_apply_of_isTeichmullerLift hj' s))
  · rw [RingHom.comp_apply, RingHom.comp_apply]
    apply quotient_mk_eq_of_constantCoeff_eq
    rw [constantCoeff_apply_of_isTeichmullerLift hj']
    show τ' (C.coord i) = tiltPointOfEval J _ (C.coord i)
    rw [tiltPointOfEval_coord V hj hG hψ' i]
    linear_combination (hb i).1
  · have hv : V.v (τ' s - tiltPointOfEval J (ψ.comp (MvPowerSeries.rescaleAlgHom
        fun i => WittVector.teichmuller p (r i))) s) ≤ V.v ϖ := by
      calc V.v (τ' s - tiltPointOfEval J (ψ.comp (MvPowerSeries.rescaleAlgHom
            fun i => WittVector.teichmuller p (r i))) s)
          = V.v ((τ' s - τ s) - (tiltPointOfEval J (ψ.comp (MvPowerSeries.rescaleAlgHom
              fun i => WittVector.teichmuller p (r i))) s - τ s)) := by
            ring_nf
        _ ≤ max (V.v (τ' s - τ s))
            (V.v (tiltPointOfEval J (ψ.comp (MvPowerSeries.rescaleAlgHom
              fun i => WittVector.teichmuller p (r i))) s - τ s)) :=
          Valuation.map_sub _ _ _
        _ ≤ V.v ϖ := max_le ((h₁ s).trans hle₁) ((h₂ s).trans hle₂)
    obtain ⟨c, hc⟩ := V.dvd_of_le _ _ hv
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
    have e : Ideal.Quotient.mk (Ideal.span {(p : WittVector p O)})
        (j' s - ((ψ.comp (MvPowerSeries.rescaleAlgHom
          fun i => WittVector.teichmuller p (r i))).toRingHom.comp J) s) =
        Ideal.Quotient.mk (Ideal.span {(p : WittVector p O)})
          (WittVector.teichmuller p ϖ * WittVector.teichmuller p c) := by
      apply quotient_mk_eq_of_constantCoeff_eq
      rw [map_sub, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, PowerSeriesReductionMap.constantCoeff_teichmuller, constantCoeff_apply_of_isTeichmullerLift hj']
      exact hc
    rw [e, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltChartPoints
