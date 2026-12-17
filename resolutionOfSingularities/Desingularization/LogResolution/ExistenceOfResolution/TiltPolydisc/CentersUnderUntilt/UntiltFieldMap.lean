import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ValuationOfCorrespondingPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UntiltFieldMap
section
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [Algebra Λ (WittVector p O)] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K)
variable {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
variable (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
variable (A' : Subalgebra Λ K) (σ' : S' →+* A')
variable (j' : S' →+* WittVector p O)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P'.ξ :=
  (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P'.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P'.ξ)).comp ((Ideal.Quotient.mk (Ideal.span {P'.ξ})).comp j')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.span_lift_eq_span_distinguished (hL : D.IsChartLiftOf V P' (j'.comp L.Φ)) : Ideal.span {j' (C'.equation p)} = Ideal.span {P'.ξ} := by
  obtain ⟨-, -, -, -, hspan, -⟩ := hL
  rw [RingHom.comp_apply, L.map_relation, map_mul] at hspan
  obtain ⟨u, hu⟩ := L.v_unit
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, ← hspan]
    have e : j' (C'.equation p) = j' (↑u⁻¹ : S') * (j' L.v * j' (C'.equation p)) := by
      rw [← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul]
    have hm : j' (↑u⁻¹ : S') * (j' L.v * j' (C'.equation p)) ∈ Ideal.span {j' L.v * j' (C'.equation p)} :=
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rw [← e] at hm
    exact hm
  · rw [← hspan, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField_eq_zero (hL : D.IsChartLiftOf V P' (j'.comp L.Φ)) (hker : RingHom.ker σ' = Ideal.span {C'.equation p})
    {s : S'} (hs : σ' s = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' s = 0 := by
  have hk : s ∈ RingHom.ker σ' := hs
  rw [hker] at hk
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hk
  have hm : j' (c * C'.equation p) ∈ Ideal.span {P'.ξ} := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.span_lift_eq_span_distinguished V D P' C' L j' hL, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hm, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField_congr (hL : D.IsChartLiftOf V P' (j'.comp L.Φ)) (hker : RingHom.ker σ' = Ideal.span {C'.equation p})
    {s₁ s₂ : S'} (h : σ' s₁ = σ' s₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' s₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' s₂ := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField_eq_zero V D P' C' L A' σ' j' hL hker (s := s₁ - s₂) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UntiltFieldMap
