import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace TorsorBlowupDescent
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : spanIn R {a} = spanIn R {b}) : IsUnitIn R (a / b) := by
  have h1 : a ∈ spanIn R {b} := by rw [← h]; exact Submodule.subset_span rfl
  have h2 : b ∈ spanIn R {a} := by rw [h]; exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 h1)
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 h2)
  have hc2 : (c : K) * b = a := hc
  have hc2' : (c' : K) * a = b := hc'
  refine ⟨?_, div_ne_zero ha hb, ?_⟩
  · rw [← hc2, mul_div_cancel_right₀ _ hb]; exact c.2
  · rw [inv_div, ← hc2', mul_div_cancel_right₀ _ ha]; exact c'.2

theorem isUnitIn_mono {R S : Subalgebra k K} {x : K} (h : R ≤ S) (hu : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hu.1, hu.2.1, h hu.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hu : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hu.2.2, inv_ne_zero hu.2.1, by rw [inv_inv]; exact hu.1⟩
end
end TorsorBlowupDescent

variable (k : Type u) [CommRing k]

theorem comapBaseMemOfTorsorPoint_of_comapBaseMemSpecOfTorsorChart (hC : ComapBaseMemSpecOfTorsorChart k) : ComapBaseMemOfTorsorPoint k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H R0 hR0
  rw [H.2.2.2.2.2.2.1.2.2.1] at hR0
  obtain ⟨A, m1, m2, hRadiusTorsorChartData, hR⟩ := hR0
  exact hRadiusTorsorChartData.2.2.1 (hC K K' j F W V' Nn Dd r T F' Jp H A m1 m2 hRadiusTorsorChartData R0 hR)

theorem existsHomogeneousUnitOnFiber_of_comapBaseMemSpecOfTorsorChart (hB : ChartAxioms k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hC : ComapBaseMemSpecOfTorsorChart k) : ExistsHomogeneousUnitOnFiber k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H R' hR'
  obtain ⟨-, -, hX, -, -, hK, hTw, hU⟩ := H.2.2.2.2.2.2.1
  have hWv := (TorsorBlowupDescent.isNormalVariety_normalizedBlowup_and_isModification hN H).1
  have hVv := TorsorBlowupDescent.isNormalVariety_of_torsorDescentHypotheses hV hN H
  obtain ⟨R0, hR0, _, _, _, _, _, _, hdom⟩ := id hR'
  rw [hX] at hR0
  obtain ⟨A, m1, m2, hRadiusTorsorChartData, hRA⟩ := hR0
  obtain ⟨d1, hd1⟩ := hRadiusTorsorChartData.2.2.2.2.2.1
  obtain ⟨d2, hd2⟩ := hRadiusTorsorChartData.2.2.2.2.2.2.1
  refine ⟨algebraMap K K' (m2 / m1) * T ^ r, Fin.snoc (d2 + -d1) 0 + r • Fin.snoc 0 1, ?_, ?_, ?_⟩
  · refine F'.G.mul _ _ _ _ (hK _ _ ?_) (TorsorBlowupDescent.pow_mem_piece F'.G hTw r)
    rw [div_eq_mul_inv]; exact F.G.mul _ _ _ _ hd2 (F.G.inv _ _ hd1)
  · simp [Fin.snoc_last]
  · intro R'' hR'' he
    have hu0 : IsUnitIn R0 (algebraMap K K' (m2 / m1) * T ^ r) := hU A m1 m2 hRadiusTorsorChartData R0 hRA
    have hm : m2 / m1 ≠ 0 := by intro h; apply hu0.2.1; rw [h, map_zero, zero_mul]
    have hm1 : m1 ≠ 0 := by intro h; apply hm; rw [h, div_zero]
    have hm2 : m2 ≠ 0 := by intro h; apply hm; rw [h, zero_div]
    obtain ⟨R0'', hR0'', _, _, _, _, _, _, hdom''⟩ := id hR''
    rw [hX] at hR0''
    obtain ⟨A2, n1, n2, hTD2, hRA2⟩ := hR0''
    have hv0 : IsUnitIn R0'' (algebraMap K K' (n2 / n1) * T ^ r) := hU A2 n1 n2 hTD2 R0'' hRA2
    have hn : n2 / n1 ≠ 0 := by intro h; apply hv0.2.1; rw [h, map_zero, zero_mul]
    have hn1 : n1 ≠ 0 := by intro h; apply hn; rw [h, div_zero]
    have hn2 : n2 ≠ 0 := by intro h; apply hn; rw [h, zero_div]
    have t1 := hC K K' j F W V' Nn Dd r T F' Jp H A m1 m2 hRadiusTorsorChartData R0 hRA
    have t2 := hC K K' j F W V' Nn Dd r T F' Jp H A2 n1 n2 hTD2 R0'' hRA2
    have hloc : IsLocalSubalgebra (comapBase (K := K) R'') := TorsorBlowupDescent.isLocalSubalgebra_comapBase (TorsorBlowupDescent.isLocalSubalgebra_of_mem hB hV hWv hR'')
    have hd1' : Dominates (comapBase (K := K) R'') (comapBase (K := K) R0) := he ▸ TorsorBlowupDescent.dominates_comapBase hdom
    have e : comapBase (K := K) R0 = comapBase (K := K) R0'' :=
      hV.dom_eq hVv (hRadiusTorsorChartData.2.2.1 t1) (hTD2.2.2.1 t2) hloc hd1' (TorsorBlowupDescent.dominates_comapBase hdom'')
    have s1 := hRadiusTorsorChartData.2.2.2.2.2.2.2 _ t1
    have s2 := hTD2.2.2.2.2.2.2.2 _ (e ▸ t2)
    have u1 := TorsorBlowupDescent.isUnitIn_div_of_spanIn_eq hm1 hn1 (s1.1.symm.trans s2.1)
    have u2 := TorsorBlowupDescent.isUnitIn_div_of_spanIn_eq hm2 hn2 (s1.2.symm.trans s2.2)
    have uS := TorsorBlowupDescent.isUnitIn_mono hd1'.1 (TorsorBlowupDescent.isUnitIn_mul u2 (TorsorBlowupDescent.isUnitIn_inv u1))
    have uR := TorsorBlowupDescent.isUnitIn_comapBase_iff.1 uS
    have vR : IsUnitIn R'' (algebraMap K K' (n2 / n1) * T ^ r) := ⟨hdom''.1 hv0.1, hv0.2.1, hdom''.1 hv0.2.2⟩
    have key := TorsorBlowupDescent.isUnitIn_mul uR vR
    convert key using 1
    rw [← mul_assoc, ← map_mul]
    congr 2
    field_simp

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
