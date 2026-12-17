import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ValuationSubalgebraExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace FractionSubalgebraValuation
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem radiusTorsorHypotheses_of_torsorDescentHypotheses {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'}
    {F' : EquivariantBoundaryVariety k K' (j + 1)} {Jp : IdealSheaf k K'} (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Jp) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' Nn Dd r := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨t1, t2, t3, t4, t5, t6⟩, -, -⟩ := H
  exact ⟨h1, h2, h3, h4, h5, t1, t2, t3, t4, t5, t6⟩
end
end FractionSubalgebraValuation

variable (k : Type u) [CommRing k]

theorem comapBaseMemSpecOfTorsorChart_of_krullDomainProperty (hB : ChartAxioms k) (hK : KrullDomainProperty k) : ComapBaseMemSpecOfTorsorChart k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H A m₁ m₂ hRadiusTorsorChartData R0 hR0
  have hTor := H.2.2.2.2.2.2.1
  exact radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty k hB hK K j F W V' Nn Dd r (FractionSubalgebraValuation.radiusTorsorHypotheses_of_torsorDescentHypotheses H) K' T hTor.1 hTor.2.1 R0
    ⟨A, m₁, m₂, hRadiusTorsorChartData, hR0⟩ A m₁ m₂ hRadiusTorsorChartData hR0

theorem existsValuationOverBlowupPoint_of_chartAxioms (hB : ChartAxioms k) (hG : GradingProperties k) : ExistsValuationOverBlowupPoint k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H P hP
  have hHI := FractionSubalgebraValuation.radiusTorsorHypotheses_of_torsorDescentHypotheses H
  obtain ⟨-, -, -, -, hr, -, -, -, -, hND, hMono⟩ := id hHI
  obtain ⟨hT, -, hX, -⟩ := H.2.2.2.2.2.2.1
  obtain ⟨R, hRV, j0, -, -, chart, -, hPA0, hPR⟩ := hP
  have hPl : IsLocalSubalgebra P := (hB.spec_iff.1 hPA0).1
  obtain ⟨O, hO, hOP⟩ := hB.val_ex hPl
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hRA⟩ := RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties hB hG K j F W V' Nn Dd r hHI R hRV
  obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hRadiusTorsorChartData (hB.top hRadiusTorsorChartData.1.2.1)
  have hu := RadiusTorsor.transcendental_radiusTorsorUnit h₁ h₂ hr hT
  obtain ⟨O', hO', hdown, hu1, hu2⟩ := FractionSubalgebraValuation.exists_isValuationSubalgebra_extension_isUnit hB hO hu
  have hAO : A ≤ comapBase (K := K) O' := by
    rw [hdown]; exact (RadiusTorsor.le_of_mem_spec hRA).trans (hPR.1.trans hOP.1)
  have hBO : radiusTorsorChart A m₁ m₂ r T ≤ O' := by
    apply RadiusTorsor.normalization_le_of_le _ (hB.val hO').2.1
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact RadiusTorsor.mapToExtensionField_le_of_le_comapBase hAO hx
    · rcases hx with rfl | hx
      · exact hu1
      · rw [Set.mem_singleton_iff.1 hx]; exact hu2
  obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := hB.centre (hB.val hO').1 hBO
  refine ⟨O', hO', ⟨R0, ?_, hdom⟩, ?_⟩
  · rw [hX]; exact ⟨A, m₁, m₂, hRadiusTorsorChartData, hR0⟩
  · rw [hdown]; exact hOP

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
