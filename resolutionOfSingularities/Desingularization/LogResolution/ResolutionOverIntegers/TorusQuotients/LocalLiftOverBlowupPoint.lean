import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroIdealPrincipality
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroTorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (k : Type u) [CommRing k]

theorem existsLocalLiftOverBlowupPoint_of_chartAxioms (hB : ChartAxioms k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hK : KrullDomainProperty k) (hnf : NormalizationFinite k)
    (hQ : WeightZeroIdealIsAdmissible k) : ExistsLocalLiftOverBlowupPoint k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H P hP O' hO'v hex hO'P
  obtain ⟨R0, hR0, hO'R0⟩ := hex
  obtain ⟨hW, hV', hne, hinv, hr, ht, htors, hJ⟩ := id H
  have hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' Nn Dd r := ⟨hW, hV', hne, hinv, hr, ht⟩
  obtain ⟨hTt, hTa, hX, -, -, hup, hTd, hU⟩ := id htors
  have hVv := TorsorBlowupDescent.isNormalVariety_of_torsorDescentHypotheses hV hN H
  have hO'loc : IsLocalSubalgebra O' := (hB.val hO'v).1
  have hO'n : IsNormal O' := (hB.val hO'v).2.1
  have hdloc : IsLocalSubalgebra (comapBase (K := K) O') := TorsorBlowupDescent.isLocalSubalgebra_comapBase hO'loc
  have hR0t : R0 ∈ radiusTorsorOfIdeals F.G V' Nn Dd r T := hX ▸ hR0
  obtain ⟨A, m₁, m₂, hD, hR0B⟩ := id hR0t
  obtain ⟨-, -, -, -, -, -, -, -, -, hND, hMono⟩ := id hH
  obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hB.top hD.1.2.1)
  have hq : m₁ / m₂ ∈ A := hB.mem_local.2 fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1
  have hR0A : comapBase (K := K) R0 ∈ spec A :=
    radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty k hB hK K j F W V' Nn Dd r hH K' T hTt hTa R0 hR0t A m₁ m₂ hD hR0B
  obtain ⟨R, hR, -, -, -, -, -, -, hPR⟩ := id hP
  have hO'R0d : Dominates (comapBase (K := K) O') (comapBase (K := K) R0) := TorsorBlowupDescent.dominates_comapBase hO'R0
  have hRe : comapBase (K := K) R0 = R :=
    hV.dom_eq hVv (hD.2.2.1 hR0A) hR hdloc hO'R0d (TorsorBlowupDescent.dominates_trans hO'P hPR)
  have hRA : R ∈ spec A := hRe ▸ hR0A
  have hAP : A ≤ P := (RadiusTorsor.le_of_mem_spec hRA).trans hPR.1
  have hJbI := (hQ K K' j F W V' Nn Dd r T F' Jp H).1
  have hNv : IsNormalVariety (normalizedBlowup V' (weightZeroPowIdeal F'.X Jp r)) := (hN.var hVv hJbI).1
  obtain ⟨N1, hN1c, hPN1, hN1sub⟩ := (hV.above hNv hD.1.1).1.2 P ⟨hP, hAP⟩
  have hAN1 : A ≤ N1 := fun a ha => hB.mem_local.2 fun R1 hR1 => (hN1sub hR1).2 ha
  have hN1P : N1 ≤ P := RadiusTorsor.le_of_mem_spec hPN1
  have hq1 : m₁ / m₂ ∈ N1 := hAN1 hq
  have hBc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (radiusTorsorChart N1 m₁ m₂ r T) :=
    RadiusTorsor.isNormalAffineChart_radiusTorsorChart hnf hN1c h₁ h₂ hr hq1 hTa
  have huO : IsUnitIn O' (radiusTorsorUnit m₁ m₂ r T) := TorsorBlowupDescent.isUnitIn_mono hO'R0.1 (hU A m₁ m₂ hD R0 hR0B)
  have hBO : radiusTorsorChart N1 m₁ m₂ r T ≤ O' :=
    RadiusTorsorChart.radiusTorsorChart_le_of_isIntegrallyClosed hO'n (hN1P.trans hO'P.1) huO.1 huO.2.2
  obtain ⟨Q, ⟨hQB, hO'Q⟩, -⟩ := hB.centre hO'loc hBO
  obtain ⟨hQl, hQn, -⟩ := hB.pt ⟨_, hBc, hQB⟩
  have hQN1 : comapBase (K := K) Q ∈ spec N1 :=
    LaurentAdjoin.comapBase_mem_spec_of_mem_spec_normalization hB hK hN1c (u := radiusTorsorUnit m₁ m₂ r T) (RadiusTorsor.transcendental_radiusTorsorUnit h₁ h₂ hr hTt) hQB
  have hQP : comapBase (K := K) Q = P := by
    obtain ⟨P', -, huniq⟩ := hB.centre hdloc (hN1P.trans hO'P.1)
    exact (huniq _ ⟨hQN1, TorsorBlowupDescent.dominates_comapBase hO'Q⟩).trans (huniq _ ⟨hPN1, hO'P⟩).symm
  have hCB : radiusTorsorChart A m₁ m₂ r T ≤ radiusTorsorChart N1 m₁ m₂ r T :=
    RadiusTorsorChart.radiusTorsorChart_mono hAN1 m₁ m₂ r T
  obtain ⟨R1, ⟨hR1, hQR1⟩, -⟩ := hB.centre hQl (hCB.trans (RadiusTorsor.le_of_mem_spec hQB))
  refine ⟨Q, hQl, hQn, hO'Q, hQP, R1, ?_, hQR1⟩
  rw [hX]
  exact ⟨A, m₁, m₂, hD, hR1⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
