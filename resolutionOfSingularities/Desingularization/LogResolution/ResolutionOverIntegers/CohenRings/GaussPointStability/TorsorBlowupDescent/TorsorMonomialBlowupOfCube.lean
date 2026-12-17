import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeTorsorLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.RadiusTorsorNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorMonomialDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
universe u

variable (Λ : Type u) [CommRing Λ]

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent in
theorem existsTorsorMonomialBlowupOfCube_of_monomialBlowupsExtend {mt : ℕ} (t : Fin mt → Λ) (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hv : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ)
    (hN2 : NormalizedBlowupCalculus Λ) (hM : ModelProperties Λ) (hLG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularPrincipalOfNormalizedBlowup Λ t) (hCU : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.UnitLocusSubsetBlowupOfTorsorBlowup Λ)
    (hEC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.MonomialBlowupsExtendOnTorsor Λ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ExistsTorsorMonomialBlowupOfCube Λ t := by
  intro K K' _ _ _ _ _ _ _ _ j F hsc μ F' I U m mm0 mm hcube hleaf hgen hmm0 hlev hmm
  obtain ⟨hm0, -, -, -, -, hne, hinv, hgood, htors⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.RadiusTorsorOfBlowup.radiusTorsorHypotheses_normalizedBlowup_of_isRegularInvariantOpen hb hv hI hN hN2 hLG hsc hleaf hgen
  obtain ⟨W, hW, hWo⟩ := LogBlowupUnitLocus.logBlowupOpenInModel_of_normalizedBlowupProperties Λ hM hN K j F (normalizedBlowup F.X I) U (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m) ⟨I, hleaf.1, rfl⟩
    hleaf.2.1 hleaf.2.2.2.1 hleaf.2.2.2.2 hm0.1 hm0.2.1 hm0.2.2
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m, W, pullback U (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.numPowIdeal F m), pullback U (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m), hm0, hW,
    hWo, hne, hinv, hgood, htors, fun Fp hFp hVne => ?_⟩
  obtain ⟨J1, O, a, b, hJ1, hJ1i, hJ1m, hO, hOi, ha, hb', hsub⟩ :=
    hCU K K' j F μ F' I U m mm0 mm W hcube hleaf hgen hmm0 hlev hmm hm0 hW hWo hne hinv hgood htors Fp hFp hVne
  have hOne : O.Nonempty := by
    obtain ⟨x, hx⟩ := hVne
    obtain ⟨R1, hR1, -⟩ := hsub hx
    obtain ⟨R0, hR0, -⟩ := hR1
    exact ⟨R0, hR0⟩
  have hr : 0 < m.num.D * m.den.D := Nat.mul_pos m.num.pos m.den.pos
  obtain ⟨mp, hmpI, hmpi, hmpm, hVpO, hVpi⟩ :=
    hEC K K' j F hsc W (normalizedBlowup U (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) (pullback U (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.numPowIdeal F m))
      (pullback U (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) (m.num.D * m.den.D) μ Fp J1 O a b
      hW hWo hne hinv hgood hr htors hFp hJ1 hJ1i hJ1m hO hOne hOi ha hb'
  exact ⟨mp, normalizedBlowup (normalizedBlowup O a) b, hmpI, hmpi, hmpm, hVpO, hVne.mono hsub, hVpi, hsub⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
