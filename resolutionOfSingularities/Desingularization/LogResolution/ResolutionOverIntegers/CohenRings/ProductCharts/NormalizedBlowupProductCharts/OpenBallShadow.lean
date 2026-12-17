import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowPremises
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallTransitivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumOfIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ZariskiChartsOfWindows
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ClosedBallSubsetOfWindowPremises : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop),
  WindowPremises κ t Vp F → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ClosedRadiusBallSubsetUnitBall Vp t F eqv

theorem openBallShadowExists_of_closedBallSubset (hFN : FiniteNormalization Λ) (hT5 : ClosedBallSubsetOfWindowPremises Λ p κ red s t φ) : OpenBallShadowExists Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ Vp j F eqv V T r₀ hP hW P hPz Q hQ
  have hAC : MonicPolynomialsHaveRoots Vp := hP.2.2.2.2.2.2
  have hCy : UntiltFieldIsValued Vp := hP.2.2.2.1
  have hp : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hm : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hv : VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  obtain ⟨c, jj, jj', τ, τ', hjP, hjQ, hsc, hd⟩ := hQ
  have hd' : chartDistance Vp c.C jj jj' < (untiltIdealNorm V T P).toNNReal := by simpa using hd
  have hQc : InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal false :=
    ⟨c, jj, jj', τ, τ', hjP, hjQ, hsc, by simp only [Bool.false_eq_true, if_false]; exact hd'.le⟩
  have hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback F.X F.π) V P Q := hT5 hB K Vp F eqv hP hAC V T r₀ hW P hPz Q hQc
  obtain ⟨⟨W0, hW0, hVW0⟩, hsnc, -⟩ := hW
  obtain ⟨hW0var, -⟩ := hm.var hW0
  have hXdom : ∀ S ∈ V, ∃ R2 ∈ F.X, Dominates S R2 := by
    obtain ⟨J0, -, hJ0⟩ := hW0
    intro S hS
    have h := hVW0.1 hS
    rw [hJ0] at h
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.InvertibleBoundaryChart.exists_dominates_of_mem_normalizedBlowup h
  obtain ⟨R, hRV, cQ, h, hpts, -⟩ := exists_shadow_mem_boundaryPoints_inUnitBall hv hp hm F hW0 hVW0.1 hXdom hsnc P hPz Q hD
  have hQA : ∀ a ∈ c.A, a ∈ Q.R ∧ Q.seminorm a ≤ 1 := fun a ha => hjQ.1 a ha
  obtain ⟨RA, hRA, hcRA⟩ := hp.cen_ex (w := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hCy Q) (A := c.A)
    (fun a ha => (hQA a ha).1) (fun f hf => (hQA f hf).2)
  have hcA : IsCenter Q RA := hcRA
  have hEq : R = RA := isCenter_unique hp hW0var (hVW0.1 hRV) (hVW0.1 (c.sub hRA)) cQ hcA
  have hAR : ∀ a ∈ c.A, a ∈ localizedSupport Q h := by
    intro a ha
    apply le_localizedSupport Q h
    rw [hEq]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum.CoherentIdealMembership.le_of_mem_spec hRA ha
  refine ⟨shadow Q h, hpts, ⟨c, jj, jj', τ, τ', hjP, ⟨fun a ha => ?_, hjQ.2.1, fun a s hs => ?_⟩, hsc, hd⟩,
    fun J hJ => (untiltIdealNorm_shadow hp hW0var hVW0.1
      (fun R0 hR0 f hf => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum.CoherentIdealMembership.mem_of_mem_isCoherentIdeal hVW0.2 hJ hR0 hf) h cQ hRV ⟨le_rfl, subset_rfl⟩).symm⟩
  · refine ⟨hAR a ha, ?_⟩
    show (shadow Q h).seminorm a ≤ 1
    rw [shadow_seminorm Q h (hAR a ha)]
    exact (hQA a ha).2
  · obtain ⟨_, he⟩ := hjQ.2.2 a s hs
    exact ⟨hAR _ a.2, he⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
