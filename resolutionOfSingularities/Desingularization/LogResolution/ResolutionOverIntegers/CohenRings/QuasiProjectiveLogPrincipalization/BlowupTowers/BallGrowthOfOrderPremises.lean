import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusTowerHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupBallContainsScaledBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.IdealNormOnUnitDisc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusHypothesisPersistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogChartRadiusShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallPropertyOfOrderPremises
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ballSubsetNextLevelBall_of_ballPropertyOfOrderPremises (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hG : BallPropertyOfOrderPremises Λ p κ red s t φ) : BallSubsetNextLevelBall Λ p κ red s t φ := by
  intro K _ _ _ j F O _ _ _ Vp hOP hAC V I J D T If r₀ M L tw i hi P hPi r hr0 hr1 Q hQ
  have hBW : FrobeniusLiftBase Λ p κ red s t φ := hOP.1
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hBW
  have hB := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hBW
  have hV := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hBW
  have hI := BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hBW
  have hN := BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hBW hFN
  have hM := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hBW hFN
  have hP := BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hBW
  have hδ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DimAddPDegreeDescendsOnModels p F := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeDescendsAllFrames_of_finiteNormalization Λ p κ red s t φ hFN hBW K j F hOP.2.2.1
  obtain ⟨hw0, -, -, -, hT⟩ := tw
  have hst : ∀ k < L, ∀ R ∈ V (k + 1), ∃ R₀ ∈ V k, Dominates R R₀ := by
    intro k hk R hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := (hT k hk).2.1.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have hPc : ∀ k ≤ i + 1, ∃ R ∈ V k, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R :=
    WindowHypotheses.exists_isCenter_of_le_of_dominates hst P (i + 1) (by omega) hPi.1.2.2.1
  have hne : ∀ k ≤ i + 1, (V k).Nonempty := fun k hk => by
    obtain ⟨R, hR, -⟩ := hPc k hk; exact ⟨R, hR⟩
  have hov := WindowHypotheses.liesOver_zero hst
  have hV0 : IsNormalVariety (V 0) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw0 (hne 0 (Nat.zero_le _))
  have hTidl : IsCoherentIdeal (V 0) T := hw0.2.2.2.2.2.1.1
  have h1 := radiusHypothesisPersists_of_chartAxioms (Vp := Vp) (t := t) F (fun _ _ => False) (fun _ => True) hB hV hI hN hM hδ
  have hEK : EquivarianceIsPreserved (Vp := Vp) (t := t) F (fun _ _ => False) (fun _ => True) := fun _ _ _ _ _ _ _ _ _ => trivial
  have hW : ∀ k ≤ i, WindowHypotheses (p := p) F (fun _ => True) (V k) (pullback (V 0) T) r₀ := by
    intro k
    induction k with
    | zero => intro _; exact WindowHypotheses.windowHypotheses_congr F (fun R hR => (hI.pull_self hV0 hTidl hR).symm) hw0
    | succ k ih =>
      intro hk
      have hwk := ih (by omega)
      have hVk : IsNormalVariety (V k) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hwk (hne k (by omega))
      have hts := hT k (by omega)
      have h := h1 hAC hEK (V k) (V (k + 1)) (pullback (V 0) T) (I k) r₀ hwk (Or.inl ⟨hts.1, hts.2.1⟩)
        hts.2.2.1 hts.2.2.2.1
      exact WindowHypotheses.windowHypotheses_congr F (fun R hR => hI.pull_pull hV0 hVk (hov k (by omega))
        (WindowHypotheses.isLocalSubalgebra_of_isOpenSubspace hts.2.1 hR) (hst k (by omega) R hR)) h
  have hwi := hW i le_rfl
  have hVi : IsNormalVariety (V i) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hwi (hne i (by omega))
  have hts := hT i hi
  have hUntiltNormPullback : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) T) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P :=
    WindowHypotheses.untiltIdealNorm_pullback hP hV0 hVi (hov i (by omega)) hTidl P (hPc i (by omega))
  have hPVi : P ∈ boundaryPoints (Vp := Vp) (t := t) F (V i) := LogLiftComposition.mem_untiltPoints_of_isOpenIn_normalizedBlowup F hts.2.1 hPi
  set ρ : NNReal := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) T) P).toNNReal with hρdef
  have hρ : ρ ≤ 1 := by
    rw [hρdef, Real.toNNReal_le_one]; exact LogLiftComposition.untiltIdealNorm_le_one F hwi.2.2.2.2.2.1 P
  have hQ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V i) (AlgHom.id Λ K) P Q (ρ * r.toNNReal) true := by
    rw [hρdef, hUntiltNormPullback, ← Real.toNNReal_mul (WindowHypotheses.untiltIdealNorm_nonneg _ _ _)]; exact hQ
  exact hG K j F O Vp hOP hAC hOP.2.2.2.2.1 (V i) (V (i + 1)) (I i) hwi.1 hwi.2.1 hts.1.1 hts.1.2.2.1 hts.2.1
    hts.2.2.2.1 P hPi ρ hρ (fun Q' hQ' hQ'Z => hts.1.2.2.2 P hPVi Q' ⟨Or.inr hQ', hQ'Z⟩) r.toNNReal
    (Real.toNNReal_pos.2 hr0) (Real.toNNReal_le_one.2 hr1) Q hQ'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
