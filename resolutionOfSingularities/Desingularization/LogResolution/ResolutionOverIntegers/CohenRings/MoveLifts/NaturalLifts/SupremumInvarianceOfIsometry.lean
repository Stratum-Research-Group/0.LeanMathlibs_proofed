import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.CoherentIdealSubset
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MonotoneOnBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveBallInvariance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

theorem supInvariantUnderMovesOnChartData_of_moveIsometry (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hI : MoveIsometryOnChartData Λ p κ red s t φ) (hB : BallEqOfMemBall Λ p κ red s t φ) (hMB : MonotoneOnBalls Λ p κ red s t φ) (hMM : MonomialNormConstantAlongMove Λ p κ red s t φ)
    (hS : IsOpenMoveSymmetric Λ p κ red s t φ) (hN : ExistsTubePointWithSameIdealNorms Λ p κ red s t φ) (hT : MemTubeOfMemBall Λ p κ red s t φ) : SupInvariantUnderMovesOnChartData Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V I T hN1 hTm O _ _ _ Vp hTCG hAC hStd hBO hSupFinite hCy hStab hPT P hP
  have hIdealSubsetRing : ∀ R ∈ V, I R ⊆ (R : Set K') := CoherentIdealSubset.coe_subset_of_isCoherentIdeal hStab.1 hStd.2.2.2.choose_spec.2
  have hTC : HasLocalExpansionDataOnBoundary p F₀ N X' V Vp := hTCG.hasLocalExpansionDataOnBoundary
  have hmono : ∀ R ∈ V, ∃ m ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R, T R = spanIn R {m} := hTm.2.2
  have hr1 : Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P) < 1 := Real.toNNReal_lt_one.2 (hPT P hP).2
  have hπ0 : (0 : ℝ) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X'.F.X X'.F.π) P := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
    apply Real.sSup_nonneg
    rintro x ⟨R, -, -, f, -, rfl⟩
    unfold UntiltPoint.seminorm; split_ifs <;> simp
  have hπr : Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X'.F.X X'.F.π) P) < Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P) :=
    (Real.toNNReal_lt_toNNReal_iff (lt_of_le_of_lt hπ0 (hPT P hP).1)).2 (hPT P hP).1
  constructor
  · intro Q hQ
    have hTQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P := hMM hW K K' F₀ N X' V hN1 O Vp hTC hAC hStd P Q T hP hQ hmono
    have hQV : Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := Vp) (t := t) X'.F V := by
      obtain ⟨R, hRV, hSG, -⟩ := hStd.2.2.1.2 P hP Q hQ
      exact ⟨hQ.2.1.1, hQ.2.1.2.1, ⟨R, hRV, hSG.2.1⟩, hQ.2.1.2.2.2⟩
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm
    rw [hTQ]
    congr 1
    ext x
    constructor
    · rintro ⟨Q', hQ', rfl⟩
      obtain ⟨Q'', hQ''V, hQ''b, hQ''J⟩ := hN hW K K' F₀ N X' V hN1 O Vp hTC hAC hStd Q Q' _ hQV hr1 hQ'
      obtain ⟨P', hP'b, hmv⟩ := hI hW K K' F₀ N X' V hN1 O Vp hTCG hAC hStd hBO hSupFinite hCy P Q Q'' _ false hP hQ hQ''V hπr
        hr1.le (fun _ => hr1) hQ''b
      have hP'V := hT hW K K' F₀ N X' V hN1 O Vp hTC hAC hStd P P' _ false hP hP'b hmv.1
      exact ⟨P', hP'b, by rw [← hQ''J I hIdealSubsetRing]; exact hStab.2.2.2 P' hP'V Q'' hmv⟩
    · rintro ⟨P', hP', rfl⟩
      obtain ⟨P'', hP''V, hP''b, hP''J⟩ := hN hW K K' F₀ N X' V hN1 O Vp hTC hAC hStd P P' _ hP hr1 hP'
      obtain ⟨hQP, hπQ⟩ := hS hW K K' F₀ N X' V hN1 O Vp hTC hAC hStd P Q hP hQ
      have hπr' : Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X'.F.X X'.F.π) Q) < Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P) := by
        rw [hπQ]; exact hπr
      obtain ⟨Q', hQ'b, hmv⟩ := hI hW K K' F₀ N X' V hN1 O Vp hTCG hAC hStd hBO hSupFinite hCy Q P P'' _ false hQV hQP hP''V hπr'
        hr1.le (fun _ => hr1) hP''b
      have hQ'V := hT hW K K' F₀ N X' V hN1 O Vp hTC hAC hStd Q Q' _ false hQV hQ'b hmv.1
      exact ⟨Q', hQ'b, by rw [← hP''J I hIdealSubsetRing]; exact hStab.2.2.2 Q' hQ'V P'' hmv⟩
  · intro Q hQ
    have hTQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P :=
      hMB hW K K' F₀ N X' V hN1 O Vp hTC hAC hStd P Q _ T hP hr1 hQ hmono
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm
    rw [hTQ]
    congr 1
    ext x
    constructor
    · rintro ⟨Q', hQ', rfl⟩
      exact ⟨Q', (hB hW K K' F₀ N X' V hN1 O Vp hTC hAC hStd P Q Q' _ hP hr1 hQ).2 hQ', rfl⟩
    · rintro ⟨Q', hQ', rfl⟩
      exact ⟨Q', (hB hW K K' F₀ N X' V hN1 O Vp hTC hAC hStd P Q Q' _ hP hr1 hQ).1 hQ', rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
