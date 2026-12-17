import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Stage.Hypotheses
import LargeCharacteristic.Excellent.Stage.Chain

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

namespace Excellent

theorem exists_lastStage_excellent {k : Type u} [Field k] {d : ℕ} (I : ExcStageInvariant k d)
    (hstab : ExcellentFiniteTypeStable k) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (hX : ExcellentHypotheses d X) (U₀ : Set X) (II : X.IdealSheafData)
    (h : StageHypotheses U₀ II) : ∃ st : Stage X, st.IsLast U₀ II := by
  have : Fact (ExcellentFiniteTypeStable k) := ⟨hstab⟩
  obtain ⟨st₁, -, h₁⟩ := exists_firstStage f hX h
  obtain ⟨st₂, h₂, hmu⟩ := phaseOne_reaches_end f I hX h st₁ h₁
  exact phaseTwo_reaches_last f hX h st₂ (isPhaseTwo_of_forall_ioMu_eq_one f I hX h st₂ h₂ hmu)

end Excellent

end LargeCharacteristic

end
