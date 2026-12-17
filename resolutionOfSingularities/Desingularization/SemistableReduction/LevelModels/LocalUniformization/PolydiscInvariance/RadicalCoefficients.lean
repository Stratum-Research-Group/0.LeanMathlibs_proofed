import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ConstantDeformations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem scalesByUnit_of_mem_monomials (hK : CoeffPreservationProperties vk) {R : Subalgebra vk.integer K} (hRpt : IsPoint R) {p : K} (hpR : p ∈ R) (hp0 : p ≠ 0)
    (q : LocalPresentation vk K) (hq : MapsCoeffsInto q.τ (R : Set K) ∧ ScalesByUnit (R : Set K) q.τ p) {a : K} (ha : a ∈ monomials (principalIdeal p) R) :
    ScalesByUnit (R : Set K) q.τ a := by
  obtain ⟨haR, ha0, hsub⟩ := ha
  have hp1 : p ∈ radical R {a} := hsub (Submodule.subset_span rfl)
  obtain ⟨n, hn⟩ := hp1.2
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  have hr' : a * (r : K) = p ^ n := by rw [← hr, mul_comm]; rfl
  refine hK.kmono q.τ (m := a) (m' := (r : K)) q.id0 q.lev hRpt hq.1 haR r.2 ?_ ?_
  · rw [hr']; exact pow_ne_zero _ hp0
  · rw [hr']; exact scalesByUnit_pow hq.2 n

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant
