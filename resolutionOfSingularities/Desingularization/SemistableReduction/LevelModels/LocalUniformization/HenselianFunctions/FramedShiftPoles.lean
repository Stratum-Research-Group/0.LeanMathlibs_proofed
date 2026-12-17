import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RingBallSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalIdempotent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartsResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EqualizerField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def FramedShiftPoleDivisibility : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω →
  ∀ (L : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω) (A : FormalFlow L) (z : Ω) (j : Fin N) (Φ : ParameterFamily L a)
  (C : ValuationChart (normValuation Ω) L), IsGaussTuple (normValuation Ω) L.val a 1 → IsFlowFamily A z j Φ → A.IsContractiveOnDisc ‖z‖₊ → IsStableUnder C a Φ.g →
  (∃ A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ A.Sg ∧ C.HasMonomialDenominatorsOver A₀) →
  (A.Sg : Set Ω) ⊆ C.R → z ∈ C.R → ‖z‖ < 1 → C.IsGroundMaximalIdealMultiple z →
  ∀ (n : L) (μ : Ω), (n : Ω) ∈ A.Sg → C.IsMonomial μ → μ ∈ C.R →
    Φ.g n / μ ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) → ∀ e, z ^ e * A.coeff e n / μ ∈ C.R
end

namespace Jets
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem coeff_mem_of_antidiagonal_sum_mem (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (F β ν : ℕ → Ω) (hβ0 : β 0 = 1) (hβ : ∀ e, β e ∈ R)
    (hν : ∀ e, ν e ∈ R) (h : ∀ e, ν e = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, F p.1 * β p.2) : ∀ e, F e ∈ R := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have h1 := h e
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, hβ0,
      mul_one] at h1
    have h2 : F e = ν e - ∑ i ∈ Finset.range e, F i * β (e - i) := by rw [h1]; ring
    rw [h2]
    exact sub_mem (hν e) (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) (hβ _))

theorem pow_mul_coeff_mul_div_mul_eq_sum {L : IntermediateField k Ω} (A : FormalFlow L) (z m₁ m₂ : Ω) (f b : L) (e : ℕ) :
    z ^ e * A.coeff e (f * b) / (m₁ * m₂) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, (z ^ p.1 * A.coeff p.1 f / m₁) * (z ^ p.2 * A.coeff p.2 b / m₂) := by
  rw [FlowRingFormIffBallForm.coeff_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

theorem zpow_mem_of_inv_mem (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) {t : Ω} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (m : ℤ) : t ^ m ∈ S := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem ht n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem hti _

theorem ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {b : Ω} (hb : C.IsMonomial b) : b ≠ 0 :=
  hb.ne_zero

theorem isMonomial_mul {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {b b' : Ω} (hb : C.IsMonomial b)
    (hb' : C.IsMonomial b') : C.IsMonomial (b * b') :=
  hb.mul hb'

theorem isMonomial_boundaryCoord {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (i : Fin C.r) : C.IsMonomial (C.x i) :=
  C.isMonomial_boundaryCoord i

end Jets
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
