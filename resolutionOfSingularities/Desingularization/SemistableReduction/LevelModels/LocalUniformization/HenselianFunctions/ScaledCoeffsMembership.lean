import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialDenominator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω)

def ScaledCoeffsMem (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (y : Ω) : Prop := ∀ hy : y ∈ L, ∀ e, z ^ e * A.coeff e ⟨y, hy⟩ ∈ S

theorem scaledCoeffsMem_add {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {y y' : Ω} (h : ScaledCoeffsMem A z S y) (h' : ScaledCoeffsMem A z S y') (hy : y ∈ L) (hy' : y' ∈ L) :
    ScaledCoeffsMem A z S (y + y') := fun hyy e => by
  have : (⟨y + y', hyy⟩ : L) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
  rw [this, coeff_add, mul_add]; exact Subalgebra.add_mem _ (h hy e) (h' hy' e)

theorem scaledCoeffsMem_mul {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {y y' : Ω} (h : ScaledCoeffsMem A z S y) (h' : ScaledCoeffsMem A z S y') (hy : y ∈ L) (hy' : y' ∈ L) :
    ScaledCoeffsMem A z S (y * y') := fun hyy e => by
  have : (⟨y * y', hyy⟩ : L) = ⟨y, hy⟩ * ⟨y', hy'⟩ := rfl
  rw [this, coeff_mul, Finset.mul_sum]
  refine Subalgebra.sum_mem _ (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have : z ^ e * (A.coeff p.1 ⟨y, hy⟩ * A.coeff p.2 ⟨y', hy'⟩) =
      (z ^ p.1 * A.coeff p.1 ⟨y, hy⟩) * (z ^ p.2 * A.coeff p.2 ⟨y', hy'⟩) := by rw [← hp, pow_add]; ring
  rw [this]; exact Subalgebra.mul_mem _ (h hy _) (h' hy' _)

theorem scaledCoeffsMem_algebraMap (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (r : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) :
    ScaledCoeffsMem A z S (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω r) := fun hy e => by
  have : (⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω r, hy⟩ : L) = algebraMap k L (r : k) := rfl
  rw [this, coeff_algebraMap]
  split_ifs with he
  · subst he; rw [pow_zero, one_mul]; exact S.algebraMap_mem r
  · rw [mul_zero]; exact S.zero_mem

theorem scaledCoeffsMem_inv (C' : ValuationChart (normValuation Ω) L) {y : Ω} (h : ScaledCoeffsMem A z C'.R y) (hy : y ∈ L) (hyi : y⁻¹ ∈ C'.R)
    (hy0 : y ≠ 0) : ScaledCoeffsMem A z C'.R y⁻¹ := fun hyy e => by
  have hgood : NormalizedCoeffsMemRing A z C' ⟨y, hy⟩ := ⟨hy0, fun e => by
    unfold normalizedCoeff; rw [div_eq_mul_inv]; exact Subalgebra.mul_mem _ (h hy e) hyi⟩
  have hinv := hgood.inv A z C'
  have : (⟨y⁻¹, hyy⟩ : L) = (⟨y, hy⟩ : L)⁻¹ := by apply Subtype.ext; simp
  rw [this]
  have h2 := hinv.2 e
  unfold normalizedCoeff at h2
  rw [IntermediateField.coe_inv, div_inv_eq_mul] at h2
  have : z ^ e * A.coeff e (⟨y, hy⟩ : L)⁻¹ = (z ^ e * A.coeff e (⟨y, hy⟩ : L)⁻¹ * (y : Ω)) * y⁻¹ := by
    field_simp
  rw [this]; exact Subalgebra.mul_mem _ h2 hyi

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
