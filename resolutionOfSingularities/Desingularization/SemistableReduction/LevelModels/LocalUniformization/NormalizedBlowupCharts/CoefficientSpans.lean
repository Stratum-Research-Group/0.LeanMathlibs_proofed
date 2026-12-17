import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogBlowupCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NormalizationAdjoinUnionHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeLogBlowupDeformation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem subset_span (R : Subalgebra vk.integer K) (S : Set K) : S ⊆ span R S := fun _ hx =>
  Submodule.subset_span hx

theorem span_subset_of_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 ha

theorem span_coe_eq_self (R : Subalgebra vk.integer K) : span R (R : Set K) = R :=
  Set.Subset.antisymm (span_subset_of_subset subset_rfl) (subset_span _ _)

theorem span_mono {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ T) : span R S ⊆ span R T :=
  Submodule.span_mono h

theorem span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) :
    span S (span R T) = span S T := by
  apply Set.Subset.antisymm
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      induction hy using Submodule.span_induction with
      | mem z hz => exact subset_span S T hz
      | zero => exact (Submodule.span S T).zero_mem
      | add a b _ _ ha hb => exact (Submodule.span S T).add_mem ha hb
      | smul r a _ ha =>
        have : r • a = (⟨r, h r.2⟩ : S) • a := by rw [Subalgebra.smul_def, Subalgebra.smul_def]
        rw [this]; exact (Submodule.span S T).smul_mem _ ha
    | zero => exact (Submodule.span S T).zero_mem
    | add a b _ _ ha hb => exact (Submodule.span S T).add_mem ha hb
    | smul r a _ ha => exact (Submodule.span S T).smul_mem _ ha
  · exact span_mono (subset_span R T)

theorem hasCoeffsIn_mono {σ : Type} {S T : Set K} (h : S ⊆ T) {F : MvPowerSeries σ K} (hF : HasCoeffsIn S F) :
    HasCoeffsIn T F := fun d => h (hF d)

theorem hasCoeffsIn_mul {σ : Type} (S : Subalgebra vk.integer K) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (S : Set K) F) (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact S.sum_mem fun p _ => S.mul_mem (hF _) (hG _)

theorem hasCoeffsIn_C {σ : Type} (S : Subalgebra vk.integer K) {a : K} (ha : a ∈ S) :
    HasCoeffsIn (S : Set K) (C (σ := σ) a) := by
  classical
  intro d
  rw [coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem hasCoeffsIn_X {σ : Type} (S : Subalgebra vk.integer K) (i : σ) : HasCoeffsIn (S : Set K) (X i : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_X]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeLogBlowupDeformation
