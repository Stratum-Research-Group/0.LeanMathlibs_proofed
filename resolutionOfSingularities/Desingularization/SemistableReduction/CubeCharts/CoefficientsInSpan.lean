import Desingularization.SemistableReduction.CubeCharts.ProductCubeProperties
import Desingularization.SemistableReduction.CubeCharts.LocalRingNormalizationProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.LogBlowupOfCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ Desingularization.LogRegularModels.spanIn R S := fun _ hx =>
  Submodule.subset_span hx

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 ha

theorem spanIn_self (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R (R : Set K) = R :=
  Set.Subset.antisymm (spanIn_subset_of_subset subset_rfl) (subset_spanIn _ _)

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.span_mono h

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) :
    Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn S T := by
  apply Set.Subset.antisymm
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      induction hy using Submodule.span_induction with
      | mem z hz => exact subset_spanIn S T hz
      | zero => exact (Submodule.span S T).zero_mem
      | add a b _ _ ha hb => exact (Submodule.span S T).add_mem ha hb
      | smul r a _ ha =>
        have : r • a = (⟨r, h r.2⟩ : S) • a := by rw [Subalgebra.smul_def, Subalgebra.smul_def]
        rw [this]; exact (Submodule.span S T).smul_mem _ ha
    | zero => exact (Submodule.span S T).zero_mem
    | add a b _ _ ha hb => exact (Submodule.span S T).add_mem ha hb
    | smul r a _ ha => exact (Submodule.span S T).smul_mem _ ha
  · exact spanIn_mono (subset_spanIn R T)

theorem mul_mem_spanIn_singleton {R : Subalgebra k K} {m r : K} (hr : r ∈ R) : r * m ∈ Desingularization.LogRegularModels.spanIn R {m} := by
  have : r * m = (⟨r, hr⟩ : R) • m := rfl
  rw [this]; exact (Submodule.span R {m}).smul_mem _ (Submodule.subset_span rfl)

theorem hasCoeffsIn_mono {σ : Type} {S T : Set K} (h : S ⊆ T) {F : MvPowerSeries σ K} (hF : HasCoeffsIn S F) :
    HasCoeffsIn T F := fun d => h (hF d)

theorem hasCoeffsIn_mul {σ : Type} (S : Subalgebra k K) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (S : Set K) F) (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact S.sum_mem fun p _ => S.mul_mem (hF _) (hG _)

theorem hasCoeffsIn_C {σ : Type} (S : Subalgebra k K) {a : K} (ha : a ∈ S) :
    HasCoeffsIn (S : Set K) (C (σ := σ) a) := by
  classical
  intro d
  rw [coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem hasCoeffsIn_X {σ : Type} (S : Subalgebra k K) (i : σ) : HasCoeffsIn (S : Set K) (X i : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_X]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_spanIn_C_mul {σ : Type} {R : Subalgebra k K} {m : K} {u : MvPowerSeries σ K}
    (hu : HasCoeffsIn (R : Set K) u) : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (C m * u) := by
  intro d
  rw [coeff_C_mul, mul_comm]
  exact mul_mem_spanIn_singleton (hu d)

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

end
end Desingularization.SemistableReduction.CubeTranslations.LogBlowupOfCube
