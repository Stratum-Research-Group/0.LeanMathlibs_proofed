import Desingularization.WeakFactorization.LogChartChanges.KeepingFreeCoordinates
import Desingularization.LogResolution.RegularSystemMonomials.DilatationSpans
import Desingularization.Statements
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.LogChartChanges
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (j : Fin r) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Pi.single j 1) = (e j : K) := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  rw [Finset.prod_eq_single j (fun i _ hi => by simp [Pi.single_apply, hi]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

theorem laurentMonomial_mem {R : Subalgebra k K} {r : ℕ} (e : Fin r → Kˣ) (he : ∀ j, (e j : K) ∈ R) (v : Fin r → ℤ)
    (hv : ∀ j, v j < 0 → _root_.Desingularization.LogRegularModels.IsUnitIn R (e j)) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e v ∈ R := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  rw [Units.coe_prod]
  refine Subalgebra.prod_mem R (fun i _ => ?_)
  rw [Units.val_zpow_eq_zpow_val]
  rcases le_or_gt 0 (v i) with h | h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [hn, zpow_natCast]
    exact Subalgebra.pow_mem R (he i) n
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat h.le
    rw [hn, zpow_neg, zpow_natCast, ← inv_pow]
    exact Subalgebra.pow_mem R (hv i h).2.2 n

private theorem radical_singleton_subset_of_pow_mem {R : Subalgebra k K} {x z : K}
    (h : ∃ n : ℕ, x ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {z}) :
    _root_.Desingularization.LogRegularModels.radical R {x} ⊆ _root_.Desingularization.LogRegularModels.radical R {z} := by
  obtain ⟨a, ha⟩ := h
  rintro f ⟨hfR, n, hn⟩
  refine ⟨hfR, n * a, ?_⟩
  unfold _root_.Desingularization.LogRegularModels.spanIn at ha hn ⊢
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton] at ha hn ⊢
  obtain ⟨c, hc⟩ := hn
  obtain ⟨d, hd⟩ := ha
  refine ⟨c ^ a * d, ?_⟩
  rw [pow_mul, ← hc, smul_pow, ← hd, mul_smul]

theorem radical_singleton_eq_of_pow_mem {R : Subalgebra k K} {x z : K} (h1 : ∃ n : ℕ, x ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {z})
    (h2 : ∃ n : ℕ, z ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {x}) : _root_.Desingularization.LogRegularModels.radical R {x} = _root_.Desingularization.LogRegularModels.radical R {z} := by
  exact Set.Subset.antisymm (radical_singleton_subset_of_pow_mem h1) (radical_singleton_subset_of_pow_mem h2)

end

end Desingularization.WeakFactorization.LogChartChanges
