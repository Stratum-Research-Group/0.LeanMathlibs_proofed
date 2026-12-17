import Desingularization.SemistableReduction.PolydiscInvariance.FixingExtensionsOfPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem mapsToUnitMultiple_rename (e : σ ≃ σ') (τ : SeriesAlgHom k K σ) {S : Set K} {m : K} (h : MapsToUnitMultiple S τ m) : MapsToUnitMultiple S (rename e τ) m := by
  obtain ⟨u, hu, hu1, hm⟩ := h
  refine ⟨renameEquiv K e u, (hasCoeffsIn_renameEquiv_iff e u S).2 hu, ?_, ?_⟩
  · rw [renameEquiv_eq_rename, constantCoeff_rename, hu1]
  · rw [rename_apply, hm, map_mul, renameEquiv_C]

theorem preservesChart_rename {η : Desingularization.LogRegularModels.SeminormPoint k K} (C₁ : LogCoordinateSystem η) (e : σ ≃ σ') (τ : SeriesAlgHom k K σ) (h : C₁.PreservesChart τ) : C₁.PreservesChart (rename e τ) :=
  ⟨(preservesCoeffs_rename_iff e τ _).2 h.1, fun i => mapsToUnitMultiple_rename e τ (h.2 i)⟩

theorem constSeriesAlgHom_preservesCoeffs (S : Subalgebra k K) : PreservesCoeffs (constSeriesAlgHom k σ : K → MvPowerSeries σ K) (S : Set K) := by
  classical
  intro f hf d
  rw [constSeriesAlgHom_apply, coeff_C]
  split_ifs
  · exact hf
  · exact S.zero_mem

theorem constSeriesAlgHom_mapsToUnitMultiple (S : Subalgebra k K) (m : K) : MapsToUnitMultiple (S : Set K) (constSeriesAlgHom k σ : K → MvPowerSeries σ K) m := by
  classical
  refine ⟨1, fun d => ?_, map_one _, by rw [constSeriesAlgHom_apply, mul_one]⟩
  rw [coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem constSeriesAlgHom_preservesChart {η : Desingularization.LogRegularModels.SeminormPoint k K} (C₁ : LogCoordinateSystem η) : C₁.PreservesChart (constSeriesAlgHom k σ : K → MvPowerSeries σ K) :=
  ⟨constSeriesAlgHom_preservesCoeffs C₁.R, fun i => constSeriesAlgHom_mapsToUnitMultiple C₁.R _⟩

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  have : x = algebraMap A K ⟨x, hx⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem normalization_le (hB : SubalgebraSpectrumProperties k) {A S : Subalgebra k K} (hS : IsNormal S) (hAS : A ≤ S) : Desingularization.LogRegularModels.normalization A ≤ S := by
  rw [Desingularization.LogRegularModels.normalization, Algebra.adjoin_le_iff]
  intro x hx
  apply hS
  rw [hB.normal_val]
  intro O hO hSO
  exact (hB.normal_val.1 hx) O hO (le_trans hAS hSO)

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} (hRS : RegularChartLogCoordCorrespondence k) (C₁ : LogCoordinateSystem η)
include hRS

theorem isMonomial_one : C₁.IsMonomial 1 :=
  ⟨0, by simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, div_one]; exact isUnitIn_one _⟩

theorem isMonomial_mul {f g : K} (hf : C₁.IsMonomial f) (hg : C₁.IsMonomial g) : C₁.IsMonomial (f * g) :=
  ((hRS.mon C₁).2.2.2.1 f g hf hg).1

theorem isMonomial_inv {f : K} (hf : C₁.IsMonomial f) : C₁.IsMonomial f⁻¹ :=
  ((hRS.mon C₁).2.2.2.1 f f hf hf).2.1

theorem isMonomial_pow {f : K} (hf : C₁.IsMonomial f) (n : ℕ) : C₁.IsMonomial (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonomial_one hRS C₁
  | succ n ih => rw [pow_succ]; exact isMonomial_mul hRS C₁ ih hf

theorem isMonomial_zpow {f : K} (hf : C₁.IsMonomial f) (n : ℤ) : C₁.IsMonomial (f ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isMonomial_pow hRS C₁ hf m
  · rw [zpow_neg, zpow_natCast]; exact isMonomial_inv hRS C₁ (isMonomial_pow hRS C₁ hf m)

theorem isMonomial_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, C₁.IsMonomial (f i)) : C₁.IsMonomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isMonomial_one hRS C₁
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isMonomial_mul hRS C₁ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end
end Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
