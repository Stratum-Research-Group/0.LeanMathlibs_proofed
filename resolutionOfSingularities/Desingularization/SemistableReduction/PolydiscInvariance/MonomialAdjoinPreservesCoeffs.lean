import Desingularization.SemistableReduction.PolydiscInvariance.UnitMultipleMaps
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.UnitMultipleMaps
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem preservesCoeffs_and_mapsToUnitMultiple_of_adjoin_monomials (τ : SeriesAlgHom k K σ) (hM : IsDeformation τ) (R R' : Subalgebra k K) {ι : Type*} [Fintype ι] {r' : ℕ} (x : ι → K)
    (hx0 : ∀ i, x i ≠ 0) (hK : PreservesCoeffs τ (R : Set K)) (hS : ∀ i, MapsToUnitMultiple (R : Set K) τ (x i))
    (x' : Fin r' → K) (a : Fin r' → ι → ℤ) (hx' : ∀ i, x' i = ∏ j, x j ^ a i j)
    (hle : R ⊔ Algebra.adjoin k (Set.range x') ≤ R')
    (hloc : ∀ f ∈ R', ∃ g ∈ R ⊔ Algebra.adjoin k (Set.range x'), ∃ h ∈ R ⊔ Algebra.adjoin k (Set.range x'),
      h ≠ 0 ∧ h⁻¹ ∈ R' ∧ f = g / h) :
    PreservesCoeffs τ (R' : Set K) ∧ ∀ i, MapsToUnitMultiple (R' : Set K) τ (x' i) := by
  have hSx : ∀ i, MapsToUnitMultiple (R : Set K) τ (x' i) := fun i => by
    rw [hx' i]; exact mapsToUnitMultiple_prod R τ _ _ fun j _ => mapsToUnitMultiple_zpow R τ (hx0 j) (hS j) _
  set B := R ⊔ Algebra.adjoin k (Set.range x') with hBdef
  have hB : B ≤ imageCoeffSubalgebra B τ := by
    refine sup_le (fun f hf => hasCoeffsIn_mono le_sup_left (hK f hf)) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu, -, he⟩ := hSx i
    change HasCoeffsIn (B : Set K) (τ (x' i))
    intro d; rw [he, coeff_C_mul]
    exact B.mul_mem (le_sup_right (a := R) (Algebra.subset_adjoin ⟨i, rfl⟩)) (le_sup_left (b := Algebra.adjoin k (Set.range x')) (hu d))
  refine ⟨fun f hf => ?_, fun i => mapsToUnitMultiple_mono (le_sup_left.trans hle) (hSx i)⟩
  obtain ⟨g, hg, h, hh, h0, hi, rfl⟩ := hloc f hf
  rw [div_eq_mul_inv, map_mul]
  exact hasCoeffsIn_mul R' (hasCoeffsIn_mono hle (hB hg)) (hasCoeffsIn_apply_inv_of_inv_mem R' τ hM h0 hi (hasCoeffsIn_mono hle (hB hh)))

end Desingularization.SemistableReduction.CubeTranslations.UnitMultipleMaps
