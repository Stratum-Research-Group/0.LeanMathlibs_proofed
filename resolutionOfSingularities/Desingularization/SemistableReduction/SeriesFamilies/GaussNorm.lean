import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
    rw [Algebra.smul_def]; exact R.mul_mem r.2 hy

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ Desingularization.LogRegularModels.spanIn R S := fun _ h => Submodule.subset_span h

theorem coeffSpan_subset {σ : Type} {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I : Set K} (hK : PreservesCoeffs τ R) (hI : I ⊆ R) :
    coeffSpan R τ I ⊆ R := by
  apply spanIn_subset
  rintro g ⟨f, hf, d, rfl⟩
  exact hK f (hI hf) d

theorem gaussNorm_le {σ : Type} {ν : K → ℝ} {F : MvPowerSeries σ K} {t : ℝ} (h : ∀ d, ν (coeff d F) ≤ t) : gaussNorm ν F ≤ t :=
  ciSup_le h

theorem gaussNorm_congr {σ : Type} {ν ν' : K → ℝ} {F : MvPowerSeries σ K} (h : ∀ d, ν (coeff d F) = ν' (coeff d F)) :
    gaussNorm ν F = gaussNorm ν' F := by
  unfold gaussNorm; congr 1; funext d; exact h d
end

variable {k : Type u} [Field k]

theorem constantCoeff_le_gaussNorm (hG : GaussNormProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ}
    {F : MvPowerSeries σ K} (hS : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) : ν (constantCoeff F) ≤ gaussNorm ν F := by
  have := (hG.le_gaussNorm hS hF).1 0
  rwa [coeff_zero_eq_constantCoeff_apply] at this

theorem gaussNorm_nonneg (hG : GaussNormProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ}
    {F : MvPowerSeries σ K} (hS : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) : 0 ≤ gaussNorm ν F := (hG.le_gaussNorm hS hF).2.2

theorem gaussNorm_le_of_coeffSpan_subset (hG : GaussNormProperties k) {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra k K}
    {ν : K → ℝ} {τ : K → MvPowerSeries σ K} {τ' : K → MvPowerSeries σ' K} {f : K} (hS : IsNonarchimedeanMulSeminorm R ν)
    (hK : PreservesCoeffs τ R) (hK' : PreservesCoeffs τ' R) (hf : f ∈ R) (hsub : coeffSpan R τ' {f} ⊆ coeffSpan R τ {f}) :
    gaussNorm ν (τ' f) ≤ gaussNorm ν (τ f) := by
  have ht := gaussNorm_nonneg hG hS (hK f hf)
  have hI : ({f} : Set K) ⊆ R := Set.singleton_subset_iff.mpr hf
  have h1 := (hG.gaussNorm_le_iff_coeffSpan_le τ hS hK hI ht).mp (by intro g hg; rw [Set.mem_singleton_iff.mp hg])
  exact (hG.gaussNorm_le_iff_coeffSpan_le τ' hS hK' hI ht).mpr (fun g hg => h1 g (hsub hg)) f rfl

end Desingularization.SemistableReduction.BallFamilies.GaussPoints
