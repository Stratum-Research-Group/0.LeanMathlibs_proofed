import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
    rw [Algebra.smul_def]; exact R.mul_mem r.2 hy

theorem subset_span {R : Subalgebra vk.integer K} {S : Set K} : S ⊆ span R S :=
  fun _ h => Submodule.subset_span h

theorem coeffSpan_subset {σ : Type} {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {I : Set K}
    (hK : MapsCoeffsInto τ R) (hI : I ⊆ R) :
    coeffSpan R τ I ⊆ R := by
  apply span_subset
  rintro g ⟨f, hf, d, rfl⟩
  exact hK f (hI hf) d

theorem gaussNorm_le {σ : Type} {ν : K → ℝ} {F : MvPowerSeries σ K} {t : ℝ} (h : ∀ d, ν (coeff d F) ≤ t) :
    gaussNorm ν F ≤ t :=
  ciSup_le h

theorem gaussNorm_congr {σ : Type} {ν ν' : K → ℝ} {F : MvPowerSeries σ K}
    (h : ∀ d, ν (coeff d F) = ν' (coeff d F)) :
    gaussNorm ν F = gaussNorm ν' F := by
  unfold gaussNorm; congr 1; funext d; exact h d
end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem constantCoeff_le_gaussNorm (hG : GaussNormProperties vk) {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K}
    {ν : K → ℝ}
    {F : MvPowerSeries σ K} (hS : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) : ν (constantCoeff F) ≤ gaussNorm ν F := by
  have := (hG.le_gaussNorm hS hF).1 0
  rwa [coeff_zero_eq_constantCoeff_apply] at this

theorem gaussNorm_nonneg (hG : GaussNormProperties vk) {K : Type u} [Field K] [Algebra k K] {σ : Type}
    {R : Subalgebra vk.integer K} {ν : K → ℝ}
    {F : MvPowerSeries σ K} (hS : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) : 0 ≤ gaussNorm ν F := (hG.le_gaussNorm hS hF).2.2

theorem gaussNorm_le_of_coeffSpan_subset (hG : GaussNormProperties vk) {K : Type u} [Field K] [Algebra k K] {σ σ' : Type}
    {R : Subalgebra vk.integer K}
    {ν : K → ℝ} {τ : K → MvPowerSeries σ K} {τ' : K → MvPowerSeries σ' K} {f : K} (hS : IsBoundedMulSeminorm R ν)
    (hK : MapsCoeffsInto τ R) (hK' : MapsCoeffsInto τ' R) (hf : f ∈ R) (hsub : coeffSpan R τ' {f} ⊆ coeffSpan R τ {f}) :
    gaussNorm ν (τ' f) ≤ gaussNorm ν (τ f) := by
  have ht := gaussNorm_nonneg hG hS (hK f hf)
  have hI : ({f} : Set K) ⊆ R := Set.singleton_subset_iff.mpr hf
  have h1 := (hG.gaussNorm_le_iff_coeffSpan_le τ hS hK hI ht).mp (by intro g hg; rw [Set.mem_singleton_iff.mp hg])
  exact (hG.gaussNorm_le_iff_coeffSpan_le τ' hS hK' hI ht).mpr (fun g hg => h1 g (hsub hg)) f rfl

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms
