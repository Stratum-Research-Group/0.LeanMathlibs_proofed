import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def CoeffVectorsFiniteSpanOfCommonLevel : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ ι : Type} [Finite ι] {R : Subalgebra vk.integer K}
    (P : ι → MvPowerSeries σ K), (IsPoint R ∨ IsAffineChart R) →
    (∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ ∧ ∀ a d, coeff d (P a) ∈ K₀) → (∀ a, HasCoeffsIn (R : Set K) (P a)) →
    ∃ D : Finset (σ →₀ ℕ), ∀ d, ∃ c : (σ →₀ ℕ) → K, (∀ e, c e ∈ R) ∧ ∀ a, coeff d (P a) = ∑ e ∈ D, c e * coeff e (P a)

variable {vk}

theorem exists_finite_span_eq_span_coeff_sum (h : CoeffVectorsFiniteSpanOfCommonLevel vk) {K : Type u} [Field K] [Algebra k K] {σ ι : Type} [Fintype ι]
    {R : Subalgebra vk.integer K} (P : ι → MvPowerSeries σ K) (c : ι → K) (hR : IsPoint R ∨ IsAffineChart R)
    (hl : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ ∧ ∀ a d, coeff d (P a) ∈ K₀) (hP : ∀ a, HasCoeffsIn (R : Set K) (P a))
    (hc : ∀ a, c a ∈ R) :
    ∃ T : Set K, T.Finite ∧ span R T = span R (Set.range fun d => coeff d (∑ a, C (c a) * P a)) := by
  obtain ⟨D, hD⟩ := h P hR hl hP
  refine ⟨(fun e => coeff e (∑ a, C (c a) * P a)) '' (D : Set (σ →₀ ℕ)), D.finite_toSet.image _,
    congrArg (fun M : Submodule R K => (M : Set K)) (le_antisymm ?_ ?_)⟩
  · exact Submodule.span_mono (by rintro _ ⟨e, -, rfl⟩; exact ⟨e, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨d, rfl⟩
    obtain ⟨c', hc'R, hc'⟩ := hD d
    have e1 : coeff d (∑ a, C (c a) * P a) = ∑ e ∈ D, c' e * coeff e (∑ a, C (c a) * P a) := by
      simp only [map_sum, coeff_C_mul, hc', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    show coeff d (∑ a, C (c a) * P a) ∈ _
    rw [e1]
    refine Submodule.sum_mem _ fun e he => ?_
    have := Submodule.smul_mem (Submodule.span R ((fun e => coeff e (∑ a, C (c a) * P a)) '' (D : Set (σ →₀ ℕ))))
      (⟨c' e, hc'R e⟩ : R) (Submodule.subset_span ⟨e, he, rfl⟩)
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
