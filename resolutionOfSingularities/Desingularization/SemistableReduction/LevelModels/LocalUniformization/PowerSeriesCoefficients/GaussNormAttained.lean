import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {σ : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ}

def CoeffIdealFG (R : Subalgebra vk.integer K) (F : MvPowerSeries σ K) : Prop :=
  ∃ T' : Set K, T'.Finite ∧ span R T' = span R (Set.range fun d => coeff d F)

lemma exists_forall_coeff_le_of_coeffIdealFG (hB : SpecLocalizationProperties vk) {F : MvPowerSeries σ K} (hN : CoeffIdealFG R F) (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) :
    ∃ d₀, ∀ d, ν (coeff d F) ≤ ν (coeff d₀ F) := by
  classical
  obtain ⟨T, hTS, hTfin, hTspan⟩ :=
    hB.fin_span (S := Set.range fun d => coeff d F) hN (by rintro _ ⟨d, rfl⟩; exact hF d)
  have key : ∀ t : ℝ, 0 ≤ t → (∀ x ∈ T, ν x ≤ t) → ∀ d, ν (coeff d F) ≤ t := by
    intro t ht hx d
    have hd : coeff d F ∈ span R T := by
      rw [hTspan]
      exact Submodule.subset_span ⟨d, rfl⟩
    exact (le_of_mem_span_and_integralClosureIdeal h (fun x hx' => by obtain ⟨e, rfl⟩ := hTS hx'; exact hF e) ht hx).1 _ hd
  rcases T.eq_empty_or_nonempty with hE | hne
  · exact ⟨0, fun d => (key 0 le_rfl (by simp [hE]) d).trans (h.nonneg _)⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := Set.exists_max_image T ν hTfin hne
    obtain ⟨d₀, hd₀⟩ := hTS hx₀
    refine ⟨d₀, key _ (h.nonneg _) fun x hx => ?_⟩
    have := hmax x hx
    rw [← hd₀] at this
    exact this

theorem exists_gaussNorm_eq_of_coeffIdealFG (hB : SpecLocalizationProperties vk) {F : MvPowerSeries σ K} (hN : CoeffIdealFG R F) (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) :
    ∃ d, gaussNorm ν F = ν (coeff d F) := by
  obtain ⟨d₀, hd₀⟩ := exists_forall_coeff_le_of_coeffIdealFG hB hN h hF
  exact ⟨d₀, le_antisymm (gaussNorm_le_of_forall_coeff_le hd₀) (coeff_le_gaussNorm_of_forall_le hd₀ d₀)⟩

lemma exists_minimal_coeff_eq_gaussNorm (hB : SpecLocalizationProperties vk) (m : MonomialOrder σ) {F : MvPowerSeries σ K} (hN : CoeffIdealFG R F) (h : IsBoundedMulSeminorm R ν)
    (hF : HasCoeffsIn R F) : ∃ d₀, ν (coeff d₀ F) = gaussNorm ν F ∧ ∀ d, m.toSyn d < m.toSyn d₀ → ν (coeff d F) < gaussNorm ν F := by
  obtain ⟨d, hd⟩ := exists_gaussNorm_eq_of_coeffIdealFG hB hN h hF
  have hwf : WellFounded (InvImage (· < ·) m.toSyn) := InvImage.wf _ wellFounded_lt
  obtain ⟨d₀, hd₀, hmin⟩ := hwf.has_min {d | ν (coeff d F) = gaussNorm ν F} ⟨d, hd.symm⟩
  refine ⟨d₀, hd₀, fun d' hd' => lt_of_le_of_ne ((coeff_le_gaussNorm_and_le_one_and_nonneg h hF).1 d') ?_⟩
  intro heq
  exact hmin d' heq hd'

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity
