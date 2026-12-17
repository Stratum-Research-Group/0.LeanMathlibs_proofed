import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TriangularSubstitutionProducts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def taylorCoeffs (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (I : Set K) (n : ℕ) : Set K :=
  {g | HasLogTaylorExpansion π R fun _ τ => ∃ f ∈ I, ∃ d, Finsupp.degree d ≤ n ∧ g = coeff d (τ f)}

def taylorCoeffIdeal (π J : IdealSheaf vk K) (n : ℕ) : IdealSheaf vk K := fun R => span R (taylorCoeffs π R (J R) n)

theorem sumComm_fst_eq_rightExponent {σ σ' : Type} (d : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).1 = rightExponent d := by
  ext i
  simp [Finsupp.equivMapDomain_apply]

theorem sumComm_snd_eq_leftExponent {σ σ' : Type} (d : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).2 = leftExponent d := by
  ext i
  simp [Finsupp.equivMapDomain_apply]

theorem hasCoeffsIn_span_of_commutesUpToSubstitution {σ σ' : Type} [Finite σ] [Finite σ'] {R : Subalgebra vk.integer K} (τ₁ : K → MvPowerSeries σ K)
    (τ₀ : K → MvPowerSeries σ' K) (hc : CommutesUpToSubstitution R τ₁ τ₀) {I S : Set K} (hI : ∀ f ∈ I, HasCoeffsIn I (τ₁ f)) {n : ℕ}
    (hS : lowDegreeCoeffs τ₀ I n ⊆ span R S) {f : K} (hf : f ∈ I) {β : σ' →₀ ℕ} (hβ : Finsupp.degree β ≤ n) :
    HasCoeffsIn (span R S) (τ₁ (coeff β (τ₀ f))) := by
  obtain ⟨g, hg1, hg2, hg3⟩ := hc
  have key := coeff_mem_span_of_coeff_subst_mem_span (R := R) (S := S) g (fun j => (hg1 j).1) (fun j d hd => (hg1 j).2 d hd) hg2
    (composeExpansions τ₁ τ₀ f) n (by
      intro d hd
      rw [← hg3 f]
      show composeExpansions τ₀ τ₁ f _ ∈ _
      unfold composeExpansions
      rw [sumComm_fst_eq_rightExponent, sumComm_snd_eq_leftExponent]
      exact hS ⟨_, hI f hf (leftExponent d), rightExponent d, hd, rfl⟩)
  intro α
  have h := key (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) (by simpa [rightExponent] using hβ)
  have e : coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) (composeExpansions τ₁ τ₀ f)
      = coeff α (τ₁ (coeff β (τ₀ f))) := by
    show composeExpansions τ₁ τ₀ f _ = _
    unfold composeExpansions
    rw [Equiv.apply_symm_apply]
  rw [← e]
  exact h

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
