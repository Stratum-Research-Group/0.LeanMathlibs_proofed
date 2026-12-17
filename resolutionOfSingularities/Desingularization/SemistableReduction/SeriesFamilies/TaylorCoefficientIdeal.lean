import Desingularization.SemistableReduction.SeriesFamilies.TriangularSubstitutionProducts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TaylorCoeffIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def taylorCoeffs (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (I : Set K) (n : ℕ) : Set K :=
  {g | HasLogTaylorExpansion π R fun _ τ => ∃ f ∈ I, ∃ d, Finsupp.degree d ≤ n ∧ g = coeff d (τ f)}

def taylorCoeffIdeal (π J : Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.spanIn R (taylorCoeffs π R (J R) n)

theorem fst_sumFinsuppEquivProdFinsupp_sumComm {σ σ' : Type} (d : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).1 = secondBlock d := by
  ext i
  simp [Finsupp.equivMapDomain_apply]

theorem snd_sumFinsuppEquivProdFinsupp_sumComm {σ σ' : Type} (d : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).2 = firstBlock d := by
  ext i
  simp [Finsupp.equivMapDomain_apply]

theorem hasCoeffsIn_spanIn_of_seriesCommute {σ σ' : Type} [Finite σ] [Finite σ'] {R : Subalgebra k K} (τ₁ : K → MvPowerSeries σ K)
    (τ₀ : K → MvPowerSeries σ' K) (hc : SeriesCommute R τ₁ τ₀) {I S : Set K} (hI : ∀ f ∈ I, HasCoeffsIn I (τ₁ f)) {n : ℕ}
    (hS : lowDegreeCoeffs τ₀ I n ⊆ Desingularization.LogRegularModels.spanIn R S) {f : K} (hf : f ∈ I) {β : σ' →₀ ℕ} (hβ : Finsupp.degree β ≤ n) :
    HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) (τ₁ (coeff β (τ₀ f))) := by
  obtain ⟨g, hg1, hg2, hg3⟩ := hc
  have key := coeff_mem_spanIn_of_subst_coeff_mem (R := R) (S := S) g (fun j => (hg1 j).1) (fun j d hd => (hg1 j).2 d hd) hg2
    (compExpand τ₁ τ₀ f) n (by
      intro d hd
      rw [← hg3 f]
      show compExpand τ₀ τ₁ f _ ∈ _
      unfold compExpand
      rw [fst_sumFinsuppEquivProdFinsupp_sumComm, snd_sumFinsuppEquivProdFinsupp_sumComm]
      exact hS ⟨_, hI f hf (firstBlock d), secondBlock d, hd, rfl⟩)
  intro α
  have h1 := key (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) (by simpa [secondBlock] using hβ)
  have e : coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) (compExpand τ₁ τ₀ f)
      = coeff α (τ₁ (coeff β (τ₀ f))) := by
    show compExpand τ₁ τ₀ f _ = _
    unfold compExpand
    rw [Equiv.apply_symm_apply]
  rw [← e]
  exact h1

end Desingularization.SemistableReduction.BallFamilies.TaylorCoeffIdeal
