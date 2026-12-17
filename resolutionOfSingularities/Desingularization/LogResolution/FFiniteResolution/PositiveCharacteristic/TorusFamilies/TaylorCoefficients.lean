import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TriangularSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def taylorCoeffs (π : IdealSheaf k K) (R : Subalgebra k K) (I : Set K) (n : ℕ) : Set K :=
  {g | HasTaylorFamily π R fun _ τ => ∃ f ∈ I, ∃ d, Finsupp.degree d ≤ n ∧ g = coeff d (τ f)}

def taylorCoeffIdeal (π J : IdealSheaf k K) (n : ℕ) : IdealSheaf k K := fun R => spanIn R (taylorCoeffs π R (J R) n)

theorem fst_sumFinsuppEquivProdFinsupp_sumComm {σ σ' : Type} (d : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).1 = sndExponent d := by
  ext i
  simp [Finsupp.equivMapDomain_apply]

theorem snd_sumFinsuppEquivProdFinsupp_sumComm {σ σ' : Type} (d : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).2 = fstExponent d := by
  ext i
  simp [Finsupp.equivMapDomain_apply]

theorem hasCoeffsIn_spanIn_of_seriesCommute {σ σ' : Type} [Finite σ] [Finite σ'] {R : Subalgebra k K} (τ₁ : K → MvPowerSeries σ K)
    (τ₀ : K → MvPowerSeries σ' K) (hc : SeriesCommute R τ₁ τ₀) {I S : Set K} (hI : ∀ f ∈ I, HasCoeffsIn I (τ₁ f)) {n : ℕ}
    (hS : lowDegreeSeriesCoeffs τ₀ I n ⊆ spanIn R S) {f : K} (hf : f ∈ I) {β : σ' →₀ ℕ} (hβ : Finsupp.degree β ≤ n) :
    HasCoeffsIn (spanIn R S) (τ₁ (coeff β (τ₀ f))) := by
  obtain ⟨g, hg1, hg2, hg3⟩ := hc
  have key := coeff_mem_spanIn_of_coeff_subst_mem_spanIn (R := R) (S := S) g (fun j => (hg1 j).1) (fun j d hd => (hg1 j).2 d hd) hg2
    (compExpansion τ₁ τ₀ f) n (by
      intro d hd
      rw [← hg3 f]
      show compExpansion τ₀ τ₁ f _ ∈ _
      unfold compExpansion
      rw [fst_sumFinsuppEquivProdFinsupp_sumComm, snd_sumFinsuppEquivProdFinsupp_sumComm]
      exact hS ⟨_, hI f hf (fstExponent d), sndExponent d, hd, rfl⟩)
  intro α
  have h := key (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) (by simpa [sndExponent] using hβ)
  have e : coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) (compExpansion τ₁ τ₀ f)
      = coeff α (τ₁ (coeff β (τ₀ f))) := by
    show compExpansion τ₁ τ₀ f _ = _
    unfold compExpansion
    rw [Equiv.apply_symm_apply]
  rw [← e]
  exact h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
