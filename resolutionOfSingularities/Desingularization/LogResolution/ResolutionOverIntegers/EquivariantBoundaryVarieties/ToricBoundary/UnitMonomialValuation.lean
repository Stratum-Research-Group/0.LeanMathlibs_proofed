import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.IntegralElementValuation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k : Type u} [CommRing k] {K' : Type u} [Field K'] [Algebra k K']

theorem isUnitIn_one {R : Subalgebra k K'} : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem v_unitMonomial_eq {R : Subalgebra k K'} {n : ℕ} {Q₁ : AddSubmonoid (Fin n → ℤ)} {e₁ : Fin n → K'ˣ}
    (he : ∀ a ∈ Q₁, unitMonomial e₁ a ∈ R) (h1 : (1 : K') ∉ nonunitMonomialIdeal R e₁ Q₁) (lam : (Fin n → ℤ) →+ ℤ)
    (hU : ∀ q ∈ Q₁, IsUnitIn R (unitMonomial e₁ q) → lam q = 0) (v : K' → WithTop ℤ)
    (hmul : ∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g))
    (htop : ∀ f ∈ R, v f = ⊤ ↔ f = 0) (hnn : ∀ f ∈ R, 0 ≤ v f)
    (hexp : ∀ (s : Finset (Fin n → ℤ)) (h : (Fin n → ℤ) → K'), IsReducedMonomialExpansion R e₁ Q₁ s h →
        v (∑ q ∈ s, unitMonomial e₁ q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ)))
    {a : Fin n → ℤ} (ha : a ∈ Q₁) : v (unitMonomial e₁ a) = lam a := by
  by_cases hu : IsUnitIn R (unitMonomial e₁ a)
  · rw [hU a ha hu]
    have h2 := (hmul _ hu.1 _ hu.2.2).1
    rw [mul_inv_cancel₀ hu.2.1, v_one R v hmul htop] at h2
    have h3 := hnn _ hu.1
    have h4 := hnn _ hu.2.2
    have hne : v (unitMonomial e₁ a) ≠ ⊤ := fun h => hu.2.1 ((htop _ hu.1).1 h)
    have hne' : v (unitMonomial e₁ a)⁻¹ ≠ ⊤ := fun h => (inv_ne_zero hu.2.1) ((htop _ hu.2.2).1 h)
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hne'
    rw [← hc, ← hd] at h2
    rw [← hc] at h3 ⊢
    rw [← hd] at h4
    norm_cast at h2 h3 h4 ⊢
    omega
  · have hE : IsReducedMonomialExpansion R e₁ Q₁ {a} (fun _ => 1) := by
      refine ⟨by simpa using ha, fun q hq q' hq' _ => ?_, fun q _ => ⟨R.one_mem, h1⟩⟩
      rw [Finset.mem_singleton] at hq hq'
      rw [hq, hq']
    have := hexp {a} (fun _ => 1) hE
    simpa using this

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
