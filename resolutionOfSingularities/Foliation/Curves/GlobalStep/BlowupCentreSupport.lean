import Foliation.Curves.GlobalStep.BlowupCentreIdeal

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem spanIn_subset_subalgebra_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  refine Submodule.span_induction (p := fun y _ => y ∈ R) (fun y hy => h hy) R.zero_mem
    (fun y z _ _ hy hz => R.add_mem hy hz) (fun b y _ hy => ?_) hx'
  rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem b.2 hy

theorem nonGoodIdealPullback_subset {R : Subalgebra k K} : nonGoodIdealPullback D X R ⊆ R := by
  apply spanIn_subset_subalgebra_of_subset
  rintro f ⟨R₀, -, hd, hf⟩
  exact hd.1 hf.1

theorem isCosupportedInNonGoodLocus_bracketInvariantIdeal_isCosupportedIn (hV : IsPreGood D X W V) {m : ℕ} {a : IdealSheaf k K} (ha : IsCosupportedInNonGoodLocus D X V a) {aK : ℕ → IdealSheaf k K}
    (hB : IsBracketPowerFamily D X W V m a aK) (k₀ : ℕ) :
    IsCosupportedInNonGoodLocus D X V (bracketInvariantIdeal aK k₀) ∧ IsCosupportedIn V (bracketInvariantIdeal aK k₀) a ∧ IsCoherentIdeal V (bracketSumProdErase aK k₀) := by
  have := perfectBaseField_of_charZero' k
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.1.2 R hR⟩
  have hI : ∀ j, IsCoherentIdeal V (aK j) := fun j => (hB j).1
  have hpow : ∀ j, ∀ R ∈ V, ∀ x ∈ Submodule.span R (a R), x ^ m ∈ aK j R :=
    fun j R hR x hx => (hB j).2.1 R hR (Submodule.pow_mem_pow _ hx m)
  have hc : ∀ j, IsCosupportedIn V (aK j) (nonGoodIdealPullback D X) := by
    intro j R hR f hf
    obtain ⟨hfR, n, hn⟩ := ha.2 R hR hf
    refine ⟨hfR, n * m, ?_⟩
    rw [pow_mul]
    exact Submodule.subset_span (hpow j R hR _ hn)
  have h1 : IsCosupportedIn V oneIdeal (nonGoodIdealPullback D X) := by
    intro R _ f hf
    have hfR : f ∈ R := nonGoodIdealPullback_subset hf
    exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩
  obtain ⟨hnn, hcI⟩ := isCoherentIdeal_bracketSumProdErase_and_bracketInvariantIdeal aK hI k₀
  refine ⟨⟨hcI, isCosupportedIn_bracketInvariantIdeal hVV aK hI hc h1 k₀⟩, fun R hR x hx => ?_, hnn⟩
  have hxR : x ∈ R := ((ChartProperties.idealSheafAxioms k).at_pt hVV ha.1 hR).1 hx
  have hy : ∀ j ≤ k₀, (fun _ => x ^ m) j ∈ aK j R := fun j _ => hpow j R hR x (Submodule.subset_span hx)
  have hmem := mem_bracketInvariantIdeal aK k₀ (fun _ => x ^ m) hy (le_refl k₀)
  simp only [ite_self, Finset.prod_const, Finset.card_range] at hmem
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at hmem
  exact ⟨hxR, _, Submodule.subset_span hmem⟩

end
end Foliation.Curves.GlobalStep
