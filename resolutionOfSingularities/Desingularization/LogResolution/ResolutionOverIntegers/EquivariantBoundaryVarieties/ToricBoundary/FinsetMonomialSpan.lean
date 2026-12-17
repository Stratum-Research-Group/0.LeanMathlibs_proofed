import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBoundedProduct
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion Set
open scoped Pointwise
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
  {π : IdealSheaf k K} {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}

theorem sum_mem_spanIn {s : Finset (Fin r → ℤ)} {h : (Fin r → ℤ) → K} (hh : ∀ q ∈ s, h q ∈ R) {S : Set K}
    (hS : ∀ q ∈ s, unitMonomial e q ∈ S) : (∑ q ∈ s, unitMonomial e q * h q) ∈ spanIn R S := by
  unfold spanIn
  refine Submodule.sum_mem _ (fun q hq => ?_)
  have hq' : unitMonomial e q * h q = (⟨h q, hh q hq⟩ : R) • unitMonomial e q := by
    show _ = h q * unitMonomial e q
    ring
  rw [hq']
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hS q hq))

theorem exists_finset_monomials_subset_spanIn (hnoeth : IsNoetherianRing R) (hmonoQ : ∀ q ∈ Q, unitMonomial e q ∈ boundaryMonoid π R)
    (sx : K → Finset (Fin r → ℤ)) (hx : K → (Fin r → ℤ) → K)
    (hsx : ∀ f ∈ R, f ≠ 0 → IsReducedMonomialExpansion R e Q (sx f) (hx f) ∧ f = ∑ q ∈ sx f, unitMonomial e q * hx f q)
    {A : Set K} (hA : A ⊆ R) (hne : ∃ f ∈ A, f ≠ 0) :
    ∃ TA : Finset K, ↑TA ⊆ boundaryMonoid π R ∧ A ⊆ spanIn R ↑TA ∧ TA.Nonempty ∧
      ∀ m ∈ TA, ∃ f ∈ A, f ≠ 0 ∧ ∃ q ∈ sx f, m = unitMonomial e q := by
  classical
  set SA : Set K := {m | ∃ f ∈ A, f ≠ 0 ∧ ∃ q ∈ sx f, m = unitMonomial e q} with hSA
  have hSAm : SA ⊆ boundaryMonoid π R := by
    rintro _ ⟨f, hf, hf0, q, hq, rfl⟩
    exact hmonoQ q ((hsx f (hA hf) hf0).1.1 hq)
  obtain ⟨T0, hT0, hfin, hspan⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.exists_finite_subset_spanIn_eq k hnoeth (fun m hm => (hSAm hm).1)
  have hAsub : A ⊆ spanIn R SA := by
    intro f hf
    by_cases hf0 : f = 0
    · rw [hf0]
      exact Submodule.zero_mem _
    · obtain ⟨hE, hfe⟩ := hsx f (hA hf) hf0
      rw [hfe]
      exact sum_mem_spanIn (fun q hq => (hE.2.2 q hq).1) (fun q hq => ⟨f, hf, hf0, q, hq, rfl⟩)
  refine ⟨hfin.toFinset, ?_, ?_, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact hT0.trans hSAm
  · rw [Set.Finite.coe_toFinset, hspan]
    exact hAsub
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hT0e : T0 = ∅ := Set.Finite.toFinset_eq_empty.1 h0
    obtain ⟨f, hf, hf0⟩ := hne
    have hmem := hAsub hf
    rw [← hspan, hT0e] at hmem
    unfold spanIn at hmem
    rw [Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at hmem
    exact hf0 hmem
  · intro m hm
    rw [Set.Finite.mem_toFinset] at hm
    exact hT0 hm
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
