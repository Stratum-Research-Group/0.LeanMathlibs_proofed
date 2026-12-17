import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtBoundaryPrime
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

theorem exists_finite_monomial_generators_of_one_mem_pullback {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (hB : ChartAxioms k)
    {X : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hπ₀ : IsCoherentIdeal X π₀) {V : PointSpace k K} {Jb : IdealSheaf k K}
    (hcos : IsCosupportedIn V Jb (pullback X π₀)) {A₀ R : Subalgebra k K} (hA₀ : IsNormalAffineChart A₀) (hRA₀ : R ∈ spec A₀)
    (hA₀V : spec A₀ ⊆ V) {SI Sπ : Set K} (hSIA : SI ⊆ A₀) (hSI : ∀ R' ∈ spec A₀, Jb R' = spanIn R' SI)
    (hSπ : ∀ R' ∈ spec A₀, pullback X π₀ R' = spanIn R' Sπ) (h1 : (1 : K) ∈ pullback X π₀ R) :
    ∃ (A : Subalgebra k K) (T : Set K), IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V ∧ T.Finite ∧ T ⊆ A ∧
      ∀ R'' ∈ spec A, T ⊆ boundaryMonoid (pullback X π₀) R'' ∧ Jb R'' ⊆ spanIn R'' T ∧
        ∀ M ⊆ boundaryMonoid (pullback X π₀) R'', Jb R'' ⊆ spanIn R'' M → T ⊆ spanIn R'' M := by
  rw [hSπ R hRA₀] at h1
  obtain ⟨w, hwR, hw⟩ := MonomialHull.exists_denominator_mem_spanIn hB (hB.spec_iff.1 hRA₀).2 h1
  obtain ⟨f, hfA, hfU, hWA⟩ := hB.spread hRA₀ (Set.finite_singleton w) (Set.singleton_subset_iff.2 hwR)
  obtain ⟨hA, hspec⟩ := hB.away_chart hA₀ hfA hfU.2.1
  have hA₀A : A₀ ≤ away A₀ f := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have h1A : (1 : K) ∈ spanIn (away A₀ f) Sπ := hw _ hA₀A (hWA rfl)
  have hAA₀ : spec (away A₀ f) ⊆ spec A₀ := by
    rw [hspec]
    exact fun R' h => h.1
  refine ⟨away A₀ f, {1}, hA, by rw [hspec]; exact ⟨hRA₀, hfU⟩, hAA₀.trans hA₀V, Set.finite_singleton 1,
    Set.singleton_subset_iff.2 (away A₀ f).one_mem, fun R'' hR'' => ⟨?_, ?_, ?_⟩⟩
  · exact Set.singleton_subset_iff.2 (ToricResolution.SimplicialReduction.one_mem_boundaryMonoid_pullback hX hπ₀ R'')
  · rw [hSI R'' (hAA₀ hR'')]
    intro x hx
    have hxR : x ∈ R'' := spanIn_subset_of_subset_subalgebra (fun s hs => le_of_mem_spec (hAA₀ hR'') (hSIA hs)) hx
    have h := mul_mem_spanIn hxR (mem_spanIn_of_mem (R := R'') (Set.mem_singleton (1 : K)))
    rwa [mul_one] at h
  · intro M _ hJM
    have h1R : (1 : K) ∈ pullback X π₀ R'' := by
      rw [hSπ R'' (hAA₀ hR'')]
      exact spanIn_subset_spanIn_of_le (le_of_mem_spec hR'') h1A
    obtain ⟨-, n, hn⟩ := hcos R'' (hA₀V (hAA₀ hR'')) h1R
    rw [one_pow] at hn
    exact Set.singleton_subset_iff.2 (spanIn_subset_of_subset hJM hn)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces
