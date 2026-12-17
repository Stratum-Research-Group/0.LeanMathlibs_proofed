import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

theorem essFiniteType_of_pow_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime]
    (hK : Algebra.EssFiniteType k K) (M : IntermediateField k K) (a : ℕ)
    (hpow : ∀ g : K, g ^ p ^ a ∈ M) (B : IntermediateField k M) : Algebra.EssFiniteType B M := by
  classical
  have := hK
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k K
  set s0 : Finset K := s.image (fun x : K => x ^ p ^ a) with hs0
  set L0 : IntermediateField k K := IntermediateField.adjoin k (s0 : Set K) with hL0
  have hL0M : L0 ≤ M := by
    rw [hL0, IntermediateField.adjoin_le_iff]
    intro y hy
    rw [hs0, Finset.coe_image] at hy
    obtain ⟨x, _, rfl⟩ := hy
    exact hpow x
  have hint : ∀ x ∈ (s : Set K), IsIntegral L0 x := by
    intro x hx
    have hmem : x ^ p ^ a ∈ L0 := IntermediateField.subset_adjoin _ _ (by
      rw [hs0, Finset.coe_image]; exact ⟨x, hx, rfl⟩)
    refine ⟨Polynomial.X ^ p ^ a - Polynomial.C (⟨x ^ p ^ a, hmem⟩ : L0),
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), ?_⟩
    simp [Polynomial.eval₂_sub]
  have : Finite (s : Set K) := s.finite_toSet.to_subtype
  have hfd : FiniteDimensional L0 (IntermediateField.adjoin L0 (s : Set K)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have htop : IntermediateField.adjoin L0 (s : Set K) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : x ∈ IntermediateField.adjoin k (s : Set K) := by rw [hs]; trivial
    exact (IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin L0 (s : Set K)) :
      IntermediateField.adjoin k (s : Set K) ≤
        (IntermediateField.adjoin L0 (s : Set K)).restrictScalars k) hx
  rw [htop] at hfd
  have : FiniteDimensional L0 K :=
    IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  obtain ⟨t, ht⟩ := (IntermediateField.extendScalars hL0M).fg_of_noetherian
  have hMeq : M = IntermediateField.adjoin k ((s0 ∪ t : Finset K) : Set K) := by
    rw [Finset.coe_union, ← IntermediateField.adjoin_adjoin_left, ← hL0, ht]
    rfl
  have : Algebra.EssFiniteType k M :=
    IntermediateField.essFiniteType_iff.mpr ⟨s0 ∪ t, hMeq.symm⟩
  exact Algebra.EssFiniteType.of_comp k B M

end Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian
