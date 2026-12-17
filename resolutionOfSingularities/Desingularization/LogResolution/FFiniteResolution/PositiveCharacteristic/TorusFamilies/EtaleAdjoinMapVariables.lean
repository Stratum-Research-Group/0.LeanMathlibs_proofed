import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AdjoinMapVariables
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem monomialAdjoin_appendUnits_eq_adjoinMapVars (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    monomialAdjoin (k := k) (appendUnits i e v hv0) (prodNonnegExponents m Q) (i ∘ y) (i ∘ W) = adjoinMapVars i (monomialAdjoin (k := k) e Q y W) v := by
  have hmem : ∀ z ∈ monomialAdjoin (k := k) e Q y W, i z ∈ adjoinMapVars i (monomialAdjoin (k := k) e Q y W) v :=
    fun z hz => Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)
  have hvm : ∀ b, v b ∈ adjoinMapVars i (monomialAdjoin (k := k) e Q y W) v :=
    fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((⟨q, hq, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, laurentMonomial_appendUnits]
      refine Subalgebra.mul_mem _ (hmem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hq.1, rfl⟩))))
        (Subalgebra.prod_mem _ fun b _ => ?_)
      rw [← Int.toNat_of_nonneg (hq.2 b), zpow_natCast]
      exact Subalgebra.pow_mem _ (hvm b) _
    · exact hmem _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact hmem _ (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨b, rfl⟩)
    · have hle : (monomialAdjoin (k := k) e Q y W).map i ≤
          monomialAdjoin (k := k) (appendUnits i e v hv0) (prodNonnegExponents m Q) (i ∘ y) (i ∘ W) := by
        rw [monomialAdjoin, AlgHom.map_adjoin]
        apply Algebra.adjoin_le
        rintro _ ⟨w, hw, rfl⟩
        rcases hw with ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
        · refine Algebra.subset_adjoin
            (Or.inl (Or.inl ⟨appendZero r m a, ⟨by simpa using ha, fun b => by simp⟩, ?_⟩))
          rw [laurentMonomial_appendUnits]; simp
        · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
        · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
      exact hle hx
    · classical
      refine Algebra.subset_adjoin (Or.inl (Or.inl ⟨zeroAppend r m (Pi.single b 1),
        ⟨by simp only [zeroAppend_castAdd]; exact Q.zero_mem, fun c => ?_⟩, ?_⟩))
      · simp only [zeroAppend_natAdd, Pi.single_apply]; split_ifs <;> simp
      · rw [laurentMonomial_appendUnits]
        have h0 : (fun j => zeroAppend r m (Pi.single b 1) (Fin.castAdd m j)) = 0 := by
          funext j; simp
        rw [h0, laurentMonomial_zero, map_one, one_mul, Finset.prod_eq_single b]
        · simp
        · intro c _ hc; simp [Pi.single_apply, hc]
        · simp

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
