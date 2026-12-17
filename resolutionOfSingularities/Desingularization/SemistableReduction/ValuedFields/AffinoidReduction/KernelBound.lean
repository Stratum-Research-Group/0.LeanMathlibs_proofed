import Mathlib
universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeparatingTranscendenceBasis

theorem exists_kernel_bound {P : Type u} [Field P] (S T : Subfield P) (hST : S ≤ T) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (M : ι → κ → P) (hM : ∀ i j, M i j ∈ S) (c : κ → P) (hc : ∀ j, c j ∈ T)
    (h : ∀ i, ∑ j, M i j * c j = 0) :
    ∃ (e : ℕ) (a : Fin e → P) (d : Fin e → κ → P), (∀ l, a l ∈ T) ∧ (∀ l j, d l j ∈ S) ∧
      (∀ l i, ∑ j, M i j * d l j = 0) ∧ ∀ j, c j = ∑ l, a l * d l j := by
  classical
  letI : Algebra S T := (Subfield.inclusion hST).toAlgebra
  have hsm : ∀ (s : S) (t : T), ((s • t : T) : P) = (s : P) * t := fun s t => rfl
  let b := Module.Basis.ofVectorSpace S T
  let c' : κ → T := fun j => ⟨c j, hc j⟩
  let F : Finset _ := Finset.univ.biUnion fun j => (b.repr (c' j)).support
  refine ⟨F.card, fun l => (b (F.equivFin.symm l).1 : P),
    fun l j => (b.repr (c' j) (F.equivFin.symm l).1 : P), fun l => (b _).2, fun l j => (b.repr _ _).2,
    ?_, ?_⟩
  · intro l i
    let M' : κ → S := fun j => ⟨M i j, hM i j⟩
    have h0 : (∑ j, M' j • c' j : T) = 0 := by
      apply Subtype.ext
      simp only [ZeroMemClass.coe_zero]
      rw [← h i]
      rw [show ((∑ j, M' j • c' j : T) : P) = ∑ j, ((M' j • c' j : T) : P) from
        map_sum T.subtype _ _]
      rfl
    have h1 := congrArg (fun t => ((b.repr t) (F.equivFin.symm l).1 : P)) h0
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, ZeroMemClass.coe_zero] at h1
    rw [← h1]
    push_cast
    rfl
  · intro j
    have hj := b.linearCombination_repr (c' j)
    have hsub : (b.repr (c' j)).support ⊆ F := Finset.subset_biUnion_of_mem
      (fun j => (b.repr (c' j)).support) (Finset.mem_univ j)
    have : c' j = ∑ β ∈ F, b.repr (c' j) β • b β := by
      conv_lhs => rw [← hj]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub]
      intro β _; simp
    have h2 := congrArg (fun t : T => (t : P)) this
    simp only [c'] at h2
    rw [h2]
    push_cast
    rw [← F.sum_coe_sort, ← Equiv.sum_comp F.equivFin.symm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsm, mul_comm]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeparatingTranscendenceBasis
