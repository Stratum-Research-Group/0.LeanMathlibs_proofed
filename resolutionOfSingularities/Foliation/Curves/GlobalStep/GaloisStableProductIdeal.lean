import Foliation.Curves.GlobalStep.IntegralClosureGaloisStable

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Algebra
open scoped Pointwise

universe u

theorem finite_prod_of_finite_sets {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → Set M) (hf : ∀ i, (f i).Finite) :
    (∏ i ∈ s, f i).Finite := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact (hf a).mul ih

theorem finite_pow_of_finite_set {M : Type*} [Monoid M] (s : Set M) (hs : s.Finite) (n : ℕ) : (s ^ n).Finite := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hs

theorem pow_div_pow_eq_pow_sub_of_lt {L : Type*} [Field L] (x : L) {N e : ℕ} (h : e < N) : x ^ N / x ^ e = x ^ (N - e) := by
  by_cases hx : x = 0
  · subst hx; rw [zero_pow (by omega : N ≠ 0), zero_div, zero_pow (by omega : N - e ≠ 0)]
  · rw [pow_sub₀ x hx h.le, div_eq_mul_inv]

section Gen
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [FiniteDimensional K L]

noncomputable instance instFintypeGaloisGroup : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _

def conjugateIdealGenerators (α : L → L) (s : L → K) (Sβ : Set K) (N : ℕ) (Co : Finset L) (i : (L ≃ₐ[K] L) × Co) : Set L :=
  {i.1 (α i.2), algebraMap K L (s i.2)} ∪ algebraMap K L '' (Sβ ^ N)

noncomputable def productIdealGenerators (α : L → L) (s : L → K) (Sβ : Set K) (N : ℕ) (Co : Finset L) : Set L :=
  ∏ i ∈ (Finset.univ : Finset ((L ≃ₐ[K] L) × Co)), conjugateIdealGenerators α s Sβ N Co i

variable (α : L → L) (s : L → K) (Sβ : Set K) (N : ℕ) (Co : Finset L)

theorem productIdealGenerators_finite (hSβ : Sβ.Finite) : (productIdealGenerators α s Sβ N Co).Finite :=
  finite_prod_of_finite_sets _ _ fun _ => (Set.toFinite _).union ((finite_pow_of_finite_set _ hSβ N).image _)

theorem mem_productIdealGenerators_iff (x : L) : x ∈ productIdealGenerators α s Sβ N Co ↔
    ∃ g : (L ≃ₐ[K] L) × Co → L, (∀ i, g i ∈ conjugateIdealGenerators α s Sβ N Co i) ∧ ∏ i, g i = x := by
  unfold productIdealGenerators
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨g, fun i => hg (Finset.mem_univ i), rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact ⟨g, fun {i} _ => hg i, rfl⟩

theorem prod_mem_productIdealGenerators (g : (L ≃ₐ[K] L) × Co → L) (hg : ∀ i, g i ∈ conjugateIdealGenerators α s Sβ N Co i) :
    ∏ i, g i ∈ productIdealGenerators α s Sβ N Co := (mem_productIdealGenerators_iff α s Sβ N Co _).2 ⟨g, hg, rfl⟩

theorem algEquiv_apply_eq_self_of_mem_image_pow (σ : L ≃ₐ[K] L) {y : L} (hy : y ∈ algebraMap K L '' (Sβ ^ N)) : σ y = y := by
  obtain ⟨z, -, rfl⟩ := hy; exact σ.commutes z

theorem algEquiv_apply_mem_conjugateIdealGenerators (σ : L ≃ₐ[K] L) (i : (L ≃ₐ[K] L) × Co) {y : L} (hy : y ∈ conjugateIdealGenerators α s Sβ N Co i) :
    σ y ∈ conjugateIdealGenerators α s Sβ N Co (σ * i.1, i.2) := by
  rcases hy with (rfl | rfl) | hy
  · exact Or.inl (Or.inl (by simp [AlgEquiv.mul_apply]))
  · exact Or.inl (Or.inr (by simp))
  · rw [algEquiv_apply_eq_self_of_mem_image_pow Sβ N σ hy]; exact Or.inr hy

theorem algEquiv_apply_mem_productIdealGenerators (σ : L ≃ₐ[K] L) {x : L} (hx : x ∈ productIdealGenerators α s Sβ N Co) : σ x ∈ productIdealGenerators α s Sβ N Co := by
  obtain ⟨g, hg, rfl⟩ := (mem_productIdealGenerators_iff α s Sβ N Co x).1 hx
  let e : (L ≃ₐ[K] L) × Co ≃ (L ≃ₐ[K] L) × Co :=
    { toFun := fun i => (σ * i.1, i.2), invFun := fun i => (σ⁻¹ * i.1, i.2),
      left_inv := fun i => by simp, right_inv := fun i => by simp }
  rw [map_prod]
  refine (mem_productIdealGenerators_iff α s Sβ N Co _).2 ⟨fun i => σ (g (e.symm i)), fun i => ?_, ?_⟩
  · have := algEquiv_apply_mem_conjugateIdealGenerators α s Sβ N Co σ (e.symm i) (hg (e.symm i))
    have he : ((σ * (e.symm i).1, (e.symm i).2) : (L ≃ₐ[K] L) × Co) = i := e.apply_symm_apply i
    rw [he] at this; exact this
  · exact (Fintype.prod_equiv e _ _ fun i => by simp).symm

theorem mem_subalgebra_of_mem_set_pow {A : Subalgebra k K} (hSβ : Sβ ⊆ A) {y : K} (hy : y ∈ Sβ ^ N) : y ∈ A := by
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 hy
  rw [List.prod_ofFn]
  exact A.prod_mem fun i _ => hSβ (f i).2

theorem productIdealGenerators_subset {A : Subalgebra k K} {At : Subalgebra k L} (hAt : (At : Set L) = integralClosureInField A) (hSβ : Sβ ⊆ A)
    (hα : ∀ c ∈ Co, α c ∈ At) (hs : ∀ c ∈ Co, s c ∈ A) : productIdealGenerators α s Sβ N Co ⊆ At := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := (mem_productIdealGenerators_iff α s Sβ N Co x).1 hx
  refine At.prod_mem fun i _ => ?_
  rcases hg i with (h | h) | ⟨z, hz, h⟩
  · rw [h]; exact algEquiv_apply_mem_of_coe_eq_integralClosureInField hAt i.1 (hα _ i.2.2)
  · rw [h]; exact algebraMap_mem_of_coe_eq_integralClosureInField hAt (hs _ i.2.2)
  · rw [← h]; exact algebraMap_mem_of_coe_eq_integralClosureInField hAt (mem_subalgebra_of_mem_set_pow Sβ N hSβ hz)

end Gen

end Foliation.Curves.GlobalStep
