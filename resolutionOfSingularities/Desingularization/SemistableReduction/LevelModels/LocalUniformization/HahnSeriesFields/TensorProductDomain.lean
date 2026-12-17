import Mathlib

open TensorProduct

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] [Algebra K P] [Algebra K Q]

theorem exists_algHom_ne_zero [IsAlgClosed K] [IsDomain P] [Algebra.FiniteType K P] {a : P}
    (ha : a ≠ 0) : ∃ χ : P →ₐ[K] K, χ a ≠ 0 := by
  have hJ : IsJacobsonRing P := isJacobsonRing_of_finiteType (A := K)
  have h0 : (⊥ : Ideal P).jacobson = ⊥ := hJ.out' _ Ideal.isPrime_bot.isRadical
  have : a ∉ (⊥ : Ideal P).jacobson := by rw [h0]; simpa using ha
  rw [Ideal.jacobson, Ideal.mem_sInf] at this
  push Not at this
  obtain ⟨m, ⟨-, hm⟩, ham⟩ := this
  letI := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (P ⧸ m)
  let e : K ≃ₐ[K] (P ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId K (P ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m), ?_⟩
  simpa [Ideal.Quotient.eq_zero_iff_mem] using ham

theorem tensorProduct_mul_ne_zero_of_finiteType [IsAlgClosed K] [IsDomain P] [IsDomain Q] [Algebra.FiniteType K P]
    {x y : P ⊗[K] Q} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  let b := Module.Basis.ofVectorSpace K Q
  let B := Algebra.TensorProduct.basis P b
  obtain ⟨i, hi⟩ : ∃ i, B.repr x i ≠ 0 := by
    by_contra h; push Not at h
    exact hx (B.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  obtain ⟨j, hj⟩ : ∃ i, B.repr y i ≠ 0 := by
    by_contra h; push Not at h
    exact hy (B.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  obtain ⟨χ, hχ⟩ := exists_algHom_ne_zero (K := K) (mul_ne_zero hi hj)
  let θ : P ⊗[K] Q →ₐ[K] Q :=
    Algebra.TensorProduct.productMap ((Algebra.ofId K Q).comp χ) (AlgHom.id K Q)
  have key : ∀ z i, b.repr (θ z) i = χ (B.repr z i) := by
    intro z i
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul p q =>
      simp only [θ, B, Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.basis_repr_tmul]
      simp [← Algebra.smul_def, Algebra.ofId_apply]
  intro h
  have h1 : θ x * θ y = 0 := by rw [← map_mul, h, map_zero]
  rw [map_mul] at hχ
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have := key x i
    rw [h2] at this
    exact left_ne_zero_of_mul hχ (by simpa using this.symm)
  · have := key y j
    rw [h2] at this
    exact right_ne_zero_of_mul hχ (by simpa using this.symm)

theorem exists_finset_forall_subalgebra_map_eq (x : P ⊗[K] Q) : ∃ s : Finset P, ∀ S : Subalgebra K P,
    (s : Set P) ⊆ S → ∃ z, Algebra.TensorProduct.map S.val (AlgHom.id K Q) z = x := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun S _ => ⟨0, by simp⟩⟩
  | tmul p q => exact ⟨{p}, fun S h => ⟨(⟨p, h (by simp)⟩ : S) ⊗ₜ q, by simp⟩⟩
  | add a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    refine ⟨s ∪ t, fun S h => ?_⟩
    obtain ⟨z, hz⟩ := hs S (fun x hx => h (by simp at hx ⊢; exact Or.inl hx))
    obtain ⟨w, hw⟩ := ht S (fun x hx => h (by simp at hx ⊢; exact Or.inr hx))
    exact ⟨z + w, by rw [map_add, hz, hw]⟩

theorem isDomain_tensorProduct [IsAlgClosed K] [IsDomain P] [IsDomain Q] : IsDomain (P ⊗[K] Q) := by
  classical
  have : NoZeroDivisors (P ⊗[K] Q) := by
    constructor
    intro x y h
    by_contra hn
    push Not at hn
    obtain ⟨s, hs⟩ := exists_finset_forall_subalgebra_map_eq x
    obtain ⟨t, ht⟩ := exists_finset_forall_subalgebra_map_eq y
    let S := Algebra.adjoin K ((s ∪ t : Finset P) : Set P)
    have : Algebra.FiniteType K S := (Subalgebra.fg_iff_finiteType S).mp ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := hs S (fun x hx => Algebra.subset_adjoin (by simp at hx ⊢; exact Or.inl hx))
    obtain ⟨w, hw⟩ := ht S (fun x hx => Algebra.subset_adjoin (by simp at hx ⊢; exact Or.inr hx))
    have hinj : Function.Injective (Algebra.TensorProduct.map S.val (AlgHom.id K Q)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := Q) S.val.toLinearMap
        Subtype.val_injective
    refine tensorProduct_mul_ne_zero_of_finiteType (x := z) (y := w) ?_ ?_ (hinj (by rw [map_mul, hz, hw, h, map_zero]))
    · rintro rfl; exact hn.1 (by simpa using hz.symm)
    · rintro rfl; exact hn.2 (by simpa using hw.symm)
  exact NoZeroDivisors.to_isDomain _

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
