import Desingularization.SemistableReduction.OrthonormalFrames.TateAlgebraMembership
import Desingularization.HahnEmbedding.TensorProductDomain
open scoped TensorProduct
open Polynomial

namespace Desingularization.SemistableReduction.AffinoidFrames.LinearDisjointness

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem linearDisjoint_algebraAdjoin_of_algebraicIndependent (B : Subalgebra k Ω) {ι : Type*} (y : ι → Ω) (hy : AlgebraicIndependent B y) :
    (Algebra.adjoin k (Set.range y)).LinearDisjoint B := by
  have hk : AlgebraicIndependent k y := hy.restrictScalars (R := k) (K := B) (by
    intro a b h; simpa using congrArg Subtype.val h)
  let a := (MvPolynomial.basisMonomials ι k).map hk.aevalEquiv.toLinearEquiv
  refine Subalgebra.LinearDisjoint.of_basis_left _ _ a ?_
  have e : ((Algebra.adjoin k (Set.range y)).val ∘ a) =
      (MvPolynomial.aeval (R := B) y).toLinearMap ∘ MvPolynomial.basisMonomials ι B := by
    ext s; simp [a, MvPolynomial.aeval_monomial]
  rw [e]
  exact (MvPolynomial.basisMonomials ι B).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr ((algebraicIndependent_iff_injective_aeval).mp hy))

end

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

noncomputable def tensorInclusionMap (A B D : Subalgebra k Ω) (hDA : D ≤ A) : D ⊗[k] B →ₐ[k] A ⊗[k] B :=
  Algebra.TensorProduct.map (Subalgebra.inclusion hDA) (AlgHom.id k B)

theorem mulMap_tensorInclusionMap (A B D : Subalgebra k Ω) (hDA : D ≤ A) (x : D ⊗[k] B) :
    A.mulMap B (tensorInclusionMap A B D hDA x) = D.mulMap B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul d b => simp [tensorInclusionMap]
  | add x y hx hy => simp [map_add, hx, hy]

noncomputable def includeLeftToRange (A B D : Subalgebra k Ω) (hDA : D ≤ A) : D →ₐ[k] (tensorInclusionMap A B D hDA).range :=
  (tensorInclusionMap A B D hDA).rangeRestrict.comp Algebra.TensorProduct.includeLeft

theorem includeLeftToRange_coe (A B D : Subalgebra k Ω) (hDA : D ≤ A) (d : D) :
    (includeLeftToRange A B D hDA d : A ⊗[k] B) = (Subalgebra.inclusion hDA d) ⊗ₜ[k] (1 : B) := by
  have h : (includeLeftToRange A B D hDA d : A ⊗[k] B) = tensorInclusionMap A B D hDA (d ⊗ₜ[k] 1) := rfl
  rw [h]
  simp [tensorInclusionMap]

theorem includeLeftToRange_injective (A B D : Subalgebra k Ω) (hDA : D ≤ A) : Function.Injective (includeLeftToRange A B D hDA) := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  have h1 : A.mulMap B (includeLeftToRange A B D hDA d : A ⊗[k] B) = 0 := by rw [hd]; simp
  rw [includeLeftToRange_coe] at h1
  have h2 : (d : Ω) = 0 := by simpa using h1
  exact Subtype.ext h2

theorem isAlgebraic_tmul_one_range_tensorInclusionMap (A B D : Subalgebra k Ω) (hDA : D ≤ A) (a : A) (ha : IsAlgebraic D (a : Ω)) :
    IsAlgebraic (tensorInclusionMap A B D hDA).range (a ⊗ₜ[k] (1 : B)) := by
  obtain ⟨P, hP0, hP⟩ := ha
  refine ⟨P.map (includeLeftToRange A B D hDA).toRingHom,
    (Polynomial.map_ne_zero_iff (includeLeftToRange_injective A B D hDA)).mpr hP0, ?_⟩
  have hc : (algebraMap (tensorInclusionMap A B D hDA).range (A ⊗[k] B)).comp (includeLeftToRange A B D hDA).toRingHom =
      (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := B)).comp
        (Subalgebra.inclusion hDA).toRingHom := by
    ext d
    rw [RingHom.comp_apply, RingHom.comp_apply]
    exact (includeLeftToRange_coe A B D hDA d).trans (by simp)
  have h0 : Polynomial.eval₂ (Subalgebra.inclusion hDA).toRingHom a P = 0 := by
    have e := Polynomial.hom_eval₂ P (Subalgebra.inclusion hDA).toRingHom A.val.toRingHom a
    have e2 : A.val.toRingHom.comp (Subalgebra.inclusion hDA).toRingHom = algebraMap D Ω := by
      ext; rfl
    rw [e2] at e
    apply Subtype.val_injective
    change A.val.toRingHom _ = (0 : Ω)
    rw [e]
    simpa [Polynomial.aeval_def] using hP
  have e3 := Polynomial.hom_eval₂ P (Subalgebra.inclusion hDA).toRingHom
    (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := B)) a
  rw [h0, map_zero] at e3
  have e4 : (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := B)) a =
      a ⊗ₜ[k] (1 : B) := by simp
  rw [e4] at e3
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]
  exact e3.symm

theorem linearDisjoint_of_isAlgebraic_of_linearDisjoint (A B D : Subalgebra k Ω) [IsDomain (A ⊗[k] B)] (hDA : D ≤ A)
    (hD : D.LinearDisjoint B) (halg : ∀ a ∈ A, IsAlgebraic D a) : A.LinearDisjoint B := by
  rw [Subalgebra.linearDisjoint_iff_injective]
  have hR : ∀ r : (tensorInclusionMap A B D hDA).range, A.mulMap B r = 0 → r = 0 := by
    rintro ⟨_, s, rfl⟩ h
    have h' : D.mulMap B s = 0 := by rw [← mulMap_tensorInclusionMap A B D hDA]; exact h
    have hs := (Subalgebra.linearDisjoint_iff_injective.mp hD) (h'.trans (map_zero _).symm)
    apply Subtype.ext
    simp [hs]
  have halgT : ∀ t : A ⊗[k] B, IsAlgebraic (tensorInclusionMap A B D hDA).range t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact isAlgebraic_zero
    | tmul a b =>
      have e : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by simp
      rw [e]
      have hb : (1 : A) ⊗ₜ[k] b ∈ (tensorInclusionMap A B D hDA).range := ⟨(1 : D) ⊗ₜ b, by simp [tensorInclusionMap]⟩
      have h5 : IsAlgebraic (tensorInclusionMap A B D hDA).range
          (algebraMap (tensorInclusionMap A B D hDA).range (A ⊗[k] B) ⟨_, hb⟩) := isAlgebraic_algebraMap _
      exact (isAlgebraic_tmul_one_range_tensorInclusionMap A B D hDA a (halg a a.2)).mul h5
    | add x y hx hy => exact hx.add hy
  rw [injective_iff_map_eq_zero]
  intro t ht
  by_contra h0
  have hI := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker (A.mulMap B).toRingHom) h0
    (by simpa using ht) (halgT t)
  apply hI
  refine le_antisymm ?_ bot_le
  intro r hr
  simp only [Ideal.mem_comap, RingHom.mem_ker] at hr
  exact Ideal.mem_bot.2 (hR r hr)
end

universe uF in
open IntermediateField.algebraAdjoinAdjoin in
theorem linearDisjoint_of_free_of_algClosed : LinearDisjointOfFreeAlgClosed.{uF} := by
  intro k₀ Ω _ _ _ _ A B m y hyA hy halg
  rw [IntermediateField.linearDisjoint_iff']
  have : IsDomain (A.toSubalgebra ⊗[k₀] B.toSubalgebra) := Desingularization.AbsorbingWords.AlgebraicClosureMatroid.isDomain_tensorProduct_of_isAlgClosed
  have hDA : Algebra.adjoin k₀ (Set.range y) ≤ A.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hyA i)
  refine linearDisjoint_of_isAlgebraic_of_linearDisjoint _ _ _ hDA (linearDisjoint_algebraAdjoin_of_algebraicIndependent B.toSubalgebra y hy) ?_
  intro a ha
  exact (halg a ha).restrictScalars (Algebra.adjoin k₀ (Set.range y))

end Desingularization.SemistableReduction.AffinoidFrames.LinearDisjointness
