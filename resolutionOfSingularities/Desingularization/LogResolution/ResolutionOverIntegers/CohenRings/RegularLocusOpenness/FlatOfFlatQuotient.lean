import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatQuotientWeaklyRegular
open IsLocalRing TensorProduct RingTheory.Sequence
open scoped Pointwise

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace MiracleFlatness

noncomputable def quotSmulTopEquivQuotMap {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A) :
    (B ⧸ (I • (⊤ : Submodule A B))) ≃ₗ[A ⧸ I] (B ⧸ I.map (algebraMap A B)) :=
  let e : (B ⧸ (I • (⊤ : Submodule A B))) ≃ₗ[A] (B ⧸ I.map (algebraMap A B)) :=
    equivOfSurjectiveOfKerEq (I • (⊤ : Submodule A B)).mkQ (Ideal.Quotient.mkₐ A (I.map (algebraMap A B))).toLinearMap
      (Submodule.mkQ_surjective _) (Ideal.Quotient.mkₐ_surjective A _) (by
        rw [Submodule.ker_mkQ, Ideal.smul_top_eq_map]
        ext x
        simp [Ideal.Quotient.eq_zero_iff_mem])
  { e with
    map_smul' := by
      intro c y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      simp only [RingHom.id_apply]
      show e (a • y) = Ideal.Quotient.mk I a • e y
      rw [e.map_smul, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul] }

theorem flat_of_flat_quotient_span_singleton (hLC : LocalFlatnessCriterion.{u,v,v}) {A : Type u} {B : Type v} [CommRing A] [CommRing B] [IsNoetherianRing A]
    [IsLocalRing B] [IsNoetherianRing B] [Algebra A B] (x : A) (hxA : IsSMulRegular A x) (hxB : IsSMulRegular B x)
    (hxm : algebraMap A B x ∈ maximalIdeal B)
    (hfl : Module.Flat (A ⧸ Ideal.span {x}) (B ⧸ (Ideal.span {x}).map (algebraMap A B))) : Module.Flat A B := by
  refine hLC A B B (Ideal.span {x}) ?_ (Module.Flat.of_linearEquiv (quotSmulTopEquivQuotMap _)) ?_
  · rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact hxm
  · let φ : A →ₗ[A] Ideal.span {x} :=
      { toFun := fun a => ⟨a * x, Ideal.mem_span_singleton'.2 ⟨a, rfl⟩⟩
        map_add' := fun a b => by ext; simp [add_mul]
        map_smul' := fun a b => by ext; simp [mul_assoc] }
    have hφ : Function.Bijective φ := by
      constructor
      · intro a b h
        have : a * x = b * x := congrArg Subtype.val h
        exact hxA (by simpa [smul_eq_mul, mul_comm] using this)
      · rintro ⟨y, hy⟩
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
        exact ⟨a, rfl⟩
    let e := LinearEquiv.ofBijective φ hφ
    let u := TensorProduct.lift ((LinearMap.lsmul A B).comp (Ideal.span {x}).subtype)
    have key : ∀ t : A ⊗[A] B, u (TensorProduct.congr e (LinearEquiv.refl A B) t) = x • TensorProduct.lid A B t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp [u, e, φ, mul_smul, smul_comm x a]
      | add s t hs ht => simp only [map_add, hs, ht, smul_add]
    intro s1 s2 h
    have h1 := key ((TensorProduct.congr e (LinearEquiv.refl A B)).symm s1)
    have h2 := key ((TensorProduct.congr e (LinearEquiv.refl A B)).symm s2)
    simp only [LinearEquiv.apply_symm_apply] at h1 h2
    rw [h, h2] at h1
    have := (TensorProduct.lid A B).injective (hxB h1.symm)
    simpa using congrArg (TensorProduct.congr e (LinearEquiv.refl A B)) this

end MiracleFlatness
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
