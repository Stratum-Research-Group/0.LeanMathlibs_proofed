import Foliation.Curves.LocalToGlobal.KummerDataTransport
import Foliation.Curves.GlobalStep.KummerGaloisTransitive

namespace Foliation.Curves.LocalToGlobal
open Compat.Torification Statement.CompleteModels Polynomial

universe u

variable {k K L₁ L₂ : Type u} [Field k] [Field K] [Algebra k K] [Field L₁] [Field L₂] [Algebra K L₁] [Algebra K L₂]
  [Algebra k L₁] [Algebra k L₂] [IsScalarTower k K L₁] [IsScalarTower k K L₂]

theorem map_mem_ocl (y : Subalgebra k K) (f : L₁ →ₐ[K] L₂) {x : L₁} (hx : x ∈ GlobalStep.integralClosureSet (L := L₁) y) :
    f x ∈ GlobalStep.integralClosureSet (L := L₂) y := by
  obtain ⟨p, hp, hc, he⟩ := hx
  refine ⟨p, hp, hc, ?_⟩
  rw [← Polynomial.aeval_def] at he ⊢
  rw [Polynomial.aeval_algHom_apply, he, _root_.map_zero]

theorem vgDataAt_all_maximal_of_algEquiv (y : Subalgebra k K) (e : L₁ ≃ₐ[K] L₂) (D : Derivation k K K) (l fπ : K) {r : ℕ}
    (n : Fin r → L₁) (a : Fin r → ℕ) (c0 : Fin r → ℤ) (Ot₁ : Subalgebra k L₁) (Ot₂ : Subalgebra k L₂)
    (hO₁ : (Ot₁ : Set L₁) = GlobalStep.integralClosureSet (L := L₁) y) (hO₂ : (Ot₂ : Set L₂) = GlobalStep.integralClosureSet (L := L₂) y)
    (h : ∀ M₁ : Ideal Ot₁, M₁.IsMaximal → GlobalStep.KummerVeryGoodDataAt D l fπ n a c0 Ot₁ M₁) :
    ∀ M₂ : Ideal Ot₂, M₂.IsMaximal → GlobalStep.KummerVeryGoodDataAt D l fπ (fun i => e (n i)) a c0 Ot₂ M₂ := by
  intro M₂ hM₂
  set τ : L₁ ≃ₐ[k] L₂ := e.restrictScalars k with hτ
  have hmem₁ : ∀ x, x ∈ Ot₁ ↔ x ∈ GlobalStep.integralClosureSet (L := L₁) y := fun x => by rw [← SetLike.mem_coe, hO₁]
  have hmem₂ : ∀ x, x ∈ Ot₂ ↔ x ∈ GlobalStep.integralClosureSet (L := L₂) y := fun x => by rw [← SetLike.mem_coe, hO₂]
  have hO : ∀ x, x ∈ Ot₂ ↔ τ.symm x ∈ Ot₁ := by
    intro x
    rw [hmem₁, hmem₂]
    constructor
    · intro hx; exact map_mem_ocl y (e.symm : L₂ →ₐ[K] L₁) hx
    · intro hx
      have := map_mem_ocl y (e : L₁ →ₐ[K] L₂) hx
      have h2 : (e : L₁ →ₐ[K] L₂) (τ.symm x) = x := e.apply_symm_apply x
      rwa [h2] at this
  have hO' : ∀ x ∈ Ot₁, τ x ∈ Ot₂ := fun x hx => (hO (τ x)).2 (by rwa [τ.symm_apply_apply])
  let ψ : Ot₁ →+* Ot₂ :=
    { toFun := fun x => ⟨τ x, hO' x x.2⟩
      map_one' := Subtype.ext (_root_.map_one τ), map_mul' := fun a b => Subtype.ext (_root_.map_mul τ _ _),
      map_zero' := Subtype.ext (_root_.map_zero τ), map_add' := fun a b => Subtype.ext (_root_.map_add τ _ _) }
  have hψ : Function.Surjective ψ := fun z =>
    ⟨⟨τ.symm z, (hO z).1 z.2⟩, Subtype.ext (τ.apply_symm_apply _)⟩
  have hM₁ : (M₂.comap ψ).IsMaximal := Ideal.comap_isMaximal_of_surjective ψ hψ
  refine vgDataAt_of_algEquiv e D l fπ n a c0 hM₂ ?_ (h _ hM₁)
  exact mem_localizationAt_iff_algEquiv_symm τ hO (fun x hx hx' => Iff.rfl)

end Foliation.Curves.LocalToGlobal
