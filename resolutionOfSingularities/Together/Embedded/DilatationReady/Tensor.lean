import Mathlib

open AlgebraicGeometry CategoryTheory TensorProduct

universe u

namespace Together.Embedded

theorem DilatationReady.mul_mem_mul_of_smul_tmul_eq_zero {A B R : Type u} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] (ψ : A →+* R) (κ : R →+* B) (hκ : Function.Surjective κ)
    (hκψ : κ.comp ψ = algebraMap A B)
    (I : Ideal A) {c d : ℕ} (y : Fin c → I) (g : Fin d → I) (μ : A) (b : Fin d → Fin c → B)
    (bt : Fin d → Fin c → R) (hbt : ∀ i j, κ (bt i j) = b i j)
    (hrel : ∀ i, algebraMap A B μ • ((1 : B) ⊗ₜ[A] g i + ∑ j, b i j • ((1 : B) ⊗ₜ[A] y j)) = 0)
    (i : Fin d) :
    ψ μ * (ψ (g i) + ∑ j, bt i j * ψ (y j)) ∈ RingHom.ker κ * I.map ψ := by
  let _ : Algebra A R := ψ.toAlgebra
  set J : Ideal R := RingHom.ker κ * I.map ψ with hJ
  let L : B → R := Function.surjInv hκ
  have hL : ∀ x, κ (L x) = x := Function.surjInv_eq hκ
  have hψ : ∀ r, κ (ψ r) = algebraMap A B r := fun r => by rw [← hκψ]; rfl
  have hsm : ∀ (r : A) (z : R), r • Ideal.Quotient.mk J z = Ideal.Quotient.mk J (ψ r * z) := by
    intro r z
    rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul]
    rfl
  have key : ∀ x x' : R, κ x = κ x' → ∀ a : I,
      Ideal.Quotient.mk J (x * ψ a) = Ideal.Quotient.mk J (x' * ψ a) := by
    intro x x' h a
    rw [Ideal.Quotient.eq, ← sub_mul]
    exact Ideal.mul_mem_mul (by rw [RingHom.mem_ker, map_sub, h, sub_self])
      (Ideal.mem_map_of_mem ψ a.2)
  let Φ₀ : B →ₗ[A] I →ₗ[A] R ⧸ J :=
    LinearMap.mk₂ A (fun x a => Ideal.Quotient.mk J (L x * ψ a))
      (by
        intro x x' a
        rw [← map_add, ← add_mul]
        exact key _ _ (by rw [map_add, hL, hL, hL]) a)
      (by
        intro r x a
        rw [hsm, ← mul_assoc]
        exact key _ _ (by rw [map_mul, hL, hL, hψ, Algebra.smul_def]) a)
      (by
        intro x a a'
        rw [Submodule.coe_add, map_add, mul_add, map_add])
      (by
        intro r x a
        rw [hsm, Submodule.coe_smul, smul_eq_mul, ψ.map_mul, mul_left_comm])
  let Φ : B ⊗[A] I →ₗ[A] R ⧸ J := TensorProduct.lift Φ₀
  have hT : ∀ (x : B) (a : I), Φ (x ⊗ₜ[A] a) = Ideal.Quotient.mk J (L x * ψ a) := fun x a => by
    simp only [Φ, Φ₀, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  have h1 : Φ ((1 : B) ⊗ₜ[A] g i) = Ideal.Quotient.mk J (ψ (g i)) := by
    rw [hT, key (L 1) 1 (by rw [hL, map_one]) (g i), one_mul]
  have h2 : ∀ j, Φ (b i j • ((1 : B) ⊗ₜ[A] y j)) = Ideal.Quotient.mk J (bt i j * ψ (y j)) := by
    intro j
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, hT]
    exact key _ _ (by rw [hL, hbt]) _
  have h3 : Φ (algebraMap A B μ • ((1 : B) ⊗ₜ[A] g i + ∑ j, b i j • ((1 : B) ⊗ₜ[A] y j))) =
      Ideal.Quotient.mk J (ψ μ * (ψ (g i) + ∑ j, bt i j * ψ (y j))) := by
    rw [algebraMap_smul, map_smul, map_add, map_sum, h1]
    simp only [h2]
    rw [← map_sum, ← map_add, hsm]
  rw [hrel i, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.1 h3.symm

end Together.Embedded
