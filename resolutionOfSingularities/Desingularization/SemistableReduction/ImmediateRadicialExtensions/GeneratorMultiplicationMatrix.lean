import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorSpectrumRestriction
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorSpectrumTransitivity
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.Amalgamation
open scoped TensorProduct
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OpenFiniteFibers

section
variable {C B K N' : Type u} [Field C] [Field B] [Field K] [Field N'] [Algebra C B] [Algebra C K]
  [Algebra B K] [IsScalarTower C B K] [Algebra C N']

variable (C N') in
noncomputable abbrev includeTensor : B ⊗[C] N' →ₐ[C] K ⊗[C] N' :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K) (AlgHom.id C N')

variable (C N') in
noncomputable abbrev genTensor (pb : PowerBasis B K) : K ⊗[C] N' := pb.gen ⊗ₜ (1 : N')

theorem exists_eq_sum_includeTensor_mul_genTensor_pow (pb : PowerBasis B K) (t : K ⊗[C] N') :
    ∃ a : Fin pb.dim → B ⊗[C] N', t = ∑ k, includeTensor C N' (a k) * genTensor C N' pb ^ (k : ℕ) := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul u m =>
    refine ⟨fun k => pb.basis.repr u k ⊗ₜ m, ?_⟩
    conv_lhs => rw [← pb.basis.sum_repr u]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [PowerBasis.coe_basis, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.smul_def]
  | add s t hs ht =>
    obtain ⟨a, rfl⟩ := hs
    obtain ⟨b, rfl⟩ := ht
    exact ⟨a + b, by simp [add_mul, Finset.sum_add_distrib]⟩

noncomputable def mulMatrix (pb : PowerBasis B K) (h : K ⊗[C] N') :
    Matrix (Fin pb.dim) (Fin pb.dim) (B ⊗[C] N') :=
  fun k i => Classical.choose (exists_eq_sum_includeTensor_mul_genTensor_pow pb (h * genTensor C N' pb ^ (i : ℕ))) k

theorem mul_genTensor_pow_eq_sum_mulMatrix (pb : PowerBasis B K) (h : K ⊗[C] N') (i : Fin pb.dim) :
    h * genTensor C N' pb ^ (i : ℕ) = ∑ k, includeTensor C N' (mulMatrix pb h k i) * genTensor C N' pb ^ (k : ℕ) :=
  Classical.choose_spec (exists_eq_sum_includeTensor_mul_genTensor_pow pb (h * genTensor C N' pb ^ (i : ℕ)))

theorem charpoly_mulMatrix_map_eq_prod {Ω : Type u} [Field Ω] (pb : PowerBasis B K) (h : K ⊗[C] N')
    (ψ : B ⊗[C] N' →+* Ω) (ρ : Fin pb.dim → Ω) (hρ : Function.Injective ρ)
    (φ : Fin pb.dim → (K ⊗[C] N' →+* Ω)) (hφι : ∀ j r, φ j (includeTensor C N' r) = ψ r)
    (hφΘ : ∀ j, φ j (genTensor C N' pb) = ρ j) :
    (mulMatrix pb h).charpoly.map ψ = ∏ j, (X - Polynomial.C (φ j h)) := by
  set V := Matrix.vandermonde ρ
  have hV : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.mpr hρ).isUnit
  have key : V * (mulMatrix pb h).map ψ = Matrix.diagonal (fun j => φ j h) * V := by
    ext j i
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.vandermonde_apply, V]
    have := congrArg (φ j) (mul_genTensor_pow_eq_sum_mulMatrix pb h i)
    simp only [map_mul, map_sum, map_pow, hφι, hφΘ] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have e : (mulMatrix pb h).map ψ = V⁻¹ * (Matrix.diagonal (fun j => φ j h) * V) := by
    rw [← key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV, Matrix.one_mul]
  rw [← Matrix.charpoly_map, e, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV,
    Matrix.mul_one, Matrix.charpoly_diagonal]

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.OpenFiniteFibers
