import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.LinearAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.LocalizedDifferentials
open KaehlerDifferential TensorProduct IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.smul_residueField_tensor_eq_zero {L : Type*} [CommRing L] [IsLocalRing L] {M : Type*} [AddCommGroup M]
    [Module L M] (l : L) (hl : l ∈ maximalIdeal L) (x : ResidueField L ⊗[L] M) : l • x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul k m =>
    have hz : algebraMap L (ResidueField L) l = 0 := (residue_eq_zero_iff l).mpr hl
    rw [TensorProduct.smul_tmul', Algebra.smul_def, hz, zero_mul, TensorProduct.zero_tmul]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.map_mem_span_image_of_mem_span {A L : Type*} [CommRing A] [CommRing L] [Algebra A L] {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module L N] [IsScalarTower A L N]
    (φ : M →ₗ[A] N) (S : Set M) (m : M) (hm : m ∈ Submodule.span A S) :
    φ m ∈ Submodule.span L (φ '' S) := by
  have hmap : φ m ∈ (Submodule.span A S).map φ := Submodule.mem_map_of_mem hm
  rw [Submodule.map_span] at hmap
  exact Submodule.span_le_restrictScalars A L _ hmap

variable {Q A L : Type*} [CommRing Q] [CommRing A] [CommRing L] [Algebra Q A] [Algebra A L] [Algebra Q L]
  [IsScalarTower Q A L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.span_differentials_localization_eq_top (M : Submonoid A) [IsLocalization M L] {σ : Type*} (g : σ → A)
    (hg : Submodule.span A (Set.range fun i => D Q A (g i)) = ⊤) :
    Submodule.span L (Set.range fun i => D Q L (algebraMap A L (g i))) = ⊤ := by
  rw [eq_top_iff, ← span_range_map_derivation_of_isLocalization Q A L M, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.map_mem_span_image_of_mem_span (L := L) (map Q Q A L) _ (D Q A a) (by rw [hg]; trivial)
  rw [← Set.range_comp] at h
  have he : (⇑(map Q Q A L) ∘ fun i => D Q A (g i)) = fun i => D Q L (algebraMap A L (g i)) := by
    funext i
    simp [map_D]
  rw [he] at h
  exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.LocalizedDifferentials
