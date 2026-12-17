import Mathlib
open IsLocalRing TensorProduct Module

universe u
namespace Foliation.Compat.Regularity

variable {B : Type u} [CommRing B] [IsLocalRing B] [IsDomain B]

theorem free_of_finrank_residueField_le_finrank_fractionRing (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K]
    (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M]
    (h : finrank (ResidueField B) (ResidueField B ⊗[B] M) ≤ finrank K (K ⊗[B] M)) :
    Module.Free B M := by
  classical
  set n := finrank (ResidueField B) (ResidueField B ⊗[B] M) with hn
  let bk : Basis (Fin n) (ResidueField B) (ResidueField B ⊗[B] M) :=
    Module.finBasis (ResidueField B) _

  have hsurj : Function.Surjective (TensorProduct.mk B (ResidueField B) M 1) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_eq_map]
    exact (map_tensorProduct_mk_eq_top (N := (⊤ : Submodule B M))).mpr rfl
  choose v hv using fun i => hsurj (bk i)
  have hv' : ∀ i, (1 : ResidueField B) ⊗ₜ[B] v i = bk i := hv
  have hspanB : Submodule.span B (Set.range v) = ⊤ :=
    span_eq_top_of_tmul_eq_basis v bk hv'

  let w : Fin n → K ⊗[B] M := fun i => (1 : K) ⊗ₜ[B] v i
  have hspanK : Submodule.span K (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul a m =>
      have e : (a ⊗ₜ[B] m : K ⊗[B] M) = a • ((1 : K) ⊗ₜ[B] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e]
      apply Submodule.smul_mem
      have hm : m ∈ Submodule.span B (Set.range v) := hspanB ▸ Submodule.mem_top
      have hm' := Submodule.mem_map_of_mem (f := TensorProduct.mk B K M 1) hm
      rw [Submodule.map_span, ← Set.range_comp] at hm'
      exact Submodule.span_le_restrictScalars B K _ hm'
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have hcard : Fintype.card (Fin n) = finrank K (K ⊗[B] M) := by
    refine le_antisymm (by simpa using h) ?_
    have := finrank_range_le_card (R := K) w
    rwa [Set.finrank, hspanK, finrank_top] at this
  have hliK : LinearIndependent K w :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspanK.ge hcard

  have hliB : LinearIndependent B v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : ∑ j, algebraMap B K (g j) • w j = 0 := by
      calc ∑ j, algebraMap B K (g j) • w j = ∑ j, g j • w j := by
            simp only [algebraMap_smul]
        _ = TensorProduct.mk B K M 1 (∑ j, g j • v j) := by
            simp [map_sum, w]
        _ = 0 := by rw [hg, map_zero]
    have h2 := Fintype.linearIndependent_iff.mp hliK _ h1 i
    exact IsFractionRing.injective B K (by rw [h2, map_zero])
  exact Module.Free.of_basis (Basis.mk hliB hspanB.ge)

end Foliation.Compat.Regularity
