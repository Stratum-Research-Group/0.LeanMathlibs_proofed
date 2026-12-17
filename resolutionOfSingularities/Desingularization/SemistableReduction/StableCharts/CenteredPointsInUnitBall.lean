import Desingularization.SemistableReduction.StableCharts.LevelSetOfConjugates
import Desingularization.SemistableReduction.StableCharts.LaurentMonomialEvaluation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {B : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω}

theorem isCentredPoint_of_inUnitBallOf {π π' : B →ₐ[k] Ω} (hπ : IsCentredPoint B x π) (h : InUnitBallOf x π π') : IsCentredPoint B x π' := by
  refine ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩
  · have e : π' f = π f + (π' f - π f) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hπ.1 f).1 (h.1 f).le)
  · have e : π' f = π f + (π' f - π f) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ((hπ.1 f).2 hf) (h.1 f))
  · have h2 := h.2 i f hf
    have e : π' f = π f + (π' f - π f) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h2), max_eq_left h2.le]
    exact hπ.2 i f hf

theorem norm_apply_eq_of_inUnitBallOf {π π' : B →ₐ[k] Ω} (h : InUnitBallOf x π π') (i : Fin r) (f : B)
    (hf : (f : Ω) = x i) : ‖π' f‖ = ‖π f‖ := by
  have h2 := h.2 i f hf
  have e : π' f = π f + (π' f - π f) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h2), max_eq_left h2.le]

theorem inUnitBallOf_symm {π π' : B →ₐ[k] Ω} (h : InUnitBallOf x π π') : InUnitBallOf x π' π := by
  refine ⟨fun f => by rw [norm_sub_rev]; exact h.1 f, fun i f hf => ?_⟩
  rw [norm_sub_rev, norm_apply_eq_of_inUnitBallOf h i f hf]; exact h.2 i f hf

theorem inUnitBallOf_trans {π π' π'' : B →ₐ[k] Ω} (h : InUnitBallOf x π π') (h' : InUnitBallOf x π' π'') :
    InUnitBallOf x π π'' := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have e : π'' f - π f = (π'' f - π' f) + (π' f - π f) := by ring
    rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (h'.1 f) (h.1 f))
  · have e : π'' f - π f = (π'' f - π' f) + (π' f - π f) := by ring
    rw [e]
    have a1 := h'.2 i f hf
    rw [norm_apply_eq_of_inUnitBallOf h i f hf] at a1
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt a1 (h.2 i f hf))

end

theorem apply_ne_zero_of_inv_mem {B : Subalgebra k Ω} (π : B →ₐ[k] Ω) (e : B) (hi : (e : Ω)⁻¹ ∈ B) (he : (e : Ω) ≠ 0) :
    π e ≠ 0 := by
  have hm : e * ⟨_, hi⟩ = 1 := Subtype.ext (by simp [he])
  intro h0
  have := congrArg π hm
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

theorem apply_ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {B : Subalgebra k Ω} (hRB : C.R ≤ B)
    (hinv : ∀ e ∈ C.R, ‖e‖ = 1 → e⁻¹ ∈ B) (π : B →ₐ[k] Ω)
    (hπx : ∀ i (f : B), (f : Ω) = C.x i → ‖π f‖ = ‖C.x i‖) (f : B) (hf : C.IsMonomial (f : Ω)) : π f ≠ 0 := by
  obtain ⟨e, heR, he1, α, hfe⟩ := hf
  have hx0 := C.monomialCoordinates_ne_zero
  let Xb : Fin C.r → B := fun i => ⟨C.x i, hRB (C.x_mem i).1⟩
  have hX : ∀ i, π (Xb i) ≠ 0 := fun i h => by
    have := hπx i (Xb i) rfl; rw [h, norm_zero] at this; exact hx0 i (norm_eq_zero.1 this.symm)
  let U : B := ∏ i, Xb i ^ (α i).toNat
  let V : B := ∏ i, Xb i ^ (-α i).toNat
  let E : B := ⟨e, hRB heR⟩
  have he1' : ‖e‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) he1; simpa [normValuation_apply] using this
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he1'; exact zero_ne_one he1'
  have hE : π E ≠ 0 := apply_ne_zero_of_inv_mem π E (hinv e heR he1') he0
  have hU : π U ≠ 0 := by
    simp only [U, map_prod, map_pow]; exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hX i)
  have hV0 : (V : Ω) ≠ 0 := by
    simp only [V, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
  have key : f * V = E * U := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, U, V, E, Xb, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rw [hfe, ToricPointFractions.prod_zpow_eq_div _ hx0 α]
    rw [mul_assoc, div_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
  intro h0
  have := congrArg π key
  rw [map_mul, map_mul, h0, zero_mul] at this
  exact mul_ne_zero hE hU this.symm

end
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
