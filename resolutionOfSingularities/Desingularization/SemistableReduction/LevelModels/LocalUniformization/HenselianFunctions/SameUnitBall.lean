import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometryCentredPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaurentMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω}

theorem isCentredPoint_of_inSameUnitBall {π π' : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} (hπ : IsCentredPoint B x π) (h : InSameUnitBall x π π') : IsCentredPoint B x π' := by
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

theorem norm_apply_eq_of_inSameUnitBall {π π' : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} (h : InSameUnitBall x π π') (i : Fin r) (f : B)
    (hf : (f : Ω) = x i) : ‖π' f‖ = ‖π f‖ := by
  have h2 := h.2 i f hf
  have e : π' f = π f + (π' f - π f) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h2), max_eq_left h2.le]

theorem inSameUnitBall_symm {π π' : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} (h : InSameUnitBall x π π') : InSameUnitBall x π' π := by
  refine ⟨fun f => by rw [norm_sub_rev]; exact h.1 f, fun i f hf => ?_⟩
  rw [norm_sub_rev, norm_apply_eq_of_inSameUnitBall h i f hf]; exact h.2 i f hf

theorem inSameUnitBall_trans {π π' π'' : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} (h : InSameUnitBall x π π') (h' : InSameUnitBall x π' π'') :
    InSameUnitBall x π π'' := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have e : π'' f - π f = (π'' f - π' f) + (π' f - π f) := by ring
    rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (h'.1 f) (h.1 f))
  · have e : π'' f - π f = (π'' f - π' f) + (π' f - π f) := by ring
    rw [e]
    have a1 := h'.2 i f hf
    rw [norm_apply_eq_of_inSameUnitBall h i f hf] at a1
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt a1 (h.2 i f hf))

end

theorem map_ne_zero_of_inv_mem {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (e : B) (hi : (e : Ω)⁻¹ ∈ B) (he : (e : Ω) ≠ 0) :
    π e ≠ 0 := by
  have hm : e * ⟨_, hi⟩ = 1 := Subtype.ext (by simp [he])
  intro h0
  have := congrArg π hm
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

theorem exists_groundValuationRing_mul_eq (γ : k) (hγ : γ ≠ 0) : ∃ g₁ g₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₁ ≠ 0 ∧
    algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂ ≠ 0 ∧ algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₁ * algebraMap k Ω γ = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂ := by
  have hA : algebraMap k Ω γ ≠ 0 := (map_ne_zero _).2 hγ
  rcases le_total (normValuation Ω (algebraMap k Ω γ)) 1 with h | h
  · refine ⟨1, ⟨γ, (Valuation.mem_integer_iff _ _).2 (by rw [Valuation.comap_apply]; exact h)⟩, by simp, hA, ?_⟩
    rw [map_one, one_mul]; rfl
  · have hi : normValuation Ω (algebraMap k Ω γ⁻¹) ≤ 1 := by
      rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ h
    refine ⟨⟨γ⁻¹, (Valuation.mem_integer_iff _ _).2 (by rw [Valuation.comap_apply]; exact hi)⟩, 1, ?_, by simp, ?_⟩
    · show algebraMap k Ω γ⁻¹ ≠ 0; rw [map_inv₀]; exact inv_ne_zero hA
    · show algebraMap k Ω γ⁻¹ * algebraMap k Ω γ = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω 1
      rw [map_inv₀, inv_mul_cancel₀ hA, map_one]

theorem apply_ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hRB : C.R ≤ B)
    (hinv : ∀ e ∈ C.R, ‖e‖ = 1 → e⁻¹ ∈ B) (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hπx : ∀ i (f : B), (f : Ω) = C.x i → ‖π f‖ = ‖C.x i‖) (f : B) (hf : C.IsMonomial (f : Ω)) : π f ≠ 0 := by
  obtain ⟨γ, hγ, e, heR, he1, α, hfe⟩ := hf
  obtain ⟨g₁, g₂, -, hg₂, hgg⟩ := exists_groundValuationRing_mul_eq (Ω := Ω) γ hγ
  have hx0 := C.boundaryCoord_ne_zero
  let Xb : Fin C.r → B := fun i => ⟨C.x i, hRB (C.x_mem i).1⟩
  have hX : ∀ i, π (Xb i) ≠ 0 := fun i h => by
    have := hπx i (Xb i) rfl; rw [h, norm_zero] at this; exact hx0 i (norm_eq_zero.1 this.symm)
  let U : B := ∏ i, Xb i ^ (α i).toNat
  let V : B := ∏ i, Xb i ^ (-α i).toNat
  let E : B := ⟨e, hRB heR⟩
  have he1' : ‖e‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) he1; simpa [normValuation_apply] using this
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he1'; exact zero_ne_one he1'
  have hE : π E ≠ 0 := map_ne_zero_of_inv_mem π E (hinv e heR he1') he0
  have hU : π U ≠ 0 := by
    simp only [U, map_prod, map_pow]; exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hX i)
  have hV0 : (V : Ω) ≠ 0 := by
    simp only [V, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
  have key : algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) B g₁ * f * V = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) B g₂ * E * U := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, U, V, E, Xb, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow]
    have hQ : (∏ i, C.x i ^ (-α i).toNat) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
    rw [hfe, ToricSubalgebra.prod_zpow_eq_div _ hx0 α, ← hgg]
    field_simp
  intro h0
  have := congrArg π key
  simp only [map_mul, AlgHom.commutes, h0, mul_zero, zero_mul] at this
  exact mul_ne_zero (mul_ne_zero hg₂ hE) hU this.symm

end
end GenericPush
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
