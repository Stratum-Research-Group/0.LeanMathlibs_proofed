import Desingularization.SemistableReduction.AdditivePolynomials.UnitRegion
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TensorTransitionMatrix

variable {p : ℕ} [hp : Fact p.Prime]

namespace TensorWindowData
variable {E Kb : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
  [IsUltrametricDist Kb] {Kc : Subfield Kb} {n : ℕ} (S : TensorWindowData p E Kb Kc n)

theorem transitionEntry_id (a l : Fin S.F.m) :
    transitionEntry S.taylor (RingHom.id Kb) (RingHom.id Kb) S.mappedMatrix a l = S.taylor ((1 : Matrix (Fin S.F.m) (Fin S.F.m) Kb) a l) := by
  rw [← Matrix.mul_nonsing_inv S.mappedMatrix S.isUnit_det_mappedMatrix, Matrix.mul_apply, map_sum]
  simp [transitionEntry, MvPowerSeries.map_id]

theorem norm_tensorProductLift_id_mem_unitRegion : (fun t => ‖tensorProductLift Kc (RingHom.id Kb) (RingHom.id Kb) (fun _ _ => rfl) t‖) ∈ S.unitRegion := by
  intro a l I
  have key : ‖coeff I (S.taylor ((1 : Matrix (Fin S.F.m) (Fin S.F.m) Kb) a l))‖ ≤ 1 := by
    classical
    rw [Matrix.one_apply]
    split_ifs
    · rw [map_one, coeff_one]; split_ifs <;> simp
    · simp
  refine ⟨?_, ?_⟩
  · show ‖tensorProductLift Kc _ _ _ (tensorTransitionCoeff Kc S.taylor S.mappedMatrix a l I)‖ ≤ 1
    rw [tensorProductLift_tensorTransitionCoeff, transitionEntry_id]; exact key
  · show ‖tensorProductLift Kc _ _ _ (tensorTransitionCoeffSwap Kc S.taylor S.mappedMatrix a l I)‖ ≤ 1
    rw [tensorProductLift_tensorTransitionCoeffSwap, transitionEntry_id]; exact key

theorem tensorTransitionCoeff_zero (a l : Fin S.F.m) : tensorTransitionCoeff Kc S.taylor S.mappedMatrix a l 0 = ∑ c, S.mappedMatrix a c ⊗ₜ[Kc] S.mappedMatrix⁻¹ c l := by
  unfold tensorTransitionCoeff
  simp [coeff_zero_eq_constantCoeff_apply, S.htay0]

theorem tensorTransitionCoeffSwap_zero (a l : Fin S.F.m) : tensorTransitionCoeffSwap Kc S.taylor S.mappedMatrix a l 0 = ∑ c, S.mappedMatrix⁻¹ c l ⊗ₜ[Kc] S.mappedMatrix a c := by
  unfold tensorTransitionCoeffSwap
  simp [coeff_zero_eq_constantCoeff_apply, S.htay0]

theorem matrixDistLe_of_mem_unitRegion {Ω : Type u} [NormedField Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y)
    (hU : (fun t => ‖tensorProductLift Kc ι₁ ι₂ h t‖) ∈ S.unitRegion) : MatrixDistLe (S.mappedMatrix.map ι₁) (S.mappedMatrix.map ι₂) 1 := by
  intro a l
  have h0 := hU a l 0
  simp only [tensorTransitionCoeff_zero, tensorTransitionCoeffSwap_zero, map_sum, tensorProductLift_tmul] at h0
  rw [inv_map_eq_map_inv ι₂ S.mappedMatrix S.isUnit_det_mappedMatrix, inv_map_eq_map_inv ι₁ S.mappedMatrix S.isUnit_det_mappedMatrix, Matrix.mul_apply, Matrix.mul_apply]
  refine ⟨h0.1, ?_⟩
  convert h0.2 using 2
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

end TensorWindowData

theorem exists_isSeparable_primitive_element_of_finset {Kb : Type u} [Field Kb] (Kc : Subfield Kb) (s : Finset Kb)
    (hs : ∀ a ∈ s, IsSeparable Kc a) : ∃ θ : Kb, IsSeparable Kc θ ∧
      (∀ a ∈ s, a ∈ Kc ⊔ Subfield.closure {θ}) ∧ ∀ x ∈ Kc ⊔ Subfield.closure {θ}, IsSeparable Kc x := by
  set L := IntermediateField.adjoin Kc (s : Set Kb)
  haveI : FiniteDimensional Kc L :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hs x hx).isIntegral
  haveI : Algebra.IsSeparable Kc L := (IntermediateField.isSeparable_adjoin_iff_isSeparable Kc Kb).mpr hs
  obtain ⟨α, hα⟩ := Field.exists_primitive_element Kc L
  have hL : IntermediateField.adjoin Kc {(α : Kb)} = L := by
    rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
  have sepL : ∀ x ∈ L, IsSeparable Kc x := fun x hx => by
    have := Algebra.IsSeparable.isSeparable Kc (⟨x, hx⟩ : L)
    unfold IsSeparable at this ⊢
    rwa [IntermediateField.minpoly_eq] at this
  have hr : Set.range (algebraMap Kc Kb) = (Kc : Set Kb) := by
    ext y
    constructor
    · rintro ⟨c, rfl⟩; exact c.2
    · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
  have hK1 : Kc ⊔ Subfield.closure {(α : Kb)} = (IntermediateField.adjoin Kc {(α : Kb)}).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union, hr, Subfield.closure_eq]
  have mem : ∀ x, x ∈ Kc ⊔ Subfield.closure {(α : Kb)} ↔ x ∈ L := by
    intro x
    rw [hK1]
    change x ∈ IntermediateField.adjoin Kc {(α : Kb)} ↔ x ∈ L
    rw [hL]
  refine ⟨α, sepL _ α.2, fun a ha => (mem a).mpr (IntermediateField.subset_adjoin Kc _ ha),
    fun x hx => sepL x ((mem x).mp hx)⟩

end Desingularization.SemistableReduction.AdditivePolynomials.TensorTransitionMatrix
