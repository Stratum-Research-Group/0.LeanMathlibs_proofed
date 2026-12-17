import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.ClopenNeighborhood
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound

variable {p : ℕ} [hp : Fact p.Prime]

namespace TaylorExpansionData
variable {E Kb : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
  [IsUltrametricDist Kb] {Kc : Subfield Kb} {n : ℕ} (S : TaylorExpansionData p E Kb Kc n)

theorem seminorm_eq_norm (a l : Fin S.F.m) :
    IsNonsingular S.taylorCoeff (RingHom.id Kb) (RingHom.id Kb) S.maxTerm a l = S.taylorCoeff ((1 : Matrix (Fin S.F.m) (Fin S.F.m) Kb) a l) := by
  rw [← Matrix.mul_nonsing_inv S.maxTerm S.isUnit_det, Matrix.mul_apply, map_sum]
  simp [IsNonsingular, MvPowerSeries.map_id]

theorem diagonal_mem : (fun t => ‖leftPairing Kc (RingHom.id Kb) (RingHom.id Kb) (fun _ _ => rfl) t‖) ∈ S.neighborhood := by
  intro a l I
  have key : ‖coeff I (S.taylorCoeff ((1 : Matrix (Fin S.F.m) (Fin S.F.m) Kb) a l))‖ ≤ 1 := by
    classical
    rw [Matrix.one_apply]
    split_ifs
    · rw [map_one, coeff_one]; split_ifs <;> simp
    · simp
  refine ⟨?_, ?_⟩
  · show ‖leftPairing Kc _ _ _ (numTerms Kc S.taylorCoeff S.maxTerm a l I)‖ ≤ 1
    rw [pairing_apply_norm, seminorm_eq_norm]; exact key
  · show ‖leftPairing Kc _ _ _ (numTermsBelow Kc S.taylorCoeff S.maxTerm a l I)‖ ≤ 1
    rw [pairing_apply_norm_symm, seminorm_eq_norm]; exact key

theorem norm_apply_zero (a l : Fin S.F.m) : numTerms Kc S.taylorCoeff S.maxTerm a l 0 = ∑ c, S.maxTerm a c ⊗ₜ[Kc] S.maxTerm⁻¹ c l := by
  unfold numTerms
  simp [coeff_zero_eq_constantCoeff_apply, S.htay0]

theorem norm_apply_zero_symm (a l : Fin S.F.m) : numTermsBelow Kc S.taylorCoeff S.maxTerm a l 0 = ∑ c, S.maxTerm⁻¹ c l ⊗ₜ[Kc] S.maxTerm a c := by
  unfold numTermsBelow
  simp [coeff_zero_eq_constantCoeff_apply, S.htay0]

theorem mem_window_of_mem {Ω : Type u} [NormedField Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y)
    (hU : (fun t => ‖leftPairing Kc ι₁ ι₂ h t‖) ∈ S.neighborhood) : LiesWithin (S.maxTerm.map ι₁) (S.maxTerm.map ι₂) 1 := by
  intro a l
  have h0 := hU a l 0
  simp only [norm_apply_zero, norm_apply_zero_symm, map_sum, pairing_tmul] at h0
  rw [map_inv_matrix ι₂ S.maxTerm S.isUnit_det, map_inv_matrix ι₁ S.maxTerm S.isUnit_det, Matrix.mul_apply, Matrix.mul_apply]
  refine ⟨h0.1, ?_⟩
  convert h0.2 using 2
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

end TaylorExpansionData

theorem exists_primitive {Kb : Type u} [Field Kb] (Kc : Subfield Kb) (s : Finset Kb)
    (hs : ∀ a ∈ s, IsSeparable Kc a) : ∃ θ : Kb, IsSeparable Kc θ ∧
      (∀ a ∈ s, a ∈ Kc ⊔ Subfield.closure {θ}) ∧ ∀ x ∈ Kc ⊔ Subfield.closure {θ}, IsSeparable Kc x := by
  set L := IntermediateField.adjoin Kc (s : Set Kb)
  haveI : FiniteDimensional Kc L :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hs x hx).isIntegral
  haveI : Algebra.IsSeparable Kc L :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable Kc Kb).mpr hs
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
  have hK1 : Kc ⊔ Subfield.closure {(α : Kb)} =
      (IntermediateField.adjoin Kc {(α : Kb)}).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union, hr, Subfield.closure_eq]
  have mem : ∀ x, x ∈ Kc ⊔ Subfield.closure {(α : Kb)} ↔ x ∈ L := by
    intro x
    rw [hK1]
    change x ∈ IntermediateField.adjoin Kc {(α : Kb)} ↔ x ∈ L
    rw [hL]
  exact ⟨α, sepL _ α.2, fun a ha => (mem a).mpr (IntermediateField.subset_adjoin Kc _ ha),
    fun x hx => sepL x ((mem x).mp hx)⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound
