import Desingularization.LogResolution.OrthonormalPBasis.TaylorWindowData
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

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

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor
