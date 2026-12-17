import Desingularization.SemistableReduction.WeightedGaussCompletion.MatrixDistance
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames IntermediateField

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.SubfieldImageRadius

variable {Kb : Type u} [NormedField Kb] (Kc : Subfield Kb)

theorem adjoin_toSubfield_eq_sup_closure (S : Set Kb) :
    (adjoin Kc S).toSubfield = Kc ⊔ Subfield.closure S := by
  rw [adjoin_toSubfield, Subfield.closure_union]
  congr 1
  have h : Set.range (algebraMap Kc Kb) = (Kc : Set Kb) := Subtype.range_coe
  rw [h, Subfield.closure_eq]

theorem isClosed_of_finiteDimensional [CompleteSpace Kb] (hcl : IsClosed (Kc : Set Kb))
    (hnt : ∃ x ∈ Kc, x ≠ 0 ∧ ‖x‖ ≠ 1) (I : IntermediateField Kc Kb) [FiniteDimensional Kc I] :
    IsClosed (I : Set Kb) := by
  obtain ⟨x, hx, hx0, hx1⟩ := hnt
  letI : NontriviallyNormedField Kc :=
    NontriviallyNormedField.ofNormNeOne ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h), hx1⟩
  haveI : CompleteSpace Kc := hcl.completeSpace_coe
  letI : NormedSpace Kc Kb :=
    { (inferInstance : Module Kc Kb) with
      norm_smul_le := fun c y => by show ‖(c : Kb) * y‖ ≤ ‖c‖ * ‖y‖; rw [norm_mul]; rfl }
  haveI : FiniteDimensional Kc I.toSubalgebra.toSubmodule := ‹FiniteDimensional Kc I›
  exact Submodule.closed_of_finiteDimensional I.toSubalgebra.toSubmodule

theorem isSeparable_of_mem (I : IntermediateField Kc Kb) [Algebra.IsSeparable Kc I] {x : Kb} (hx : x ∈ I) :
    IsSeparable Kc x := by
  have h := Algebra.IsSeparable.isSeparable Kc (⟨x, hx⟩ : I)
  unfold IsSeparable at h ⊢
  rwa [← minpoly.algHom_eq I.val I.val.toRingHom.injective (⟨x, hx⟩ : I)] at h

theorem isSeparable_of_isSeparable_over_adjoin {θ₀ θ₁ : Kb} (h0 : IsSeparable Kc θ₀)
    (h1 : IsSeparable (adjoin Kc {θ₀}).toSubfield θ₁) : IsSeparable Kc θ₁ := by
  haveI : Algebra.IsSeparable Kc (adjoin Kc {θ₀}) :=
    (isSeparable_adjoin_simple_iff_isSeparable Kc Kb).2 h0
  have h1' : IsSeparable (adjoin Kc {θ₀}) θ₁ := h1
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable Kc h1'

theorem exists_isSeparable_adjoin_eq_adjoin_pair {θ₀ θ₁ : Kb} (h0 : IsSeparable Kc θ₀) (h1 : IsSeparable Kc θ₁) :
    ∃ θ₂ : Kb, IsSeparable Kc θ₂ ∧ adjoin Kc {θ₂} = adjoin Kc {θ₀, θ₁} := by
  haveI : Algebra.IsSeparable Kc (adjoin Kc {θ₀, θ₁}) :=
    isSeparable_adjoin_pair_of_isSeparable Kc Kb h0 h1
  haveI : FiniteDimensional Kc (adjoin Kc {θ₀, θ₁}) := by
    refine finiteDimensional_adjoin fun y hy => ?_
    rcases hy with rfl | hy
    · exact h0.isIntegral
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact h1.isIntegral
  obtain ⟨α, hα⟩ := Field.exists_primitive_element Kc (adjoin Kc {θ₀, θ₁})
  have e : adjoin Kc {(α : Kb)} = adjoin Kc {θ₀, θ₁} := by
    simpa only [lift_adjoin_simple, lift_top] using congr_arg lift hα
  exact ⟨α, isSeparable_of_mem Kc (adjoin Kc {θ₀, θ₁}) α.2, e⟩

end Desingularization.SemistableReduction.AdditivePolynomials.SubfieldImageRadius
