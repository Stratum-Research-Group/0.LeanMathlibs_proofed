import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.NewtonMethod
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {Kb : Type u} [NormedField Kb]

theorem sup_closure_eq (Kc : Subfield Kb) (θ : Kb) :
    (Kc ⊔ Subfield.closure {θ} : Subfield Kb) = (IntermediateField.adjoin Kc {θ}).toSubfield := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union]
  congr 1
  have hrange : Set.range (algebraMap Kc Kb) = (Kc : Set Kb) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [hrange, Subfield.closure_eq]

noncomputable abbrev nontriviallyNormedField (Kc : Subfield Kb) (h : ∃ x ∈ Kc, 1 < ‖x‖) : NontriviallyNormedField Kc where
  __ := SubfieldClass.toNormedField Kc
  non_trivial := by obtain ⟨x, hx, h1⟩ := h; exact ⟨⟨x, hx⟩, h1⟩

instance instContinuousSMul (Kc : Subfield Kb) : ContinuousSMul Kc Kb :=
  ⟨(continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩

theorem isClosed_of_finiteDimensional [CompleteSpace Kb] (Kc : Subfield Kb) (hc : IsClosed (Kc : Set Kb))
    (h : ∃ x ∈ Kc, 1 < ‖x‖) (W : Submodule Kc Kb) [FiniteDimensional Kc W] :
    IsClosed (W : Set Kb) := by
  refine @Submodule.closed_of_finiteDimensional Kc Kb (nontriviallyNormedField Kc h) ?_ _ _ _ _ _ _ W ?_
  · letI := nontriviallyNormedField Kc h
    have hi : Isometry (Subtype.val : Kc → Kb) := Isometry.of_dist_eq fun x y => rfl
    rw [completeSpace_iff_isComplete_range hi.isUniformInducing, Subtype.range_coe]
    exact hc.isComplete
  · assumption

theorem isClosed_adjoin [CompleteSpace Kb] (Kc : Subfield Kb) (hc : IsClosed (Kc : Set Kb))
    (h : ∃ x ∈ Kc, 1 < ‖x‖) {θ : Kb} (hθ : IsIntegral Kc θ) :
    IsClosed (((Kc ⊔ Subfield.closure {θ} : Subfield Kb)) : Set Kb) := by
  rw [sup_closure_eq]
  haveI : FiniteDimensional Kc (IntermediateField.adjoin Kc {θ}) :=
    IntermediateField.adjoin.finiteDimensional hθ
  haveI : FiniteDimensional Kc (IntermediateField.adjoin Kc {θ}).toSubalgebra.toSubmodule := this
  exact isClosed_of_finiteDimensional Kc hc h (IntermediateField.adjoin Kc {θ}).toSubalgebra.toSubmodule

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
