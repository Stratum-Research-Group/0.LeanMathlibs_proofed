import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SeparablePoint
universe u

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeparableSpecialization

variable (p : ℕ) [Fact p.Prime]

theorem specialization_injective {κ E : Type u} [Field κ] [Field E] [CharP κ p] [IsSepClosed κ] [Algebra κ E]
    (hsep : SeparableHom p (algebraMap κ E)) (s : Finset E) (g : Algebra.adjoin κ (s : Set E))
    (hg : g ≠ 0) : ∃ ψ : Algebra.adjoin κ (s : Set E) →ₐ[κ] κ, ψ g ≠ 0 := by
  classical
  obtain ⟨ψ'⟩ := exists_point_of_separable p hsep (insert ((g : E)⁻¹) s)
  have hle : Algebra.adjoin κ (s : Set E) ≤
      Algebra.adjoin κ ((insert ((g : E)⁻¹) s : Finset E) : Set E) :=
    Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
  refine ⟨ψ'.comp (Subalgebra.inclusion hle), ?_⟩
  have hgE : (g : E) ≠ 0 := fun h => hg (Subtype.ext h)
  let ginv : Algebra.adjoin κ ((insert ((g : E)⁻¹) s : Finset E) : Set E) :=
    ⟨(g : E)⁻¹, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self _ _))⟩
  have h1 : Subalgebra.inclusion hle g * ginv = 1 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_inclusion, Subalgebra.coe_one]
    exact mul_inv_cancel₀ hgE
  intro h0
  have key := congrArg ψ' h1
  rw [map_mul, map_one] at key
  simp only [AlgHom.comp_apply] at h0
  rw [h0, zero_mul] at key
  exact zero_ne_one key

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeparableSpecialization

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame

theorem exists_specialization {p : ℕ} [Fact p.Prime] : Spectrum.{u} p :=
  ⟨fun _ _ _ _ _ _ _ hsep s g hg => SeparableSpecialization.specialization_injective p hsep s g hg,
   fun _ _ _ _ _ φ j u hu hφu => SeparableSpecialization.specialization_separable p φ j u hu hφu,
   fun _ _ _ _ _ φ hφ => SeparableSpecialization.specialization_span_eq p φ hφ⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
