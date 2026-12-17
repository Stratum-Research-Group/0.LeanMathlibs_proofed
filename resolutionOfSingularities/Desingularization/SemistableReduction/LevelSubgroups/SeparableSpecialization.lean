import Desingularization.SemistableReduction.LevelSubgroups.SeparableHomSpecialization
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.SeparableHomSpecialization

variable (p : ℕ) [Fact p.Prime]

theorem exists_algHom_adjoin_ne_zero_of_isSeparableHom {κ E : Type u} [Field κ] [Field E] [CharP κ p] [IsSepClosed κ] [Algebra κ E]
    (hsep : IsSeparableHom p (algebraMap κ E)) (s : Finset E) (g : Algebra.adjoin κ (s : Set E))
    (hg : g ≠ 0) : ∃ ψ : Algebra.adjoin κ (s : Set E) →ₐ[κ] κ, ψ g ≠ 0 := by
  classical
  obtain ⟨ψ'⟩ := nonempty_adjoin_algHom_of_isSeparableHom p hsep (insert ((g : E)⁻¹) s)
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

end Desingularization.SemistableReduction.AnalyticFrames.SeparableHomSpecialization

namespace Desingularization.SemistableReduction.AnalyticFrames

theorem separableSpecialization {p : ℕ} [Fact p.Prime] : SeparableSpecialization.{u} p :=
  ⟨fun _ _ _ _ _ _ _ hsep s g hg => SeparableHomSpecialization.exists_algHom_adjoin_ne_zero_of_isSeparableHom p hsep s g hg,
   fun _ _ _ _ _ φ j u hu hφu => SeparableHomSpecialization.exists_separableClosure_extension_isSeparableHom_of_isPBasis p φ j u hu hφu,
   fun _ _ _ _ _ φ hφ => SeparableHomSpecialization.isSeparableHom_algebraMap_ratFunc_comp p φ hφ⟩

end Desingularization.SemistableReduction.AnalyticFrames
