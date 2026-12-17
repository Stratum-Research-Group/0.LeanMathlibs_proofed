import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.MonomialPrincipalGenerator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PrincipalMonomialIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem span_image_mul_right (O : Subalgebra vk.integer K) (X : Set K) (q : K) :
    Submodule.span O ((fun g => g * q) '' X) = Submodule.span O X * Submodule.span O {q} := by
  rw [← span_setOfMul_eq_mul]
  congr 1
  ext f
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, q, rfl, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact ⟨a, ha, rfl⟩

theorem span_image_submoduleSpan_comap (h : K →ₐ[k] K') (O : Subalgebra vk.integer K') (X : Set K) :
    Submodule.span O (h '' (Submodule.span (O.comap (h.restrictScalars vk.integer)) X : Set K)) = Submodule.span O (h '' X) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (Submodule.subset_span)))
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_span_image h O hx

theorem span_image_eq_of_span_comap_eq (h : K →ₐ[k] K') (O : Subalgebra vk.integer K') {X Y : Set K}
    (e : Submodule.span (O.comap (h.restrictScalars vk.integer)) X = Submodule.span (O.comap (h.restrictScalars vk.integer)) Y) :
    Submodule.span O (h '' X) = Submodule.span O (h '' Y) := by
  rw [← span_image_submoduleSpan_comap h O X, e, span_image_submoduleSpan_comap]
end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem span_eq_of_integralClosure_eq (hL : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {R O : Subalgebra vk.integer K}
    {I I' : Set K} (hR : span R I = I) (hR' : span R I' = I') (e : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I') (hO : IsValuationSubalgebra O)
    (hRO : R ≤ O) : Submodule.span O I = Submodule.span O I' := by
  have key : ∀ {X Y : Set K}, span R X = X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R X = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R Y →
      Submodule.span O X ≤ Submodule.span O Y := by
    intro X Y hX eXY
    rw [Submodule.span_le]
    intro x hx
    have h1 : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R X := (hL.icl.span (R := R) (I := X)).2.2.1 (by rw [hX]; exact hx)
    rw [eXY] at h1
    exact (hL.icl.val.1 h1) O hO hRO
  exact le_antisymm (key hR e) (key hR' e.symm)
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PrincipalMonomialIdeals
