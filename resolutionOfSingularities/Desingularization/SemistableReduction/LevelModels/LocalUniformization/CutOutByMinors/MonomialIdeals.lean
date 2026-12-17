import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.IdealBoundsOnModels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem isMonomialIdeal_of_monomialSubmodule {π J : IdealSheaf vk K} {R : Subalgebra vk.integer K} {N : Submodule R K} (m : IsMonomialSubmodule π R N) (e : J R = N) :
    IsMonomialIdeal π J R := by
  obtain ⟨T, hT, rfl⟩ := m
  have sT : T ⊆ J R ∩ monomials π R := fun x hx => ⟨e ▸ subset_span hx, hT hx⟩
  unfold IsMonomialIdeal Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  refine le_antisymm ?_ ?_
  · intro x hx; rw [e] at hx; exact span_mono sT hx
  · intro x hx
    have : Submodule.span R (J R ∩ monomials π R) ≤ Submodule.span R T := span_le.2 fun y hy => by
      have := hy.1; rw [e] at this; exact this
    rw [e]; exact this hx

theorem monomialSubmodule_span_of_isMonomialIdeal {π J : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h : IsMonomialIdeal π J R) :
    IsMonomialSubmodule π R (Submodule.span R (J R)) ∧ J R = (Submodule.span R (J R) : Set K) := by
  have e : J R = (Submodule.span R (J R ∩ monomials π R) : Set K) := h
  have e2 : Submodule.span R (J R) = Submodule.span R (J R ∩ monomials π R) := by rw [e, span_span]; rw [← e]
  exact ⟨⟨_, Set.inter_subset_right, e2⟩, by rw [e2]; exact e⟩

theorem mul_apply_eq_span_mul (I J : IdealSheaf vk K) (R : Subalgebra vk.integer K) :
    idealMul I J R = (Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) := by
  unfold idealMul Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [span_mul_span]
  congr 2
  ext f
  exact ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b, hb, e.symm⟩, fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b, hb, e.symm⟩⟩

theorem add_apply_eq_span_sup (I J : IdealSheaf vk K) (R : Subalgebra vk.integer K) :
    idealAdd I J R = (Submodule.span R (I R) ⊔ Submodule.span R (J R) : Submodule R K) := by
  unfold idealAdd Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [span_union]

theorem isMonomialIdeal_mul_add_pow {π I J : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hπ : π R ⊆ R) (hI : IsMonomialIdeal π I R)
    (hJ : IsMonomialIdeal π J R) : IsMonomialIdeal π (idealMul I J) R ∧ IsMonomialIdeal π (idealAdd I J) R ∧ ∀ n, IsMonomialIdeal π (idealPow I n) R := by
  have a := (monomialSubmodule_span_of_isMonomialIdeal hI).1
  have b := (monomialSubmodule_span_of_isMonomialIdeal hJ).1
  have one : IsMonomialSubmodule π R 1 := ⟨{1}, Set.singleton_subset_iff.2 ⟨one_mem R, one_ne_zero,
    fun x hx => ⟨hπ hx, 1, by rw [pow_one, span_one]; exact hπ hx⟩⟩, Submodule.one_eq_span⟩
  refine ⟨isMonomialIdeal_of_monomialSubmodule (a.mul b) (mul_apply_eq_span_mul I J R), isMonomialIdeal_of_monomialSubmodule (a.sup b) (add_apply_eq_span_sup I J R), fun n => ?_⟩
  have := a.pow_mul one n
  rw [mul_one] at this
  exact isMonomialIdeal_of_monomialSubmodule this rfl

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties
