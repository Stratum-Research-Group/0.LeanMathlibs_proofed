import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.PointOfDvr
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions IsLocalRing Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

open Classical in
noncomputable def trivialPoint : SeminormPoint vk K where
  R := ⊤
  v := fun x => if x = 0 then 0 else 1
  junk := fun _ hx => absurd Algebra.mem_top hx
  nonneg := fun x => by split_ifs <;> norm_num
  one := by simp
  mul := fun x _ y _ => by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
  add := fun x _ y _ => by
    by_cases hx : x = 0
    · subst hx; simp
    · simp only [hx, if_false]
      split_ifs <;> norm_num
  triv := Or.inr fun c hc => by
    have h : algebraMap k K c ≠ 0 := (map_ne_zero (algebraMap k K)).2 hc
    simp [h]
  supp := fun x _ => by
    by_cases hx : x = 0
    · simp only [hx, if_true, true_iff]; exact fun h => h.2.1 rfl
    · simp only [hx, if_false, one_ne_zero, false_iff, not_not]; exact ⟨Algebra.mem_top, hx, Algebra.mem_top⟩

open Classical in
theorem trivialPoint_toFun_le_one (x : K) : (trivialPoint : SeminormPoint vk K).v x ≤ 1 := by
  simp only [trivialPoint]; split_ifs <;> norm_num

theorem trivialPoint_support_hasCenter_top : (trivialPoint : SeminormPoint vk K).R = ⊤ ∧ (trivialPoint : SeminormPoint vk K).HasCenter ⊤ :=
  ⟨rfl, hasCenter_of_subset_unitBall (O := Set.univ) rfl (fun x => iff_of_true (trivialPoint_toFun_le_one x) trivial) (Set.subset_univ _)
    fun f _ hu h0 _ => hu ⟨Algebra.mem_top, h0, Algebra.mem_top⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest
