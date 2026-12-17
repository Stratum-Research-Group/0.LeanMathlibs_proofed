import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.CoordinateLineOfEquality
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem adjoinTuple_le_adjoinTuple_append (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    adjoinTuple K₀ T ≤ adjoinTuple K₀ (Fin.append T u) := le_sup_left.trans (adjoinTuple_adjoinTuple K₀ T u).le

theorem mem_adjoinTuple (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (i : Fin j) : T i ∈ adjoinTuple K₀ T :=
  (le_sup_right : adjoin k (Set.range T) ≤ adjoinTuple K₀ T) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

theorem exists_formalFlowConfiguration_append_of_families_axes {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FormalFlowConfiguration K₀ j T N a n) (u₀ : Ω) (FF' : Fin (n + 2) → IsometricFamily (adjoinTuple K₀ (Fin.append T ![u₀])) a)
    (Ax'' : Fin St.m → FormalFlow (adjoinTuple K₀ (Fin.append T ![u₀])))
    (grp : ∀ t, (FF' t).IsGroupLaw) (tori : ∀ i, ∃ t, (FF' t).IsTorus K₀ (Fin.append T ![u₀]) i)
    (isAx : ∀ l, IsFormalFlowFamily (Ax'' l) (Fin.append T ![u₀] (Fin.castAdd 1 (St.var l))) (St.par l)
      (FF' (Fin.castAdd 2 (St.fam l))))
    (var_norm : ∀ l, ‖Fin.append T ![u₀] (Fin.castAdd 1 (St.var l))‖₊ = (Ax'' l).radius)
    (fix_vars : ∀ l, ∀ i ∈ Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0}, ∀ f : adjoinTuple K₀ (Fin.append T ![u₀]),
      (f : Ω) = Fin.append T ![u₀] i → (Ax'' l).τ f = PowerSeries.C f)
    (semi : ∀ t, ∀ i ∈ Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0}, (FF' t).MulByParameterField (Fin.append T ![u₀] i))
    (frozen_tight : ∀ l, St.isPinned l → (Ax'' l).IsTight (Ax'' l).radius) :
    ∃ (St' : FormalFlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (ι : Fin St.m → Fin St'.m),
      St'.family = FF' ∧ (∀ l, St'.Ax (ι l) = Ax'' l ∧ St'.var (ι l) = Fin.castAdd 1 (St.var l) ∧
        (St'.isPinned (ι l) ↔ St.isPinned l)) ∧ St'.V = Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0} :=
  ⟨{ family := FF'
     grp := grp
     tori := tori
     m := St.m
     Ax := Ax''
     var := fun l => Fin.castAdd 1 (St.var l)
     fam := fun l => Fin.castAdd 2 (St.fam l)
     par := St.par
     isAx := isAx
     var_norm := var_norm
     V := Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0}
     var_mem := fun l => Set.mem_union_left _ ⟨St.var l, St.var_mem l, rfl⟩
     toPowerSeries_adjoinedVar := fix_vars
     semi := semi
     isPinned := St.isPinned
     isTight_of_isPinned := frozen_tight }, id, rfl, fun _ => ⟨rfl, rfl, Iff.rfl⟩, rfl⟩

theorem fin_two_eq_zero_or_eq_one : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
