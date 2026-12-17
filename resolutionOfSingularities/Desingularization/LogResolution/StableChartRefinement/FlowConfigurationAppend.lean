import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.FlowTransportAlongEq
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem adjoinTuple_le_adjoinTuple_append (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    adjoinTuple K₀ T ≤ adjoinTuple K₀ (Fin.append T u) :=
  le_trans le_sup_left (adjoinTuple_adjoinTuple_eq_append K₀ T u).le

theorem apply_mem_adjoinTuple (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (i : Fin j) : T i ∈ adjoinTuple K₀ T := by
  have h : adjoin k (Set.range T) ≤ adjoinTuple K₀ T := le_sup_right
  exact h (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

theorem exists_flowConfiguration_append_of_axes {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) (u₀ : Ω) (FF' : Fin (n + 2) → AutomorphismFamily κg (adjoinTuple K₀ (Fin.append T ![u₀])) a)
    (Ax'' : Fin St.m → FormalFlow (adjoinTuple K₀ (Fin.append T ![u₀])))
    (grp : ∀ t, (FF' t).HasGroupLaw) (tori : ∀ i, ∃ t, (FF' t).IsTorusAction K₀ (Fin.append T ![u₀]) i)
    (isAx : ∀ l, IsFlowFamily (Ax'' l) (Fin.append T ![u₀] (Fin.castAdd 1 (St.var l))) (St.par l)
      (FF' (Fin.castAdd 2 (St.fam l))))
    (var_norm : ∀ l, ‖Fin.append T ![u₀] (Fin.castAdd 1 (St.var l))‖₊ = (Ax'' l).radius)
    (fix_vars : ∀ l, ∀ i ∈ Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0}, ∀ f : adjoinTuple K₀ (Fin.append T ![u₀]),
      (f : Ω) = Fin.append T ![u₀] i → (Ax'' l).τ f = PowerSeries.C f)
    (semi : ∀ t, ∀ i ∈ Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0}, (FF' t).IsSemiInvariant (Fin.append T ![u₀] i))
    (frozen_tight : ∀ l, St.rigid l → (Ax'' l).IsTightAt (Ax'' l).radius) (axG : ∀ l, (Ax'' l).IsAffineOver κg) :
    ∃ (St' : FlowConfiguration κg K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (ι : Fin St.m → Fin St'.m),
      St'.family = FF' ∧ (∀ l, St'.Ax (ι l) = Ax'' l ∧ St'.var (ι l) = Fin.castAdd 1 (St.var l) ∧
        (St'.rigid (ι l) ↔ St.rigid l)) ∧ St'.V = Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0} :=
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
     expansion_adjoinedVar_eq_C := fix_vars
     semi := semi
     rigid := St.rigid
     isTightAt_of_rigid := frozen_tight
     axG := axG }, id, rfl, fun _ => ⟨rfl, rfl, Iff.rfl⟩, rfl⟩

theorem fin_two_eq_zero_or_one : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
