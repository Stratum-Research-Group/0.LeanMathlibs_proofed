import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationUnionToricAlgClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
namespace BoundedMonomialSums
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_lt_one_iff {x : Ω} : normValuation Ω x < 1 ↔ ‖x‖ < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]; rfl

theorem normValuation_le_one_iff {x : Ω} : normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one]; rfl

theorem norm_le_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ ≤ 1) (h : ‖y - x‖ < 1) : ‖y‖ ≤ 1 := by
  have hm := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel] at hm
  exact hm.trans (max_le h.le hx)

theorem norm_lt_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ < 1) (h : ‖y - x‖ < 1) : ‖y‖ < 1 := by
  have hm := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel] at hm
  exact hm.trans_lt (max_lt h hx)

end BoundedMonomialSums
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedMonomialSums
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem pointExtendsToHenselization_of_chartPointsExtend (hL : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hP : ChartPointsExtendToHenselization k Ω) : PointExtendsToHenselization k Ω (normValuation Ω) := by
  intro K C S h hS π hπ
  have hπn : ∀ f : C.R, ‖π f - f‖ < 1 := fun f => normValuation_lt_one_iff.1 (hπ f)
  have hpt : IsCentredPoint C.R ![] π := by
    refine ⟨fun f => ⟨norm_le_one_of_norm_sub_lt_one (normValuation_le_one_iff.1 (C.valuation_le_one f.2)) (hπn f), fun hf => norm_lt_one_of_norm_sub_lt_one hf (hπn f)⟩,
      fun i => Fin.elim0 i⟩
  obtain ⟨π', ⟨hπ'pt, hcomp⟩, -⟩ := (hP K C S h hS).1 π hpt
  obtain ⟨H⟩ := nonempty_henselizationSubalgebra hL C C.centerSubalgebra_ring.symm
  have hS1 : ∀ f : S, ‖(f : Ω)‖ ≤ 1 := by
    intro f
    have hmem : (f : Ω) ∈ H.S := by rw [H.mem_iff, ← hS]; exact f.2
    exact normValuation_le_one_iff.1 (H.le_one _ hmem)
  have hid : IsCentredPoint S ![] S.val := ⟨fun f => ⟨hS1 f, id⟩, fun i => Fin.elim0 i⟩
  have hclose : ∀ f : C.R, ‖S.val ⟨f, h f.2⟩ - π' ⟨f, h f.2⟩‖ < 1 := by
    intro f
    have heq : π' ⟨f, h f.2⟩ = π f := by rw [← hcomp]; rfl
    rw [heq, norm_sub_rev]; exact hπn f
  have hall := (hP K C S h hS).2.1 π' hπ'pt S.val hid hclose
  refine ⟨π', fun f => normValuation_lt_one_iff.2 ?_, hcomp⟩
  rw [norm_sub_rev]; exact hall f

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
