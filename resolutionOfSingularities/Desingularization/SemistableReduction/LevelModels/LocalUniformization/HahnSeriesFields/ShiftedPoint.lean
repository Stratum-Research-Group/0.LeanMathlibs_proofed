import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonPolynomialEstimates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem coe_normValuation (x : Ω) : ((ValuationAtlases.normValuation Ω x : ℝ≥0) : ℝ) = ‖x‖ := rfl

theorem normValuation_lt_iff {x y : Ω} : ValuationAtlases.normValuation Ω x < ValuationAtlases.normValuation Ω y ↔ ‖x‖ < ‖y‖ := by
  rw [← NNReal.coe_lt_coe, coe_normValuation, coe_normValuation]

theorem normValuation_le_iff {x y : Ω} : ValuationAtlases.normValuation Ω x ≤ ValuationAtlases.normValuation Ω y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← NNReal.coe_le_coe, coe_normValuation, coe_normValuation]

theorem normValuation_lt_one_iff {x : Ω} : ValuationAtlases.normValuation Ω x < 1 ↔ ‖x‖ < 1 := by
  rw [← NNReal.coe_lt_coe, coe_normValuation, NNReal.coe_one]

theorem normValuation_le_one_iff {x : Ω} : ValuationAtlases.normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_normValuation, NNReal.coe_one]

theorem normValuation_eq_one_iff {x : Ω} : ValuationAtlases.normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  rw [← NNReal.coe_inj, coe_normValuation, NNReal.coe_one]

variable {K : IntermediateField k Ω} (C : ValuationChart (ValuationAtlases.normValuation Ω) K)

theorem norm_le_one_of_mem_ring {f : Ω} (hf : f ∈ C.R) : ‖f‖ ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have : f ∈ (C.R : Set Ω) := hf
  rw [hR] at this
  obtain ⟨g, hg, h, -, h1, rfl⟩ := this
  rw [norm_div, (normValuation_eq_one_iff.1 h1), div_one]
  exact normValuation_le_one_iff.1 (hB.2.1 g hg)

theorem mem_field_of_mem_ring {f : Ω} (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have : f ∈ (C.R : Set Ω) := hf
  rw [hR] at this
  obtain ⟨g, hg, h, hh, -, rfl⟩ := this
  have hg' : g ∈ K := (hB.2.2 g).2 ⟨g, hg, 1, B.one_mem, by simp⟩
  have hh' : h ∈ K := (hB.2.2 h).2 ⟨h, hh, 1, B.one_mem, by simp⟩
  exact div_mem hg' hh'

theorem coord_mem_ring (i : C.CoordinateIndex) : C.coord i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem norm_coord_le_one (i : C.CoordinateIndex) : ‖C.coord i‖ ≤ 1 := norm_le_one_of_mem_ring C (coord_mem_ring C i)

noncomputable def shiftedCoord (j : Fin C.c) (b : Ω) (i : C.CoordinateIndex) : Ω :=
  C.coord i + if i = Sum.inr (Sum.inl j) then b else 0

theorem norm_shiftedCoord_sub_coord_le (j : Fin C.c) (b : Ω) (i : C.CoordinateIndex) : ‖shiftedCoord C j b i - C.coord i‖ ≤ ‖b‖ := by
  unfold shiftedCoord
  split_ifs <;> simp

def IsShiftedPoint (j : Fin C.c) (b : Ω) (Q : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)] Ω) : Prop :=
  (∀ i (f : C.R), (f : Ω) = C.coord i → Q f = shiftedCoord C j b i) ∧ ∀ f : C.R, ‖Q f - f‖ < 1

theorem isCentred_val : ValuationCharts.IsCentred (ValuationAtlases.normValuation Ω) C C.R.val := fun f =>
  ⟨normValuation_le_one_iff.2 (norm_le_one_of_mem_ring C f.2), fun h => h⟩

variable [IsAlgClosed Ω]

theorem existsUnique_isShiftedPoint (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)) (j : Fin C.c) {b : Ω} (hb : ‖b‖ < 1) : ∃! Q, IsShiftedPoint C j b Q := by
  obtain ⟨Q, ⟨h1, h2⟩, h3⟩ := hS K C Ω (ValuationAtlases.normValuation Ω) C.R.val (isCentred_val C) (shiftedCoord C j b) fun i f n hf hn => by
    rw [normValuation_lt_iff]
    change ‖shiftedCoord C j b i - (f : Ω)‖ < ‖(n : Ω)‖
    rw [hf, hn]
    rcases i with i | i
    · simpa [shiftedCoord, ValuationChart.logScale] using C.valIndep.1 i
    · simpa [ValuationChart.logScale] using (norm_shiftedCoord_sub_coord_le C j b (Sum.inr i)).trans_lt hb
  exact ⟨Q, ⟨h1, fun f => normValuation_lt_one_iff.1 (h2 f)⟩, fun Q' hQ' =>
    h3 Q' ⟨hQ'.1, fun f => normValuation_lt_one_iff.2 (hQ'.2 f)⟩⟩

noncomputable def shiftedPoint (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)) (j : Fin C.c) (b : Ω) : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)] Ω :=
  if hb : ‖b‖ < 1 then (existsUnique_isShiftedPoint C hS j hb).exists.choose else C.R.val

variable {C} {hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)}

theorem isShiftedPoint_shiftedPoint {j : Fin C.c} {b : Ω} (hb : ‖b‖ < 1) : IsShiftedPoint C j b (shiftedPoint C hS j b) := by
  unfold shiftedPoint
  rw [dif_pos hb]
  exact (existsUnique_isShiftedPoint C hS j hb).exists.choose_spec

theorem eq_shiftedPoint_of_isShiftedPoint {j : Fin C.c} {b : Ω} (hb : ‖b‖ < 1) {Q : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)] Ω} (hQ : IsShiftedPoint C j b Q) :
    Q = shiftedPoint C hS j b :=
  (existsUnique_isShiftedPoint C hS j hb).unique hQ (isShiftedPoint_shiftedPoint hb)

theorem shiftedPoint_zero (j : Fin C.c) : shiftedPoint C hS j 0 = C.R.val := by
  refine (eq_shiftedPoint_of_isShiftedPoint (by simp) ⟨fun i f hf => ?_, fun f => by simp⟩).symm
  simp [shiftedCoord, hf]

theorem shiftedPoint_coord {j : Fin C.c} {b : Ω} (hb : ‖b‖ < 1) (i : C.CoordinateIndex) :
    shiftedPoint C hS j b ⟨C.coord i, coord_mem_ring C i⟩ = shiftedCoord C j b i := (isShiftedPoint_shiftedPoint hb).1 i _ rfl

theorem norm_shiftedPoint_sub_lt_one {j : Fin C.c} {b : Ω} (hb : ‖b‖ < 1) (f : C.R) :
    ‖shiftedPoint C hS j b f - f‖ < 1 := (isShiftedPoint_shiftedPoint hb).2 f

theorem norm_shiftedPoint_le_one {j : Fin C.c} {b : Ω} (hb : ‖b‖ < 1) (f : C.R) : ‖shiftedPoint C hS j b f‖ ≤ 1 := by
  have h := IsUltrametricDist.norm_add_le_max (shiftedPoint C hS j b f - f) (f : Ω)
  rw [sub_add_cancel] at h
  exact h.trans (max_le (norm_shiftedPoint_sub_lt_one hb f).le (norm_le_one_of_mem_ring C f.2))

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
