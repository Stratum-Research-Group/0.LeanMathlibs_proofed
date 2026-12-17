import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MaxMonomialNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.UnitBallMonomials

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def boundaryParameter (C : ValuationChart w K) : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩

def otherParameter (C : ValuationChart w K) : Fin C.c → C.R := fun j => ⟨C.y j, (C.y_mem j).1⟩

theorem valuation_le_one (C : ValuationChart w K) (f : C.R) : w (f : Ω) ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf : (f : Ω) ∈ localizationAtCenter w B := by rw [← hR]; exact f.2
  obtain ⟨g, hg, h, -, h1, e⟩ := hf
  rw [e, map_div₀, h1, div_one]
  exact hB.2.1 g hg

theorem boundaryCoord_ne_zero (C : ValuationChart w K) (i : Fin C.r) : C.x i ≠ 0 := C.valIndep.1 i

theorem isInUnitBall_val (C : ValuationChart w K) : IsInUnitBall w C.R C.x C.R.val := by
  refine ⟨fun f => by simp, fun i f _ => ?_⟩
  simp only [Subalgebra.coe_val, sub_self, map_zero]
  exact (Valuation.pos_iff w).2 (boundaryCoord_ne_zero C i)

theorem exists_isInUnitBall_point_with_otherParameter [IsAlgClosed Ω] (hP : ExistsUniquePointWithCoordinates k Ω w) (C : ValuationChart w K) (y' : Fin C.c → Ω) (hv : ∀ j, w (y' j) < 1) :
    ∃ Q : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] Ω, IsInUnitBall w C.R C.x Q ∧ (∀ i, Q (boundaryParameter C i) = C.x i) ∧
      (∀ j, Q (otherParameter C j) = y' j) ∧ ∀ l, Q ⟨C.W l, C.W_mem l⟩ = C.W l := by
  set T : C.CoordinateIndex → Ω := Sum.elim C.x (Sum.elim y' C.W)
  have hcent : IsCentred w C C.R.val := fun f => ⟨valuation_le_one C f, id⟩
  obtain ⟨Q, ⟨hQt, hQ⟩, -⟩ := hP K C Ω w C.R.val hcent T (by
    intro i f n hf hn
    rcases i with i | j | l
    · have e1 : T (Sum.inl i) - C.R.val f = 0 := by simp [T, hf, ValuationChart.coord]
      have e2 : (C.R.val n : Ω) = C.x i := by simpa [ValuationChart.logScale] using hn
      rw [e1, map_zero, e2]; exact (Valuation.pos_iff w).2 (boundaryCoord_ne_zero C i)
    · have e2 : (C.R.val n : Ω) = 1 := by simpa [ValuationChart.logScale] using hn
      have e1 : T (Sum.inr (Sum.inl j)) - C.R.val f = y' j - C.y j := by simp [T, hf, ValuationChart.coord]
      rw [e1, e2, map_one]
      exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (hv j) (C.y_mem j).2)
    · have e1 : T (Sum.inr (Sum.inr l)) - C.R.val f = 0 := by simp [T, hf, ValuationChart.coord]
      have e2 : (C.R.val n : Ω) = 1 := by simpa [ValuationChart.logScale] using hn
      rw [e1, e2, map_zero, map_one]; exact zero_lt_one)
  refine ⟨Q, ⟨fun f => by simpa using hQ f, fun i f hf => ?_⟩, fun i => hQt (Sum.inl i) _ rfl,
    fun j => hQt (Sum.inr (Sum.inl j)) _ rfl, fun l => hQt (Sum.inr (Sum.inr l)) _ rfl⟩
  rw [hQt (Sum.inl i) f hf]
  simp only [T, Sum.elim_inl, hf, sub_self, map_zero]
  exact (Valuation.pos_iff w).2 (boundaryCoord_ne_zero C i)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.UnitBallMonomials
