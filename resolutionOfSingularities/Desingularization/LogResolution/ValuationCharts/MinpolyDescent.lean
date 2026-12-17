import Desingularization.LogResolution.ValuationCharts.NewtonIteration
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Mathlib.FieldTheory.Relrank
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.MinimalPolynomialDescent
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem le_one_of_sub_lt_one {x y : Ω} (hx : w x ≤ 1) (h : w (y - x) < 1) : w y ≤ 1 := by
  have := Valuation.map_add w (y - x) x
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.le hx)

theorem algebraicIndependentResidues_of_sub_lt_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {s : ℕ}
    {W W1 : Fin s → Ω} (hW : ∀ l, w (W l) ≤ 1) (hc : ∀ l, w (W1 l - W l) < 1)
    (h : Desingularization.AlgebraicIndependentResidues k w W) : Desingularization.AlgebraicIndependentResidues k w W1 := by
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_surjective_residue_algHom hw
  let V : Fin s → valuationSubalgebra hw := fun l => ⟨W l, hW l⟩
  let V1 : Fin s → valuationSubalgebra hw := fun l => ⟨W1 l, le_one_of_sub_lt_one (hW l) (hc l)⟩
  have hρV : (fun l => ρ (V1 l)) = fun l => ρ (V l) := by
    funext l; rw [← sub_eq_zero, ← map_sub, hρ]; exact hc l
  have e1 := algebraicIndependentResidues_iff hw ρ hρ V
  have e2 := algebraicIndependentResidues_iff hw ρ hρ V1
  exact e2.2 (hρV ▸ e1.1 h)

end Desingularization.LogResolution.LocalUniformizationCharts.MinimalPolynomialDescent
