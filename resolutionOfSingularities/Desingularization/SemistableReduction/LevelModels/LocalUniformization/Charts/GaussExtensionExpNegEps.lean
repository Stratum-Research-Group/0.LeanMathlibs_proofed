import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.LogJacobian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.LogJacobianProductChart
open IntermediateField Matrix
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians

theorem expNegEpsMonotoneInGaussExtension_of_productChartsCofinal {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hD : DualDerivationsExist k Ω w) (hJ : LogJacobianExistsAndMultiplicative k Ω w) (hC : ProductChartsCofinal k Ω w) : ExpNegEpsMonotoneInGaussExtension k Ω w := by
  classical
  intro K a hG hE C C' hP
  have hex : ∃ C'' J, C'.IsRefinedBy C'' ∧ C'.IsLogJacobian C'' J := by
    obtain ⟨J₀, h₀⟩ := exists_isLogJacobian hD C' C'
    exact ⟨C', J₀, ValuationChart.IsRefinedBy.refl C', h₀⟩
  refine le_expNegEps_of_forall_le hex ?_
  intro C'' J₁ hle1 hJ₁
  obtain ⟨B'', hB'', hR''⟩ := C''.exists_isAffineModel_eq_centerSubalgebra
  obtain ⟨C2, C2', hle2, hP2, hDen, hSees⟩ :=
    hC K a hG hE C B'' hB'' (Finset.univ.image C''.x) (by
      intro ψ hψ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hψ
      exact ⟨C''.mem_field_of_mem_ring (C''.x_mem i).1, C''.boundaryCoord_ne_zero i⟩)
  have hle3 : C''.IsRefinedBy C2' := by
    refine ⟨hDen.mono (by rw [hR'']; exact le_centerSubalgebra B'') ?_,
      fun i => (hSees _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).1⟩
    rw [hR'', ← C2'.centerSubalgebra_ring]
    exact centerSubalgebra_mono hDen.1
  obtain ⟨Jz, hJz⟩ := exists_isLogJacobian hD C' C2'
  obtain ⟨J₂, hJ₂⟩ := exists_isLogJacobian hD C'' C2'
  obtain ⟨J, hJC, hwJ⟩ := exists_isLogJacobian_of_isProductChart hD C C2 C' C2' hP hP2 hJz
  have hz := valuation_eq_of_eq_or_eq_neg w (((hJ _ C' C'' hle1).2 J₁ hJ₁).2.2.2 C2' J₂ Jz hJ₂ hJz)
  have hy : w J₂ ≤ 1 := C2'.valuation_le_one ((hJ _ C'' C2' hle3).2 J₂ hJ₂).2.1
  calc C.expNegEps ≤ w J := expNegEps_le_valuation_of_isLogJacobian hle2 hJC
    _ = w Jz := hwJ
    _ = w J₁ * w J₂ := by rw [hz, map_mul]
    _ ≤ w J₁ * 1 := mul_le_mul_of_nonneg_left hy zero_le
    _ = w J₁ := mul_one _

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
