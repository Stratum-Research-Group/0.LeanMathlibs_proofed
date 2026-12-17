import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.LogJacobian
import Desingularization.SemistableReduction.ChartsOfValuations.LogJacobianProductChart
open IntermediateField Matrix
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.LogJacobian

theorem expNegEpsLEOfProductChart_of_productChartsCofinal {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (_hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hD : DualDerivationsExistUnique k Ω w) (hJ : LogJacobianExistsUniqueMul k Ω w) (hC : ProductChartsCofinal k Ω w) : ExpNegEpsLEOfProductChart k Ω w := by
  classical
  intro K a hG hE C C' hP
  have hne' : ∃ C'' J, C'.IsDominatedBy C'' ∧ C'.IsLogJacobian C'' J := by
    obtain ⟨J₀, h₀⟩ := exists_isLogJacobian hD C' C'
    exact ⟨C', J₀, MonomialChart.IsDominatedBy.refl C', h₀⟩
  refine le_infLogJacobianValuation hne' ?_
  intro C'' J₁ hle1 hJ₁
  obtain ⟨B'', hB'', hR''⟩ := C''.exists_isAffineModel_localRing_eq
  obtain ⟨C2, C2', hle2, hP2, hDen, hSees⟩ := hC K a hG hE C B'' hB'' (Finset.univ.image C''.x) (by
    intro ψ hψ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hψ
    exact ⟨C''.mem_field_of_mem_localRing (C''.x_mem i).1, C''.monomialCoordinates_ne_zero i⟩)
  have hle3 : C''.IsDominatedBy C2' := by
    refine ⟨hDen.mono (by rw [hR'']; exact le_localizationAtCenterSubalgebra B'') ?_,
      fun i => (hSees _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).1⟩
    rw [hR'', ← C2'.localizationAtCenterSubalgebra_localRing]
    exact localizationAtCenterSubalgebra_mono hDen.1
  obtain ⟨Jz, hJz⟩ := exists_isLogJacobian hD C' C2'
  obtain ⟨J₂, hJ₂⟩ := exists_isLogJacobian hD C'' C2'
  obtain ⟨J, hJC, hwJ⟩ := exists_isLogJacobian_valuation_eq_of_isProductChart hD C C2 C' C2' hP hP2 hJz
  have hz := valuation_eq_of_eq_or_eq_neg w (((hJ _ C' C'' hle1).2 J₁ hJ₁).2.2.2 C2' J₂ Jz hJ₂ hJz)
  have hy : w J₂ ≤ 1 := C2'.valuation_le_one ((hJ _ C'' C2' hle3).2 J₂ hJ₂).2.1
  calc C.infLogJacobianValuation ≤ w J := infLogJacobianValuation_le hle2 hJC
    _ = w Jz := hwJ
    _ = w J₁ * w J₂ := by rw [hz, map_mul]
    _ ≤ w J₁ * 1 := mul_le_mul_of_nonneg_left hy zero_le
    _ = w J₁ := mul_one _

end Desingularization.SemistableReduction.Charts
