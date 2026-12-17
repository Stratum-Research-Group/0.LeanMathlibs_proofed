import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

section
variable {kF : Type u} [Field kF] {D : ValuedFieldWithResidue kF}

theorem ValuedFieldWithResidue.isValue_zero (D : ValuedFieldWithResidue kF) : D.IsValue 0 := ⟨1, by simp⟩

theorem ValuedFieldWithResidue.ValueSection.toFun_zero (s : D.ValueSection) : s.s 0 = 1 := by
  have h1 := s.s_add 0 0 D.isValue_zero D.isValue_zero
  have h2 := s.s_val 0 D.isValue_zero
  have h3 : s.s 0 ≠ 0 := by
    intro h
    rw [h, map_zero, NNReal.coe_zero, neg_zero, Real.exp_zero] at h2
    exact zero_ne_one h2
  rw [add_zero] at h1
  exact mul_left_cancel₀ h3 (show s.s 0 * s.s 0 = s.s 0 * 1 by rw [mul_one]; exact h1.symm)

end

theorem isometryOfLeadingTermsMatch_of_zeroAndOneEqSingle (h01 : ZeroAndOneEqSingle.{u}) : IsometryOfLeadingTermsMatch.{u} := by
  intro kF κ _ _ D s ι j hj
  have h0 : (0 : RealHahnSeriesField κ) = zeroSeries := (h01 κ).1
  refine ⟨fun x => ?_, fun u => ?_⟩
  · rcases hj x with ⟨hx, hy⟩ | ⟨hy, hv, -⟩
    · rw [hy, hx, norm_zero, map_zero, NNReal.coe_zero]
    · rw [RealHahnSeriesField.norm_def, if_neg hy, hv]
  · rcases hj (u : D.F) with ⟨hx, hy⟩ | ⟨hy, hv, u', hu', hl⟩
    · have hu : u = 0 := Subtype.ext hx
      rw [hy, hu, map_zero, map_zero, h0]
      rfl
    · rcases (show D.v (u : D.F) ≤ 1 from u.2).lt_or_eq with hlt | heq
      · have hpos : 0 < (j (u : D.F)).order := by
          have h1 : Real.exp (-(j (u : D.F)).order) < 1 := by
            rw [← hv]
            exact_mod_cast hlt
          rw [Real.exp_lt_one_iff] at h1
          linarith
        rw [(D.ρ_ker u).2 hlt, map_zero]
        exact RealHahnSeriesField.coeff_eq_zero_of_lt_order hpos
      · have hord : (j (u : D.F)).order = 0 := by
          rw [heq, NNReal.coe_one] at hv
          have h1 := (Real.exp_eq_one_iff _).1 hv.symm
          linarith
        rw [hord, s.toFun_zero, mul_one] at hu'
        have h2 : u' = u := Subtype.ext hu'
        rw [← h2, hl, h2]
        change _ = (j (u : D.F)).coeff (j (u : D.F)).order
        rw [hord]

theorem coefficientFieldDiagMatched : CoefficientFieldDiagMatched.{u} := by
  intro kF κ _ _ D s ι G A c₀ hιA c
  have hC : RealHahnSeriesField.C (ι c) ∈ restrictedSeries G A := fun γ => by
    by_cases hγ : γ = 0
    · subst hγ; rw [RealHahnSeriesField.coeff_C_zero]; exact ⟨hιA c, fun _ => G.zero_mem⟩
    · rw [RealHahnSeriesField.coeff_C_of_ne hγ]; exact ⟨A.zero_mem, fun h => absurd rfl h⟩
  refine ⟨?_, hC⟩
  by_cases hc : c = 0
  · subst hc; exact Or.inl ⟨map_zero _, by rw [map_zero, map_zero]⟩
  have hι : ι c ≠ 0 := (map_ne_zero ι).2 hc
  have hne : RealHahnSeriesField.C (ι c) ≠ 0 := (map_ne_zero RealHahnSeriesField.C).2 hι
  have hord : (RealHahnSeriesField.C (ι c)).order = 0 := order_single hι
  have hv : D.v (c₀.cf c) = 1 := le_antisymm (c₀.le c) (not_lt.1 fun h => hc ((c₀.sec c).symm.trans ((D.ρ_ker ⟨c₀.cf c, c₀.le c⟩).2 h)))
  refine Or.inr ⟨hne, ?_, ⟨c₀.cf c, c₀.le c⟩, ?_, ?_⟩
  · rw [hord, neg_zero, Real.exp_zero, hv, NNReal.coe_one]
  · rw [hord, s.toFun_zero, mul_one]
  · rw [c₀.sec c]
    change _ = (RealHahnSeriesField.C (ι c)).coeff (RealHahnSeriesField.C (ι c)).order
    rw [hord, RealHahnSeriesField.coeff_C_zero]

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
