import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.RealHahnSeriesOrder
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
theorem IsMixedCharHahnEmbedding.exists_residue_lift {kk : Type u} [Field kk] {g : RankOneBase kk} {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ]
    [Algebra g.Eb (OfResidueField κ)] (h : IsMixedCharHahnEmbedding g (TeichmullerSeries.Parameters.p κ) (TeichmullerSeries.Parameters.e κ) κ) : CompatibleResidueGround kk g.Eb κ where
  reslift a := by
    obtain ⟨x, rfl⟩ := g.ρ_surj a
    refine ⟨x, ?_, h.res x⟩
    rw [h.compat]
    exact_mod_cast x.2
  coef c γ := by
    obtain ⟨a, ha⟩ := h.coef c γ
    exact ⟨a, ha.symm⟩
end Desingularization.SemistableReduction.LevelIdeals
namespace Desingularization.SemistableReduction.MixedCharHahnFields
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord

section
variable {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ]

theorem hahnField_ord_one : (1 : OfResidueField κ).order = 0 := by
  exact TeichmullerSeries.order_one

theorem hahnField_ord_pow {x : OfResidueField κ} (hx : x ≠ 0) (n : ℕ) : (x ^ n).order = n * x.order := by
  induction n with
  | zero => simp [hahnField_ord_one]
  | succ n ih =>
    rw [pow_succ, TeichmullerSeries.order_mul (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem hahnField_ord_inv {x : OfResidueField κ} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have := TeichmullerSeries.order_mul (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, hahnField_ord_one] at this
  linarith

theorem hahnField_ord_zpow {x : OfResidueField κ} (hx : x ≠ 0) (n : ℤ) : (x ^ n).order = n * x.order := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hahnField_ord_pow hx]
    push_cast
    ring
  · rw [zpow_neg, zpow_natCast, hahnField_ord_inv (pow_ne_zero _ hx), hahnField_ord_pow hx]
    push_cast
    ring

theorem hahnField_ord_of_norm_eq_exp {x : OfResidueField κ} (hx : x ≠ 0) {r : ℝ} (h : ‖x‖ = Real.exp (-r)) : x.order = r := by
  rw [TeichmullerSeries.norm_eq_exp_neg_order hx] at h
  have := Real.exp_injective h
  linarith

end

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.IsMixedCharHahnEmbedding.forall_rat_exists_order_eq {kk : Type u} [Field kk] {g : RankOneBase kk} {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ]
    [Algebra g.Eb (OfResidueField κ)] (h : IsMixedCharHahnEmbedding g (TeichmullerSeries.Parameters.p κ) (TeichmullerSeries.Parameters.e κ) κ) : ExponentsInValueGroup g.Eb κ where
  supp c γ hc := by
    obtain ⟨q, rfl⟩ := h.supp c γ hc
    have : IsAlgClosed g.Eb := g.ground.1
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (g.π ^ q.num) q.pos
    have hπ : g.π ≠ 0 := g.π_ne
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_pow q.den_nz] at hd
      exact zpow_ne_zero _ hπ hd.symm
    refine ⟨d, hd0, ?_⟩
    have inj := (algebraMap g.Eb (OfResidueField κ)).injective
    have hx : algebraMap g.Eb (OfResidueField κ) d ≠ 0 := (map_ne_zero_iff _ inj).2 hd0
    have hy : algebraMap g.Eb (OfResidueField κ) g.π ≠ 0 := (map_ne_zero_iff _ inj).2 hπ
    have hy1 : (algebraMap g.Eb (OfResidueField κ) g.π).order = 1 :=
      Desingularization.SemistableReduction.MixedCharHahnFields.hahnField_ord_of_norm_eq_exp hy (by rw [h.compat, g.nrm])
    have e := congrArg (fun z => (algebraMap g.Eb (OfResidueField κ) z).order) hd
    simp only [map_pow, map_zpow₀] at e
    rw [Desingularization.SemistableReduction.MixedCharHahnFields.hahnField_ord_pow hx, Desingularization.SemistableReduction.MixedCharHahnFields.hahnField_ord_zpow hy, hy1, mul_one] at e
    have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [Rat.cast_def]
    field_simp
    linarith

end Desingularization.SemistableReduction.MixedCharHahnFields
