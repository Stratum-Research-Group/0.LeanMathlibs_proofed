import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientAction
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

theorem IsHahnEmbedding.compatibleGrounds {kk : Type u} [Field kk] {g : ValuedGround kk} {κ : Type u} [Field κ] [Algebra kk κ]
    [Algebra g.Eb (RealHahnSeriesField κ)] (h : IsHahnEmbedding g κ) : CoeffsInBaseField kk g.Eb κ where
  const := h.const
  coef c γ := by
    obtain ⟨a, ha⟩ := h.coef c γ
    exact ⟨a, ha.symm⟩

section
variable {κ : Type u} [Field κ]

theorem realHahnSeriesField_ord_one : (1 : RealHahnSeriesField κ).order = 0 := by
  change HahnSeries.order (1 : HahnSeries ℝ κ) = 0
  exact HahnSeries.order_one

theorem realHahnSeriesField_ord_pow {x : RealHahnSeriesField κ} (hx : x ≠ 0) (n : ℕ) : (x ^ n).order = n * x.order := by
  induction n with
  | zero => simp [realHahnSeriesField_ord_one]
  | succ n ih =>
    rw [pow_succ, RealHahnSeriesField.order_mul (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem realHahnSeriesField_ord_inv {x : RealHahnSeriesField κ} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have := RealHahnSeriesField.order_mul (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, realHahnSeriesField_ord_one] at this
  linarith

theorem realHahnSeriesField_ord_zpow {x : RealHahnSeriesField κ} (hx : x ≠ 0) (n : ℤ) : (x ^ n).order = n * x.order := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, realHahnSeriesField_ord_pow hx]
    push_cast
    ring
  · rw [zpow_neg, zpow_natCast, realHahnSeriesField_ord_inv (pow_ne_zero _ hx), realHahnSeriesField_ord_pow hx]
    push_cast
    ring

theorem realHahnSeriesField_ord_of_norm_eq {x : RealHahnSeriesField κ} (hx : x ≠ 0) {r : ℝ} (h : ‖x‖ = Real.exp (-r)) : x.order = r := by
  rw [RealHahnSeriesField.norm_of_ne_zero hx] at h
  have := Real.exp_injective h
  linarith

end

theorem IsHahnEmbedding.coeffSupport {kk : Type u} [Field kk] {g : ValuedGround kk} {κ : Type u} [Field κ] [Algebra kk κ]
    [Algebra g.Eb (RealHahnSeriesField κ)] (h : IsHahnEmbedding g κ) : SupportInValueGroup g.Eb κ where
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
    have inj := (algebraMap g.Eb (RealHahnSeriesField κ)).injective
    have hx : algebraMap g.Eb (RealHahnSeriesField κ) d ≠ 0 := (map_ne_zero_iff _ inj).2 hd0
    have hy : algebraMap g.Eb (RealHahnSeriesField κ) g.π ≠ 0 := (map_ne_zero_iff _ inj).2 hπ
    have hy1 : (algebraMap g.Eb (RealHahnSeriesField κ) g.π).order = 1 :=
      realHahnSeriesField_ord_of_norm_eq hy (by rw [h.compat, g.nrm])
    have e := congrArg (fun z => (algebraMap g.Eb (RealHahnSeriesField κ) z).order) hd
    simp only [map_pow, map_zpow₀] at e
    rw [realHahnSeriesField_ord_pow hx, realHahnSeriesField_ord_zpow hy, hy1, mul_one] at e
    have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [Rat.cast_def]
    field_simp
    linarith

end Desingularization.SemistableReduction.LevelSubrings
