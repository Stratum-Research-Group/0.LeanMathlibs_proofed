import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.RealHahnSeriesOrder
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
universe u
namespace Desingularization.SemistableReduction.EqualCharHahnFields
open Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
theorem IsCompatibleHahnEmbedding.coefficientCompatibility {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.EqualCharHahnFields.GroundWithCoefficientField g] {κ : Type u} [Field κ] [Algebra kk κ]
    [Algebra g.Eb (RealHahnSeriesField κ)] (h : IsCompatibleHahnEmbedding g κ) : CoeffsInBaseField kk g.Eb κ where
  const := h.const
  coef c γ := by
    obtain ⟨a, ha⟩ := h.coef c γ
    exact ⟨a, ha.symm⟩

theorem IsCompatibleHahnEmbedding.exists_order_eq_of_rat {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.EqualCharHahnFields.GroundWithCoefficientField g] {κ : Type u} [Field κ] [Algebra kk κ]
    [Algebra g.Eb (RealHahnSeriesField κ)] (h : IsCompatibleHahnEmbedding g κ) : SupportInValueGroup g.Eb κ where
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

end Desingularization.SemistableReduction.EqualCharHahnFields
