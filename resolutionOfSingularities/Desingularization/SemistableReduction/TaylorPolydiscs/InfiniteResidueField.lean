import Desingularization.SemistableReduction.TaylorPolydiscs.CoordinateTranslation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.Recentering

open Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma infinite_residueField_of_isAlgClosed [IsAlgClosed Q] : Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) := by
  classical
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))
  set q := Fintype.card (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) with hq
  have hq2 : 1 < q := Fintype.one_lt_card
  set F : Polynomial Q := Polynomial.X ^ q - (Polynomial.X + Polynomial.C 1) with hF
  have hdeg : F.natDegree = q := by
    rw [hF, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
      rw [Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_add_C]; exact hq2
  have hF0 : F.degree ≠ 0 := by
    intro h
    have h' : F.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 (le_of_eq h)
    omega
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root F hF0
  have hx' : x ^ q = x + 1 := by
    have := hx; simp only [hF, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C] at this
    exact sub_eq_zero.1 this
  have hx1 : ‖x‖ ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have h1 : ‖x ^ q‖ ≤ ‖x‖ := by
      rw [hx']
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [norm_one]; exact hlt.le
    rw [norm_pow] at h1
    have : ‖x‖ ^ 1 < ‖x‖ ^ q := pow_lt_pow_right₀ hlt hq2
    rw [pow_one] at this
    linarith
  set y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q := ⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1⟩
  have hy : y ^ q = y + 1 := Subtype.ext (by simpa using hx')
  have hr := congrArg (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) hy
  rw [map_pow, map_add, map_one, FiniteField.pow_card] at hr
  have h2 := congrArg (· - IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) y) hr
  simp at h2

end

end Desingularization.SemistableReduction.UniversalPolydiscs.Recentering
