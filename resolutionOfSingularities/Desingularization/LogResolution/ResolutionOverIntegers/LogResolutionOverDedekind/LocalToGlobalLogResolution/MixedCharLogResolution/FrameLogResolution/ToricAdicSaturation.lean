import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CommonDenominator

theorem exists_common_denominator_of_lt (q q' : ℚ) (h0 : 0 ≤ q) (h : q < q') :
    ∃ r n₀ n' : ℕ, 0 < r ∧ n₀ + 4 ≤ n' ∧ ((n₀ : ℝ) / r = (q : ℝ)) ∧ ((n' : ℝ) / r = (q' : ℝ)) := by
  have hq0 : 0 ≤ q.num := Rat.num_nonneg.mpr h0
  have hq1 : 0 ≤ q'.num := Rat.num_nonneg.mpr (h0.trans h.le)
  have hlt : q.num * q'.den < q'.num * q.den := by
    have h' : (q.num : ℚ) / q.den < q'.num / q'.den := by rwa [Rat.num_div_den, Rat.num_div_den]
    rw [div_lt_div_iff₀ (by exact_mod_cast q.pos) (by exact_mod_cast q'.pos)] at h'
    exact_mod_cast h'
  have hd0 : (0 : ℤ) < q.den := by exact_mod_cast q.pos
  have hd1 : (0 : ℤ) < q'.den := by exact_mod_cast q'.pos
  have hA : ((q.num * (4 * q'.den)).toNat : ℤ) = q.num * (4 * q'.den) :=
    Int.toNat_of_nonneg (by positivity)
  have hB : ((q'.num * (4 * q.den)).toNat : ℤ) = q'.num * (4 * q.den) :=
    Int.toNat_of_nonneg (by positivity)
  have hqd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have hqd' : (q'.den : ℝ) ≠ 0 := by exact_mod_cast q'.pos.ne'
  refine ⟨4 * q.den * q'.den, (q.num * (4 * q'.den)).toNat, (q'.num * (4 * q.den)).toNat,
    by positivity, ?_, ?_, ?_⟩
  · zify; rw [hA, hB]; nlinarith
  · have e : (((q.num * (4 * q'.den)).toNat : ℕ) : ℝ) = ((q.num * (4 * q'.den) : ℤ) : ℝ) := by
      rw [← hA]; rfl
    rw [e, Rat.cast_def]
    push_cast; field_simp
  · have e : (((q'.num * (4 * q.den)).toNat : ℕ) : ℝ) = ((q'.num * (4 * q.den) : ℤ) : ℝ) := by
      rw [← hB]; rfl
    rw [e, Rat.cast_def]
    push_cast; field_simp

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CommonDenominator

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

theorem saturationOfExistsExtendingBlowup_of_toricAdicChart (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (m : ℕ) : SaturationOfExistsExtendingBlowup.{u} p m := by
  intro h K _ _ _ F okF D dd sat a b qa qb q q' hq hqq' Ws Vs str prVs l I hI _ prX
  obtain ⟨r, n₀, n', hr, hn, e0, e1⟩ := CommonDenominator.exists_common_denominator_of_lt q q' hq hqq'
  have hl0 : level r n₀ = Real.exp (-(q : ℝ)) := by simp only [level, e0]
  have hl1 : level r n' = Real.exp (-(q' : ℝ)) := by simp only [level, e1]
  have str' : IsSncStructureNear F D (sublevelSet F a b (level r n₀)) Ws Vs := by rw [hl0]; exact str
  obtain ⟨J, hJ1, hJ2⟩ := h
    { K := K, F := F, okF := okF, D := D, dd := dd, sat := sat, a := a, b := b, qa := qa, qb := qb,
      l := l, I := I, hI := hI, prX := prX, r := r, n₀ := n₀, n₁ := n₀ + 1, n₂ := n₀ + 2, n₃ := n₀ + 3,
      n' := n', hr := hr, hn := by omega, Ws := Ws, Vs := Vs, str := str', prVs := prVs }
  refine ⟨J, hJ1, ?_⟩
  rw [← hl1]; exact hJ2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
