import Desingularization.SemistableReduction.OrthonormalFrames.TateSubring
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TateDivision
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma mul_norm_sum_le_of_forall {ι : Type*} (s : Finset ι) (a : ι → E) {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, c * ‖a i‖ ≤ B) : c * ‖∑ i ∈ s, a i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    calc c * ‖a b + ∑ i ∈ s, a i‖ ≤ c * max ‖a b‖ ‖∑ i ∈ s, a i‖ :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) hc
      _ = max (c * ‖a b‖) (c * ‖∑ i ∈ s, a i‖) := mul_max_of_nonneg _ _ hc
      _ ≤ B := max_le (h b (Finset.mem_insert_self _ _))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

noncomputable abbrev mapSubtypeSeries (K' : Subfield E) (m : ℕ) :
    MvPowerSeries (Fin m) K' →+* MvPowerSeries (Fin m) E := MvPowerSeries.map K'.subtype

lemma isRestr_mapSubtypeSeries {c : MvPowerSeries (Fin m) K'} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) : Desingularization.NonarchimedeanAnalysis.IsRestricted (mapSubtypeSeries K' m c) :=
  fun δ hδ => hc δ hδ

lemma memTateAlgebra_evalAt_mapSubtypeSeries {c : MvPowerSeries (Fin m) K'} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Desingularization.SemistableReduction.AffinoidFrames.MemTateAlgebra K' w (Desingularization.NonarchimedeanAnalysis.supNorm c) (Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m c)) :=
  ⟨mapSubtypeSeries K' m c, isRestr_mapSubtypeSeries hc, fun I => ⟨(coeff I c).2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_of_isRestr hc) I⟩, rfl⟩

lemma evalAt_mapSubtypeSeries_sum (hw : ∀ i, ‖w i‖ ≤ 1) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin m) K') (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (∑ i ∈ s, f i)) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, map_add,
      evalAt_add_of_isRestricted hw (isRestr_mapSubtypeSeries (h b (Finset.mem_insert_self _ _)))
        (isRestr_mapSubtypeSeries (isRestr_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi))),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

def restrictCoeffsToSubfield (c : MvPowerSeries (Fin m) E) (hc : ∀ I, coeff I c ∈ K') : MvPowerSeries (Fin m) K' :=
  fun I => ⟨coeff I c, hc I⟩

lemma mapSubtypeSeries_restrictCoeffsToSubfield (c : MvPowerSeries (Fin m) E) (hc : ∀ I, coeff I c ∈ K') :
    mapSubtypeSeries K' m (restrictCoeffsToSubfield c hc) = c := by
  ext I; rfl

lemma isRestr_restrictCoeffsToSubfield {c : MvPowerSeries (Fin m) E} (hc : ∀ I, coeff I c ∈ K') (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictCoeffsToSubfield c hc) := fun δ hδ => hr δ hδ

end

end Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
