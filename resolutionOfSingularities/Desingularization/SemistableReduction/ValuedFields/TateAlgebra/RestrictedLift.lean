import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TruncationProjection
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TateAlgebra
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma mul_norm_sum_le {ι : Type*} (s : Finset ι) (a : ι → E) {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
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

noncomputable abbrev lift (K' : Subfield E) (m : ℕ) :
    MvPowerSeries (Fin m) K' →+* MvPowerSeries (Fin m) E := MvPowerSeries.map K'.subtype

lemma isRestricted_lift {c : MvPowerSeries (Fin m) K'} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (lift K' m c) :=
  fun δ hδ => hc δ hδ

lemma tateNorm_lift {c : MvPowerSeries (Fin m) K'} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) :
    MemTateAlgebra K' w (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm c) (evalAt w (lift K' m c)) :=
  ⟨lift K' m c, isRestricted_lift hc, fun I => ⟨(coeff I c).2, norm_coeff_le_supNorm (isBounded_of_isRestricted hc) I⟩, rfl⟩

lemma eval_lift_sum (hw : ∀ i, ‖w i‖ ≤ 1) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin m) K') (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i)) :
    evalAt w (lift K' m (∑ i ∈ s, f i)) = ∑ i ∈ s, evalAt w (lift K' m (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, _root_.map_add,
      Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_add hw (isRestricted_lift (h b (Finset.mem_insert_self _ _)))
        (isRestricted_lift (isRestricted_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi))),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

def descend (c : MvPowerSeries (Fin m) E) (hc : ∀ I, coeff I c ∈ K') : MvPowerSeries (Fin m) K' :=
  fun I => ⟨coeff I c, hc I⟩

lemma lift_down (c : MvPowerSeries (Fin m) E) (hc : ∀ I, coeff I c ∈ K') :
    lift K' m (descend c hc) = c := by
  ext I; rfl

lemma isRestricted_down {c : MvPowerSeries (Fin m) E} (hc : ∀ I, coeff I c ∈ K') (hr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (descend c hc) := fun δ hδ => hr δ hδ

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
