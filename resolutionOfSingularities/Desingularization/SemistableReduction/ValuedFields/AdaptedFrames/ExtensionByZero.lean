import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FrameExistence
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FiberCoefficients
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {n j : ℕ} (hj : j ≤ n) {Q : Type u} [NormedField Q]

def extensionMap (a₀ : Fin j → Q) : Fin n → Q := fun i => if h : (i : ℕ) < j then a₀ ⟨i, h⟩ else 0

lemma extendByZero_castLE (a₀ : Fin j → Q) (m : Fin j) : extensionMap a₀ (Fin.castLE hj m) = a₀ m := by
  simp [extensionMap, m.2]

lemma norm_extendByZero_lt {a₀ : Fin j → Q} (ha : IsInDomain a₀) (i : Fin n) : ‖extensionMap a₀ i‖ < 1 := by
  unfold extensionMap
  split_ifs
  · exact ha _
  · simp

lemma eval_of_mem_supported {F : series n Q} (hF : SupportedIn {m : Fin n | (m : ℕ) < j} F) (a₀ : Fin j → Q) :
    evalAt (extensionMap a₀) F = evalAt a₀ (coordinateValuation hj F 0) := by
  classical
  unfold evalAt
  have hinj : Function.Injective
      (Finsupp.mapDomain (Fin.castLE hj) : (Fin j →₀ ℕ) → (Fin n →₀ ℕ)) :=
    Finsupp.mapDomain_injective (Fin.castLE_injective hj)
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun d => ?_
    congr 1
    · show coeff _ F =
        coeff (Finsupp.mapDomain (Fin.castLE hj) d + Finsupp.mapDomain Subtype.val 0) F
      rw [Finsupp.mapDomain_zero, add_zero]
    · rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp only [extendByZero_castLE hj]
  · intro I hI
    have hc : coeff I F ≠ 0 := left_ne_zero_of_mul hI
    obtain ⟨d, hd⟩ := mem_range_of_mem_base hj (fun m hm => hF I hc m hm)
    exact ⟨d, hd⟩

variable [IsUltrametricDist Q] [CompleteSpace Q]

lemma norm_eval_sub_const {σ : Type} [LinearOrder σ] [Finite σ] {a : σ → Q} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : ∀ m, ‖a m‖ ≤ ρ) {F : MvPowerSeries σ Q} (hF : IsBounded F) :
    ‖evalAt a F - constantCoeff F‖ ≤ ρ * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
  classical
  have ha' : ∀ m, ‖a m‖ < 1 := fun m => (ha m).trans_lt hρ1
  rw [← SeriesComposition.eval_C a (constantCoeff F), ← SeriesComposition.eval_sub ha' hF (SeriesComposition.hasBoundedCoeffs_C _),
    SeriesComposition.eval_eq_tsum]
  refine SeriesComposition.norm_tsum_le_of_le (mul_nonneg hρ0 (SeriesComposition.supNorm_nonneg _)) fun I => ?_
  by_cases hI : I = 0
  · subst hI
    simpa using mul_nonneg hρ0 (SeriesComposition.supNorm_nonneg F)
  · rw [map_sub, coeff_C, if_neg hI, sub_zero, norm_mul]
    have hdeg : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      exact hI ((Finsupp.degree_eq_zero_iff I).1 h0)
    calc ‖coeff I F‖ * ‖SeriesComposition.monomial a I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F * ρ ^ I.degree :=
          mul_le_mul (SeriesComposition.norm_coeff_le_supNorm hF I) (SeriesComposition.norm_monomial_le hρ0 ha I) (norm_nonneg _)
            (SeriesComposition.supNorm_nonneg _)
      _ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F * ρ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hρ0 hρ1.le
          (by omega)) (SeriesComposition.supNorm_nonneg _)
      _ = ρ * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := mul_comm _ _

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FiberCoefficients
