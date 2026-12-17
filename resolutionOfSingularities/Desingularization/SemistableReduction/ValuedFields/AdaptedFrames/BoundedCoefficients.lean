import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.VariableEmbedding
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n}

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {σ : ℕ} {Q : Type u} [NormedField Q] {f : series σ Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : IsBounded f := ⟨1, hf⟩

lemma hasBoundedCoeffs_displacement {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {δ : Fin j → series j Q} (hδ : IsAutomorphism δ) (m : Fin j) :
    IsBounded (δ m - X m) := SeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hδ.1 m).1) (SeriesComposition.hasBoundedCoeffs_X m)

lemma norm_valueAt (Y : ChartDatum p η t j hj .top) {δ₀ : Fin j → series j Y.P₀} (hδ : IsAutomorphism δ₀) {a : Fin j → P}
    (ha : valuationAt Y δ₀ a) (m : Fin j) : ‖a m‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ₀ m - X m) := by
  have hb : IsBounded (chartLift hj (δ₀ m - X m)) := isBounded_embed hj (hasBoundedCoeffs_displacement hδ m)
  let f : Y.O := ⟨chartLift hj (δ₀ m - X m), (Y.O_eq _).2 hb⟩
  rw [ha m f rfl, Y.ξ_iso f]
  exact supNorm_lift hj (hasBoundedCoeffs_displacement hδ m)

lemma norm_eq_supNorm (Y : ChartDatum p η t j hj .top) {δ₀ : Fin j → series j Y.P₀} (hδ : IsAutomorphism δ₀) {a : Fin j → P}
    (ha : valuationAt Y δ₀ a) : ‖a‖ = Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ := by
  have h0 : 0 ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ := Real.iSup_nonneg fun m => SeriesComposition.supNorm_nonneg _
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg h0).2 fun m => ?_
    rw [norm_valueAt Y hδ ha m]
    exact le_ciSup (f := fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ₀ m - X m)) (Set.finite_range _).bddAbove m
  · show (⨆ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ₀ m - X m)) ≤ _
    exact Real.iSup_le (fun m => by rw [← norm_valueAt Y hδ ha m]; exact norm_le_pi_norm a m) (norm_nonneg _)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
