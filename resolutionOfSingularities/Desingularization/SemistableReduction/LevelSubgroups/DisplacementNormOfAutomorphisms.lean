import Desingularization.SemistableReduction.LevelSubgroups.VariableInclusion
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n}

lemma isBdd_of_isInt {σ : ℕ} {Q : Type u} [NormedField Q] {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f :=
  ⟨1, hf⟩

lemma isBdd_sub_X_of_isAut {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (isBdd_of_isInt (hδ.1 m).1) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)

lemma norm_apply_eq_supN_sub_X (Y : LevelData p η t j hj .top) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀)
    {a : Fin j → P} (ha : IsDeckValue Y δ₀ a) (m : Fin j) : ‖a m‖ = Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m) := by
  have hd := isBdd_sub_X_of_isAut hδ m
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj (δ₀ m - X m)) := isBdd_extendVars hj hd
  let f : Y.O := ⟨extendVars hj (δ₀ m - X m), (Y.O_eq _).2 hb⟩
  rw [ha m f rfl, Y.ξ_iso f]
  exact supN_extendVars hj hd

lemma norm_eq_displacementNorm (Y : LevelData p η t j hj .top) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀)
    {a : Fin j → P} (ha : IsDeckValue Y δ₀ a) : ‖a‖ = displacementNorm δ₀ := by
  have h0 : 0 ≤ displacementNorm δ₀ := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg h0).2 fun m => ?_
    rw [norm_apply_eq_supN_sub_X Y hδ ha m]
    exact le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m)) (Set.finite_range _).bddAbove m
  · show (⨆ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m)) ≤ _
    refine Real.iSup_le (fun m => ?_) (norm_nonneg _)
    rw [← norm_apply_eq_supN_sub_X Y hδ ha m]
    exact norm_le_pi_norm a m

end Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
