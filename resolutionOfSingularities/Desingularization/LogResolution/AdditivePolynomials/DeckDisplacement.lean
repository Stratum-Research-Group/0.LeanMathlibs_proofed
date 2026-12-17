import Desingularization.LogResolution.AdditivePolynomials.BaseInclusion
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n}

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {σ : ℕ} {Q : Type u} [NormedField Q] {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f :=
  ⟨1, hf⟩

lemma hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hδ.1 m).1) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)

lemma norm_apply_eq_supNorm_sub_X (Y : DescentLevel p η t j hj .top) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀)
    {a : Fin j → P} (ha : IsDeckDisplacementValue Y δ₀ a) (m : Fin j) : ‖a m‖ = Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m) := by
  have hd := hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism hδ m
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (δ₀ m - X m)) := hasBoundedCoeffs_baseToAll hj hd
  let f : Y.O := ⟨baseToAll hj (δ₀ m - X m), (Y.O_eq _).2 hb⟩
  rw [ha m f rfl, Y.ξ_iso f]
  exact supNorm_baseToAll hj hd

lemma norm_eq_displacement_of_isDeckDisplacementValue (Y : DescentLevel p η t j hj .top) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀)
    {a : Fin j → P} (ha : IsDeckDisplacementValue Y δ₀ a) : ‖a‖ = displacement δ₀ := by
  have h0 : 0 ≤ displacement δ₀ := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg h0).2 fun m => ?_
    rw [norm_apply_eq_supNorm_sub_X Y hδ ha m]
    exact le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m)) (Set.finite_range _).bddAbove m
  · show (⨆ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m)) ≤ _
    refine Real.iSup_le (fun m => ?_) (norm_nonneg _)
    rw [← norm_apply_eq_supNorm_sub_X Y hδ ha m]
    exact norm_le_pi_norm a m

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
