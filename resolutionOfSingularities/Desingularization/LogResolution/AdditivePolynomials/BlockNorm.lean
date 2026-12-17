import Desingularization.LogResolution.AdditivePolynomials.FiniteCombination
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

lemma norm_coeff_seriesMap_le (Y : DescentLevel p η t j hj κ) (h : Y.S.M) (I : Fin n →₀ ℕ) :
    ‖coeff I (Y.S.Φ h)‖ ≤ ‖η h‖ := Y.S.vc.contr h I

lemma hasBoundedCoeffs_seriesMap (Y : DescentLevel p η t j hj κ) (h : Y.S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S.Φ h) := ⟨_, norm_coeff_seriesMap_le Y h⟩

noncomputable def pointHom (Y : DescentLevel p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) : Y.S.M →+* P :=
  haveI := completeSpace_of_descentLevel Y
  { toFun := fun h => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)
    map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one b
    map_mul' := fun x y => by
      simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (hasBoundedCoeffs_seriesMap Y x) (hasBoundedCoeffs_seriesMap Y y)
    map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero b
    map_add' := fun x y => by
      simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (hasBoundedCoeffs_seriesMap Y x) (hasBoundedCoeffs_seriesMap Y y) }

lemma pointHom_apply (Y : DescentLevel p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) (h : Y.S.M) :
    pointHom Y hb h = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h) := rfl

lemma hasBoundedCoeffs_fiberAt_seriesMap (Y : DescentLevel p η t j hj κ) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) (h : Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictToFiberAt hj a (Y.S.Φ h)) := by
  refine ⟨‖η h‖, fun I => ?_⟩
  exact Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.norm_evalTsum_le (fun m => (ha m).le) (norm_nonneg _) fun J => norm_coeff_seriesMap_le Y h _

lemma norm_sum_mul_evalTsum_extend_zero_le_blockNorm (Y : DescentLevel p η t j hj κ) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) {r : ℕ}
    (c : Fin r → P) (h : Fin r → Y.S.M) :
    ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (Function.extend (Fin.castLE hj) a 0) (Y.S.Φ (h s))‖ ≤ blockNorm Y.S hj a c h := by
  unfold blockNorm
  have hB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • restrictToFiberAt hj a (Y.S.Φ (h s))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_fiberAt_seriesMap Y ha (h s))
  refine le_trans (le_of_eq ?_) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hB 0)
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, evalTsum_extend_zero_eq_fiberCoeff, smul_eq_mul]
  rfl

theorem exists_evalTsum_expansion_eq_of_sameBlock (Y : DescentLevel p η t j hj κ) {a : Fin j → P} (hs : SameBlock Y.S hj 0 a) :
    ∃ z : Fin (n - j) → P, (∀ l, ‖z l‖ ≤ 1) ∧
      ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum (Function.extend (Fin.castLE hj) a 0) (Y.S.Φ h) := by
  have ha : ∀ m, ‖a m‖ < 1 := hs.1.2.1
  have hb := norm_extend_zero_lt_one hj ha
  obtain ⟨z, hz, hQ⟩ := exists_evalTsum_expansion_eq_of_norm_le_supNorm Y (pointHom Y hb) fun r c h => by
    simp only [pointHom_apply]
    exact (norm_sum_mul_evalTsum_extend_zero_le_blockNorm Y ha c h).trans (le_of_eq (by rw [← hs.2 r c h, blockNorm_zero]))
  exact ⟨z, hz, fun h => (hQ h).symm⟩

theorem distLtOne_evalTsum_seriesMap (Y : DescentLevel p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : Y.S.M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) := by
  have := completeSpace_of_descentLevel Y
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  refine ⟨ρ, hρ1, fun h => ?_⟩
  have := Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution.norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 hρ (norm_nonneg _) (norm_coeff_seriesMap_le Y h)
  rw [Y.S.vc.const] at this
  exact this

end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
