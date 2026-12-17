import Desingularization.SemistableReduction.LevelSubgroups.FiniteCombination
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}

lemma norm_coeff_embedding_le (Y : LevelData p η t j hj κ) (h : Y.S.M) (I : Fin n →₀ ℕ) :
    ‖coeff I (Y.S.Φ h)‖ ≤ ‖η h‖ := Y.S.vc.contr h I

lemma isBdd_embedding (Y : LevelData p η t j hj κ) (h : Y.S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S.Φ h) := ⟨_, norm_coeff_embedding_le Y h⟩

noncomputable def evalPointRingHom (Y : LevelData p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) : Y.S.M →+* P :=
  haveI := completeSpace_of_levelData Y
  { toFun := fun h => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)
    map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one b
    map_mul' := fun x y => by
      simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (isBdd_embedding Y x) (isBdd_embedding Y y)
    map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero b
    map_add' := fun x y => by
      simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (isBdd_embedding Y x) (isBdd_embedding Y y) }

lemma evalPointRingHom_apply (Y : LevelData p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) (h : Y.S.M) :
    evalPointRingHom Y hb h = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h) := rfl

lemma hasBoundedCoeffs_fiberAt_embedding (Y : LevelData p η t j hj κ) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) (h : Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictFiberAt hj a (Y.S.Φ h)) := by
  refine ⟨‖η h‖, fun I => ?_⟩
  exact Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation.norm_evalAt_le (fun m => (ha m).le) (norm_nonneg _) fun J => norm_coeff_embedding_le Y h _

lemma norm_sum_mul_evalTsum_le_fiberNorm (Y : LevelData p η t j hj κ) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) {r : ℕ}
    (c : Fin r → P) (h : Fin r → Y.S.M) :
    ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (Function.extend (Fin.castLE hj) a 0) (Y.S.Φ (h s))‖ ≤ fiberCombinationSupNorm Y.S hj a c h := by
  unfold fiberCombinationSupNorm
  have hB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • restrictFiberAt hj a (Y.S.Φ (h s))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_fiberAt_embedding Y ha (h s))
  refine le_trans (le_of_eq ?_) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hB 0)
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, evalAt_extend_castLE, smul_eq_mul]
  rfl

theorem exists_point_of_sameFiberNorm (Y : LevelData p η t j hj κ) {a : Fin j → P} (hs : HasSameFiberSupNorms Y.S hj 0 a) :
    ∃ z : Fin (n - j) → P, (∀ l, ‖z l‖ ≤ 1) ∧
      ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum (Function.extend (Fin.castLE hj) a 0) (Y.S.Φ h) := by
  have ha : ∀ m, ‖a m‖ < 1 := hs.1.2.1
  have hb := norm_extend_castLE_lt_one hj ha
  obtain ⟨z, hz, hQ⟩ := exists_eq_evalAt_hull_expansion Y (evalPointRingHom Y hb) fun r c h => by
    simp only [evalPointRingHom_apply]
    exact (norm_sum_mul_evalTsum_le_fiberNorm Y ha c h).trans (le_of_eq (by rw [← hs.2 r c h, fiberNorm_zero_eq]))
  exact ⟨z, hz, fun h => (hQ h).symm⟩

theorem near_evalAt_embedding (Y : LevelData p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : Y.S.M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) := by
  have := completeSpace_of_levelData Y
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  refine ⟨ρ, hρ1, fun h => ?_⟩
  have := Desingularization.SemistableReduction.AnalyticFrames.TaylorSubstitutionLift.norm_evalAt_sub_constantCoeff_le hρ0 hρ1 hρ (norm_nonneg _) (norm_coeff_embedding_le Y h)
  rw [Y.S.vc.const] at this
  exact this

end

end Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
