import Desingularization.SemistableReduction.LevelSubgroups.PolydiscAutomorphisms
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  (S : PowerSeriesModel p ι t j) (hj : j ≤ n)

noncomputable def extendedCombination {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P :=
  ∑ s, extendVars hj (c s) * S.Φ (h s)

lemma tensorSupNorm_eq_supNorm {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) : tensorSupNorm S hj c h = Desingularization.NonarchimedeanAnalysis.supNorm (extendedCombination S hj c h) := rfl

lemma isBounded_embedding (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ h) := ⟨_, S.vc.contr h⟩

variable {S hj}

lemma isBounded_extendedCombination {r : ℕ} {c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (h : Fin r → S.M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendedCombination S hj c h) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBdd_extendVars hj (hc s)) (isBounded_embedding S _)

lemma fiberNorm_eval_eq_supNorm_fiberAt {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {r : ℕ} {c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s))
    (h : Fin r → S.M) :
    fiberCombinationSupNorm S hj x (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum x (c s)) h = Desingularization.NonarchimedeanAnalysis.supNorm (restrictFiberAt hj x (extendedCombination S hj c h)) := by
  unfold fiberCombinationSupNorm extendedCombination; rw [fiberAt_sum_extendVars_mul_eq_sum_smul hj hx c _ hc (fun s => isBounded_embedding S _)]

lemma fiberNorm_eval_C (x : Fin j → P) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    fiberCombinationSupNorm S hj x c h = fiberCombinationSupNorm S hj x (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum x (C (c s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) h := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

lemma fiberNorm_eval_le_tensorSupNorm {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {r : ℕ} {c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s))
    (h : Fin r → S.M) : fiberCombinationSupNorm S hj x (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum x (c s)) h ≤ tensorSupNorm S hj c h := by
  rw [fiberNorm_eval_eq_supNorm_fiberAt hx hc, tensorSupNorm_eq_supNorm]; exact supNorm_fiberAt_le_supNorm hj hx (isBounded_extendedCombination hc h)

lemma fiberNorm_nonneg (x : Fin j → P) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) : 0 ≤ fiberCombinationSupNorm S hj x c h :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

omit [Algebra k P] in
lemma exists_mem_polydisc_supNorm_sub_lt_supNorm_fiberAt (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x ∧ Desingularization.NonarchimedeanAnalysis.supNorm F - ε < Desingularization.NonarchimedeanAnalysis.supNorm (restrictFiberAt hj x F) := by
  by_cases hs : Desingularization.NonarchimedeanAnalysis.supNorm F - ε < 0
  · exact ⟨0, fun m => by simp, hs.trans_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)⟩
  push_neg at hs
  obtain ⟨K0, hK0⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hF (c := Desingularization.NonarchimedeanAnalysis.supNorm F - ε / 2) (by linarith)
  rw [coeff_eq_coeff_restrictBase_fiberCoeff hj] at hK0
  have hg := hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj hF (restrictFrameIndex K0)
  obtain ⟨x, hx, hgt⟩ := exists_mem_polydisc_supNorm_sub_lt_norm_eval honto hg (ε := ε / 2) (by linarith)
  refine ⟨x, hx, ?_⟩
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg (restrictBase hj K0)
  have h2 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (frameCoeff hj F (restrictFrameIndex K0))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (restrictFiberAt hj x F) := by
    rw [← coeff_fiberAt_eq_evalTsum_fiberCoeff]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberAt_of_hasBoundedCoeffs hj hx hF) _
  linarith

lemma tensorSupNorm_le_of_fiberNorm_le {r : ℕ} {c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (h : Fin r → S.M) {W : ℝ}
    (hW : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → fiberCombinationSupNorm S hj x (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum x (c s)) h ≤ W) : tensorSupNorm S hj c h ≤ W := by
  by_contra hlt; push_neg at hlt
  obtain ⟨x, hx, hgt⟩ := exists_mem_polydisc_supNorm_sub_lt_supNorm_fiberAt honto hj (isBounded_extendedCombination (hj := hj) hc h) (ε := tensorSupNorm S hj c h - W) (by linarith)
  have := hW x hx
  rw [fiberNorm_eval_eq_supNorm_fiberAt hx hc] at this
  rw [← tensorSupNorm_eq_supNorm] at hgt; linarith

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : PowerSeriesModel p ι t j} {hj : j ≤ n}
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

theorem isDeckTransformation_of_sameFiberNorm {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (baseMap S hj m) = baseMap S hj m)
    (hs : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → HasSameFiberSupNorms S hj a fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m)) : IsDeckTransformation S hj δ := by
  refine ⟨hδ, hβ, fun r c h hc => le_antisymm ?_ ?_⟩
  · apply tensorSupNorm_le_of_fiberNorm_le honto (fun s => isBounded_comp hδ (hc s)) h
    intro x hx
    have e : (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (c s))) = fun s => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ m)) (c s) :=
      funext fun s => eval_comp hδ hx (hc s)
    rw [e, (hs x hx).2]
    exact fiberNorm_eval_le_tensorSupNorm (mem_polydisc_eval_of_isAutomorphism hδ hx) hc h
  · apply tensorSupNorm_le_of_fiberNorm_le honto hc h
    intro y hy
    obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ
    set x : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y (σ' m) with hxdef
    have hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := mem_polydisc_eval_of_isAutomorphism hσ hy
    have hxy : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ m)) = y := by
      funext m
      rw [hxdef, ← eval_comp hσ hy (hδ.1 m).1.hasBoundedCoeffs, h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have e : (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (c s))) = fun s => Desingularization.NonarchimedeanAnalysis.evalTsum y (c s) := by
      funext s; rw [eval_comp hδ hx (hc s), hxy]
    have := (hs x hx).2 r (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum y (c s)) h
    rw [hxy] at this
    rw [← this, ← e]
    exact fiberNorm_eval_le_tensorSupNorm hx (fun s => isBounded_comp hδ (hc s)) h

end
end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
