import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SeriesComposition
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  (S : ChartPredatum p ι t j) (hj : j ≤ n)

noncomputable def Element {r : ℕ} (c : Fin r → series j P) (h : Fin r → S.M) : series n P :=
  ∑ s, chartLift hj (c s) * S.Φ (h s)

lemma weightNorm_eq {r : ℕ} (c : Fin r → series j P) (h : Fin r → S.M) : chartWeight S hj c h = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Element S hj c h) := rfl

lemma hasBoundedCoeffs_Phi (h : S.M) : IsBounded (S.Φ h) := ⟨_, S.vc.contr h⟩

variable {S hj}

lemma hasBoundedCoeffs_element {r : ℕ} {c : Fin r → series j P} (hc : ∀ s, IsBounded (c s)) (h : Fin r → S.M) :
    IsBounded (Element S hj c h) :=
  SeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_lift hj (hc s)) (hasBoundedCoeffs_Phi S _)

lemma blockNorm_eval {x : Fin j → P} (hx : IsInDomain x) {r : ℕ} {c : Fin r → series j P} (hc : ∀ s, IsBounded (c s))
    (h : Fin r → S.M) :
    blockBound S hj x (fun s => evalAt x (c s)) h = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (fiberAt hj x (Element S hj c h)) := by
  unfold blockBound Element; rw [fiberAt_sum hj hx c _ hc (fun s => hasBoundedCoeffs_Phi S _)]

lemma blockNorm_const (x : Fin j → P) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    blockBound S hj x c h = blockBound S hj x (fun s => evalAt x (C (c s) : series j P)) h := by
  simp only [SeriesComposition.eval_C]

lemma blockNorm_le_weightNorm {x : Fin j → P} (hx : IsInDomain x) {r : ℕ} {c : Fin r → series j P} (hc : ∀ s, IsBounded (c s))
    (h : Fin r → S.M) : blockBound S hj x (fun s => evalAt x (c s)) h ≤ chartWeight S hj c h := by
  rw [blockNorm_eval hx hc, weightNorm_eq]; exact supNorm_fiberAt_le hj hx (hasBoundedCoeffs_element hc h)

lemma blockNorm_nonneg (x : Fin j → P) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) : 0 ≤ blockBound S hj x c h :=
  SeriesComposition.supNorm_nonneg _

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
include honto

omit [Algebra k P] in
lemma exists_fiber_gt (hj : j ≤ n) {F : series n P} (hF : IsBounded F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin j → P, IsInDomain x ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F - ε < Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (fiberAt hj x F) := by
  by_cases hs : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F - ε < 0
  · exact ⟨0, fun m => by simp, hs.trans_le (SeriesComposition.supNorm_nonneg _)⟩
  push_neg at hs
  obtain ⟨K0, hK0⟩ := SeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hF (c := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F - ε / 2) (by linarith)
  rw [coeff_eq_coeffSeq hj] at hK0
  have hg := hasBoundedCoeffs_coeffSeq hj hF (restrictValuation K0)
  obtain ⟨x, hx, hgt⟩ := exists_eval_gt honto hg (ε := ε / 2) (by linarith)
  refine ⟨x, hx, ?_⟩
  have h1 := SeriesComposition.norm_coeff_le_supNorm hg (restrict hj K0)
  have h2 : ‖evalAt x (coordinateValuation hj F (restrictValuation K0))‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (fiberAt hj x F) := by
    rw [← coeff_fiberAt]; exact SeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberAt hj hx hF) _
  linarith

lemma weightNorm_le_of {r : ℕ} {c : Fin r → series j P} (hc : ∀ s, IsBounded (c s)) (h : Fin r → S.M) {W : ℝ}
    (hW : ∀ x, IsInDomain x → blockBound S hj x (fun s => evalAt x (c s)) h ≤ W) : chartWeight S hj c h ≤ W := by
  by_contra hlt; push_neg at hlt
  obtain ⟨x, hx, hgt⟩ := exists_fiber_gt honto hj (hasBoundedCoeffs_element (hj := hj) hc h) (ε := chartWeight S hj c h - W) (by linarith)
  have := hW x hx
  rw [blockNorm_eval hx hc] at this
  rw [← weightNorm_eq] at hgt; linarith

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {hj : j ≤ n}
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
include honto

theorem isDeckTransformation_of_isInSameBlock {δ : Fin j → series j P} (hδ : IsAutomorphism δ) (hβ : ∀ m, comparison δ (beta S hj m) = beta S hj m)
    (hs : ∀ a, IsInDomain a → IsInSameBlock S hj a fun m => evalAt a (δ m)) : IsDeckTransformation S hj δ := by
  refine ⟨hδ, hβ, fun r c h hc => le_antisymm ?_ ?_⟩
  · apply weightNorm_le_of honto (fun s => hasBoundedCoeffs_comp hδ (hc s)) h
    intro x hx
    have e : (fun s => evalAt x (comparison δ (c s))) = fun s => evalAt (fun m => evalAt x (δ m)) (c s) :=
      funext fun s => eval_comp hδ hx (hc s)
    rw [e, (hs x hx).2]
    exact blockNorm_le_weightNorm (mem_domain_eval hδ hx) hc h
  · apply weightNorm_le_of honto hc h
    intro y hy
    obtain ⟨σ', hσ, h1, h2⟩ := SeriesComposition.isAutomorphism_inv hδ
    set x : Fin j → P := fun m => evalAt y (σ' m) with hxdef
    have hx : IsInDomain x := mem_domain_eval hσ hy
    have hxy : (fun m => evalAt x (δ m)) = y := by
      funext m
      rw [hxdef, ← eval_comp hσ hy (hδ.1 m).1.isBounded, h2, SeriesComposition.eval_X]
    have e : (fun s => evalAt x (comparison δ (c s))) = fun s => evalAt y (c s) := by
      funext s; rw [eval_comp hδ hx (hc s), hxy]
    have := (hs x hx).2 r (fun s => evalAt y (c s)) h
    rw [hxy] at this
    rw [← this, ← e]
    exact blockNorm_le_weightNorm hx (fun s => hasBoundedCoeffs_comp hδ (hc s)) h

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
