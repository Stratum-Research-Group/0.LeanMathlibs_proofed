import Desingularization.SemistableReduction.LevelSubgroups.OrthonormalSpanningBasis
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top)

lemma exists_mem_levelField_norm_eq (r : ℝ) (hr : 0 ≤ r) : ∃ x ∈ Y.Kj, ‖x‖ = r := by
  obtain ⟨x, hx, hxr⟩ := Y.T.P₀_onto r hr
  refine ⟨x, ?_, hxr⟩
  rw [Y.Kj_eq]; exact (le_sup_left : Y.T.K' ≤ _) (Y.T.le₁ hx)

lemma isOrthonormal_snoc {F : Subfield P} {t' : ℕ} {b : Fin t' → P} (hb : ContractiveEvaluation.IsOrthonormal F b) {y : P}
    {c : Fin t' → P} (hc : ∀ l, c l ∈ F)
    (hmin : ∀ c' : Fin t' → P, (∀ l, c' l ∈ F) → ‖y - ∑ l, c l * b l‖ ≤ ‖y - ∑ l, c' l * b l‖)
    {lam : P} (hlamK : lam ∈ F) (hlam : ‖y - ∑ l, c l * b l‖ = ‖lam‖) (hd0 : y - ∑ l, c l * b l ≠ 0) :
    ContractiveEvaluation.IsOrthonormal F (Fin.snoc (α := fun _ => P) b (lam⁻¹ * (y - ∑ l, c l * b l))) := by
  set d := y - ∑ l, c l * b l with hd
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; exact hd0 (norm_eq_zero.1 hlam)
  set bn := lam⁻¹ * d with hbn
  have hbn1 : ‖bn‖ = 1 := by
    rw [hbn, norm_mul, norm_inv, ← hlam, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd0)]
  refine ⟨fun l => ?_, fun c' hc' l => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) l
    · rw [Fin.snoc_last, hbn1]
    · rw [Fin.snoc_castSucc]; exact hb.1 i
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  set s := ∑ i : Fin t', c' (Fin.castSucc i) * b i
  set γ := c' (Fin.last t')
  have hγK : γ ∈ F := hc' _
  have hγ : ‖γ‖ ≤ ‖s + γ * bn‖ := by
    by_cases hγ0 : γ = 0
    · rw [hγ0, norm_zero]; exact norm_nonneg _
    have e : s + γ * bn = (γ * lam⁻¹) * (y - ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l) := by
      have : ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l =
          ∑ l, c l * b l - lam * γ⁻¹ * s := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [this, hbn]
      field_simp
      rw [hd]; ring
    have hmin' := hmin (fun l => c l - lam * γ⁻¹ * c' (Fin.castSucc l))
      (fun l => F.sub_mem (hc l) (F.mul_mem (F.mul_mem hlamK (F.inv_mem hγK)) (hc' _)))
    rw [e, norm_mul, norm_mul, norm_inv, ← hlam]
    calc ‖γ‖ = ‖γ‖ * ‖d‖⁻¹ * ‖d‖ := by field_simp [norm_ne_zero_iff.2 hd0]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin' (by positivity)
  have hs : ‖s‖ ≤ ‖s + γ * bn‖ := by
    have : ‖s‖ = ‖(s + γ * bn) + -(γ * bn)‖ := by congr 1; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg, norm_mul, hbn1, mul_one]; exact hγ
  refine Fin.lastCases ?_ (fun i => ?_) l
  · exact hγ
  · exact (hb.2 (fun i => c' (Fin.castSucc i)) (fun i => hc' _) i).trans hs
end
end Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
