import Desingularization.LogResolution.AdditivePolynomials.SameBlockPoint
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ)

lemma hasBoundedCoeffs_hasseDeriv {σ : Type} [Fintype σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    (I : σ →₀ ℕ) {F : MvPowerSeries σ Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I F) := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨C, fun J => ?_⟩
  show ‖(∏ s, ((J s + I s).choose (I s) : Q)) * coeff (J + I) F‖ ≤ C
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hC _)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun s _ => IsUltrametricDist.norm_natCast_le_one Q _

theorem coeff_seriesMap_mem_completedField (h : Y.S.M) (I : Fin n →₀ ℕ) : coeff I (Y.S.Φ h) ∈ Y.KKj := by
  have hm : (h : K) ∈ Y.S₀.M := by
    rw [← Y.M_eq]
    exact h.2
  set h₀ : Y.S₀.M := ⟨h, hm⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I (Y.S₀.Φ h₀)) := hasBoundedCoeffs_hasseDeriv I ⟨_, Y.S₀.vc.contr h₀⟩
  set f : Y.O := ⟨hasseDeriv I (Y.S₀.Φ h₀), (Y.O_eq _).2 hb⟩
  rw [Y.Φ_eq h₀ h I f rfl rfl]
  exact Y.O_le f

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence
