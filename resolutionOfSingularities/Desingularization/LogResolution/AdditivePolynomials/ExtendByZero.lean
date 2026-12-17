import Desingularization.LogResolution.AdditivePolynomials.OrthonormalFrame
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {n j : ℕ} (hj : j ≤ n) {Q : Type u} [NormedField Q]

def extendByZero (a₀ : Fin j → Q) : Fin n → Q := fun i => if h : (i : ℕ) < j then a₀ ⟨i, h⟩ else 0

lemma extendByZero_castLE (a₀ : Fin j → Q) (m : Fin j) : extendByZero a₀ (Fin.castLE hj m) = a₀ m := by
  simp [extendByZero, m.2]

lemma norm_extendByZero_lt_one {a₀ : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (i : Fin n) : ‖extendByZero a₀ i‖ < 1 := by
  unfold extendByZero
  split_ifs
  · exact ha _
  · simp

lemma evalTsum_extendByZero_of_varsSubset {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) (a₀ : Fin j → Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero a₀) F = Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (fiberCoeff hj F 0) := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  have hinj : Function.Injective (Finsupp.mapDomain (Fin.castLE hj) : (Fin j →₀ ℕ) → (Fin n →₀ ℕ)) :=
    Finsupp.mapDomain_injective (Fin.castLE_injective hj)
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun d => ?_
    congr 1
    · show coeff _ F = coeff (Finsupp.mapDomain (Fin.castLE hj) d + Finsupp.mapDomain Subtype.val 0) F
      rw [Finsupp.mapDomain_zero, add_zero]
    · rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp only [extendByZero_castLE hj]
  · intro I hI
    have hc : coeff I F ≠ 0 := left_ne_zero_of_mul hI
    obtain ⟨d, hd⟩ := exists_mapDomain_castLE_eq_of_support_lt hj (fun m hm => hF I hc m hm)
    exact ⟨d, hd⟩

variable [IsUltrametricDist Q] [CompleteSpace Q]

lemma norm_evalTsum_sub_constantCoeff_le {σ : Type} [LinearOrder σ] [Finite σ] {a : σ → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ha : ∀ m, ‖a m‖ ≤ ρ) {F : MvPowerSeries σ Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a F - constantCoeff F‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm F := by
  classical
  have ha' : ∀ m, ‖a m‖ < 1 := fun m => (ha m).trans_lt hρ1
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C a (constantCoeff F), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha' hF (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun I => ?_
  by_cases hI : I = 0
  · subst hI
    simpa using mul_nonneg hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F)
  · rw [map_sub, coeff_C, if_neg hI, sub_zero, norm_mul]
    have hdeg : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      exact hI ((Finsupp.degree_eq_zero_iff I).1 h0)
    calc ‖coeff I F‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ρ ^ I.degree :=
          mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 ha I) (norm_nonneg _)
            (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ρ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hρ0 hρ1.le
          (by omega)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ = ρ * Desingularization.NonarchimedeanAnalysis.supNorm F := mul_comm _ _

end
end Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition
