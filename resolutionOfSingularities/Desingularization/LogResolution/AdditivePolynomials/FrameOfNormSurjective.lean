import Desingularization.LogResolution.AdditivePolynomials.OrthonormalCombinationBasis
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ)
  (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
  (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include hT1 hT2 hT3

lemma expansion_eq_sum_smul_of_eq_sum_mul {d : ℕ} (h' : Fin d → Y.S.M) (A : Matrix (Fin d) (Fin d) Y.Kj) (h : Y.S.M)
    (β : Fin d → Y.Kj) (hβ : η h = ∑ b, (β b : P) * ∑ l, (A b l : P) * η (h' l)) :
    Y.Hj.ex h = ∑ b, (β b : P) • ∑ l, (A b l : P) • Y.Hj.ex (h' l) := by
  set co : Fin d → Y.Kj := fun l => -(∑ b, β b * A b l) with hco
  have hrel := sum_smul_expansion_eq_zero_of_sum_mul_eq_zero Y hT1 hT2 hT3 (Fin.cons h h' : Fin (d + 1) → Y.S.M)
    (Fin.cons 1 co : Fin (d + 1) → Y.Kj) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hco]
      push_cast
      rw [hβ]
      simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, one_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
      ring)
  rw [Fin.sum_univ_succ] at hrel
  simp only [Fin.cons_zero, Fin.cons_succ, hco] at hrel
  push_cast at hrel
  rw [one_smul, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hrel
  rw [hrel]
  simp only [neg_smul, neg_neg, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem exists_frame_of_coeffField_norm_surjective (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Y.Kj, ‖x‖ = r) :
    ∃ (d : ℕ) (h' : Fin d → Y.S.M) (A : Matrix (Fin d) (Fin d) Y.Kj)
      (γ : Fin (n - j) → Fin d → P), (∀ m b, ‖γ m b‖ ≤ 1) ∧
      (∀ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l)) ∧
      (∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (∑ l, (A b l : P) • Y.Hj.ex (h' l)) ≤ 1) := by
  classical
  have hc : ∀ m, ∃ c : Y.S.M →₀ P, (c.sum fun i a => a • Y.Hj.ex i) = X m := fun m =>
    (Finsupp.mem_span_range_iff_exists_finsupp).1 (Y.Hj.coord m)
  choose c hc using hc
  set T : Finset Y.S.M := Finset.univ.biUnion fun m => (c m).support with hT
  obtain ⟨d, h', A, hn1, hONF, hβ⟩ :=
    exists_orthonormal_combination_basis Y.Kj Y.Kj_sph honto T (fun h : Y.S.M => η h)
  choose! β hβ using hβ
  have hex : ∀ h ∈ T, Y.Hj.ex h = ∑ b, (β h b : P) • ∑ l, (A b l : P) • Y.Hj.ex (h' l) :=
    fun h hh => expansion_eq_sum_smul_of_eq_sum_mul Y hT1 hT2 hT3 h' A h (β h) (hβ h hh)
  set γ : Fin (n - j) → Fin d → P := fun m b => ∑ h ∈ (c m).support, c m h * (β h b : P) with hγ
  have hX : ∀ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l) := by
    intro m
    rw [← hc m, Finsupp.sum]
    rw [Finset.sum_congr rfl fun h hh => by
      rw [hex h (Finset.mem_biUnion.2 ⟨m, Finset.mem_univ _, hh⟩)]]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc]
  refine ⟨d, h', A, γ, ?_, hX, ?_⟩
  rotate_left
  · intro b
    obtain ⟨e, Ψ, hO, hΨ⟩ := Y.Hj_over
    rw [← supNorm_sum_smul_restrictToFiber_eq_expansion Y.S Y.Hj e Ψ hO hΨ]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => ?_
    exact (RootComponentDecomposition.norm_coeff_sum_smul_restrictToFiber_le Y hT1 hT2 hT3 h' (A b) I).trans (hn1 b).le
  · intro m b
    have horth : ∀ (yy : Fin d → Y.Kj) a,
        ‖yy a‖ ≤ ‖∑ b, (yy b : P) * ∑ l, (A b l : P) * η (h' l)‖ := fun yy a => hONF yy a
    have := Y.hull_matrix_compatible d h' A horth (γ m) b
    rwa [← hX m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X] at this

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence
