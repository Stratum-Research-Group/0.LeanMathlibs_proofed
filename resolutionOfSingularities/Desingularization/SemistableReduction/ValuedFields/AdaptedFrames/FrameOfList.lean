import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FrameBasis
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind} (Y : ChartDatum p η t j hj κ)
  (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
  (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include hT1 hT2 hT3

lemma lift_linearCombination {d : ℕ} (h' : Fin d → Y.S.M) (A : Matrix (Fin d) (Fin d) Y.Kj) (h : Y.S.M)
    (β : Fin d → Y.Kj) (hβ : η h = ∑ b, (β b : P) * ∑ l, (A b l : P) * η (h' l)) :
    Y.Hj.ex h = ∑ b, (β b : P) • ∑ l, (A b l : P) • Y.Hj.ex (h' l) := by
  set co : Fin d → Y.Kj := fun l => -(∑ b, β b * A b l) with hco
  have hrel := lift_rel Y hT1 hT2 hT3 (Fin.cons h h' : Fin (d + 1) → Y.S.M)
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

theorem frame_ofList (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Y.Kj, ‖x‖ = r) :
    ∃ (d : ℕ) (h' : Fin d → Y.S.M) (A : Matrix (Fin d) (Fin d) Y.Kj)
      (γ : Fin (n - j) → Fin d → P), (∀ m b, ‖γ m b‖ ≤ 1) ∧
      (∀ m, (X m : series (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l)) ∧
      (∀ b, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ l, (A b l : P) • Y.Hj.ex (h' l)) ≤ 1) := by
  classical
  have hc : ∀ m, ∃ c : Y.S.M →₀ P, (c.sum fun i a => a • Y.Hj.ex i) = X m := fun m =>
    (Finsupp.mem_span_range_iff_exists_finsupp).1 (Y.Hj.coord m)
  choose c hc using hc
  set T : Finset Y.S.M := Finset.univ.biUnion fun m => (c m).support with hT
  obtain ⟨d, h', A, hn1, hONF, hβ⟩ :=
    exists_frame_basis Y.Kj Y.Kj_sph honto T (fun h : Y.S.M => η h)
  choose! β hβ using hβ
  have hex : ∀ h ∈ T, Y.Hj.ex h = ∑ b, (β h b : P) • ∑ l, (A b l : P) • Y.Hj.ex (h' l) :=
    fun h hh => lift_linearCombination Y hT1 hT2 hT3 h' A h (β h) (hβ h hh)
  set γ : Fin (n - j) → Fin d → P := fun m b => ∑ h ∈ (c m).support, c m h * (β h b : P) with hγ
  have hX : ∀ m, (X m : series (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l) := by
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
    rw [← hull_supNorm Y.S Y.Hj e Ψ hO hΨ]
    refine supNorm_le zero_le_one fun I => ?_
    exact (FiberCoefficients.coeff_fiber_linearCombination_le Y hT1 hT2 hT3 h' (A b) I).trans (hn1 b).le
  · intro m b
    have horth : ∀ (yy : Fin d → Y.Kj) a,
        ‖yy a‖ ≤ ‖∑ b, (yy b : P) * ∑ l, (A b l : P) * η (h' l)‖ := fun yy a => hONF yy a
    have := Y.divisor_isCartier d h' A horth (γ m) b
    rwa [← hX m, supNorm_X] at this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
