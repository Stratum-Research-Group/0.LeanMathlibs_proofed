import Desingularization.SemistableReduction.LevelSubgroups.FiberRestrictionSupNorm
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {d r : ℕ}

lemma sum_sum_ite_smul_eq_sum_smul (σ : Fin d → Fin r) (A : Fin d → Fin d → R) (μ : Fin d → R) (M : Fin r → V) :
    ∑ l, (∑ a, μ a * ∑ l', if σ l' = l then A a l' else 0) • M l =
      ∑ a, μ a • ∑ l', A a l' • M (σ l') := by
  simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => ?_
  simp only [mul_ite, mul_zero, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp

end

lemma map_smul_eq {τ : Type} {P Q : Type u} [CommRing P] [CommRing Q] (φ : P →+* Q) (a : P)
    (f : MvPowerSeries τ P) : map φ (a • f) = φ a • map φ f := by
  ext I
  simp [coeff_map, MvPowerSeries.coeff_smul]

section
variable {σ : Type} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q]

theorem supNorm_sum_smul_map_le_iff (ι : P →+* Q) (hι : ∀ x, ‖ι x‖ = ‖x‖) (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) {d : ℕ}
    (Z : Fin d → MvPowerSeries σ P) (hZ : ∀ b I, ‖coeff I (Z b)‖ ≤ 1)
    (hlow : ∀ (y : Fin d → P) a, ‖y a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • Z b)) (μ : Fin d → Q) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ a, μ a • map ι (Z a)) ≤ ρ ↔ ∀ a, ‖μ a‖ ≤ ρ := by
  constructor
  · intro h a
    exact (norm_le_supNorm_sum_smul_map ι hι hsph Z hZ hlow μ a).trans h
  · intro h
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ fun I => ?_
    simp only [map_sum, MvPowerSeries.coeff_smul, coeff_map]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun a _ => ?_
    rw [norm_mul, hι]
    calc ‖μ a‖ * ‖coeff I (Z a)‖ ≤ ‖μ a‖ * 1 := mul_le_mul_of_nonneg_left (hZ a I) (norm_nonneg _)
      _ ≤ ρ := by rw [mul_one]; exact h a

end
end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
