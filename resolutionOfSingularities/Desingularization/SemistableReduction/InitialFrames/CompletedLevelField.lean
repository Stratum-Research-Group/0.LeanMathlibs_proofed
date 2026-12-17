import Desingularization.SemistableReduction.InitialFrames.LevelCoordDisplacement
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : DiscQuotientKind} [CharP k p] [Fact p.Prime] {Y : LevelData p η t j hj κ}

lemma pow_mem_completedLevelField_of_mem_ambientField (hM : ∀ h : Y.S.M, η h ∈ Y.KKj) {x : P} (hx : x ∈ Y.T.KK) :
    x ^ p ^ Y.S.a ∈ Y.KKj := by
  have := charP_of_algebra (k := k) (p := p) P
  have hp : p ^ Y.S.a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  let F : Subfield P :=
    { carrier := {x | x ^ p ^ Y.S.a ∈ Y.KKj}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, mul_pow] at *; exact mul_mem ha hb
      one_mem' := by simp only [Set.mem_ofPred_eq, one_pow]; exact one_mem _
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [add_pow_char_pow]; exact add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq]; rw [zero_pow hp]; exact zero_mem _
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *; rw [neg_pow]
        exact mul_mem (pow_mem (neg_mem (one_mem _)) _) ha
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at *; rw [inv_pow]; exact inv_mem ha }
  have hle : Y.T.KK ≤ F := by
    rw [Y.KK_eq]
    refine sup_le (fun y hy => pow_mem hy _) ?_
    intro y hy
    obtain ⟨h, rfl⟩ := (AlgHom.mem_fieldRange).1 hy
    show (η h) ^ p ^ Y.S.a ∈ Y.KKj
    rw [← map_pow]
    exact hM ⟨h ^ p ^ Y.S.a, Y.S.pow_mem h⟩
  exact hle hx

lemma norm_algEquiv_sub_le_rpow_mul_of_mem_ambientField (hM : ∀ h : Y.S.M, η h ∈ Y.KKj) (E : BigIsometricExtension k P) (ψ : Y.KKj →+* E.Q) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hψ : ∀ y, ‖ψ y - E.i y‖ ≤ ρ * ‖y‖) (g : E.Q ≃ₐ[k] E.Q) (hg : ∀ y : Y.KKj, g (E.i y) = ψ y)
    {x : P} (hx : x ∈ Y.T.KK) :
    ‖g (E.i x) - E.i x‖ ≤ ρ ^ (1 / ((p ^ Y.S.a : ℕ) : ℝ)) * ‖x‖ := by
  have := charP_of_algebra (k := k) (p := p) E.Q
  have hq := pow_mem_completedLevelField_of_mem_ambientField hM hx
  apply le_rpow_one_div_mul_of_pow_le_mul_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (norm_nonneg _) hρ0
  rw [← norm_pow, sub_pow_char_pow, ← map_pow, ← map_pow]
  have e : g (E.i (x ^ p ^ Y.S.a)) = ψ ⟨_, hq⟩ := hg ⟨_, hq⟩
  rw [e, ← norm_pow]
  exact hψ _

end
end Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation
