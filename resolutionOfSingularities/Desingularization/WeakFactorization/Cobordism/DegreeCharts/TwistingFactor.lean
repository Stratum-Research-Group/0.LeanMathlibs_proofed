import Desingularization.WeakFactorization.Cobordism.DegreeCharts.PowerIdealsPrincipal
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Cobordism.DegreeCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem exists_twisting_factor (H : _root_.Desingularization.WeakFactorization.BirationalCobordism.CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V)
    (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {d : ℕ} (hd : 0 < d) (a : Fin d → ℕ) (ha : ∀ l, a l ≤ a₀ + b₀ + 1) (g : Fin d → K)
    (hg : ∀ l, g l ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a l))) (hg0 : ∀ l, g l ≠ 0) {R₂ : Subalgebra k L}
    {R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec V) (oR2 : _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver F.embedding R₂ R)
    (uniq2 : ∀ R₀ ∈ Y, _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver F.embedding R₂ R₀ → R₀ = R) (hw : F.gradingElement ∈ R₂ ∨ F.gradingElement⁻¹ ∈ R₂) :
    ∃ σ : L, σ ≠ 0 ∧
      (∀ c ≤ a₀ + b₀ + 1, ∀ x ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R, F.embedding x * F.gradingElement ^ c * σ ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal F.embedding F.gradingElement Y J0 Jinf R₂) ∧
      ∀ T : Subalgebra k L, R₂ ≤ T →
        degreeChart F.embedding F.gradingElement V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) ≤ T →
        ∀ f ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal F.embedding F.gradingElement Y J0 Jinf R₂, f / (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩ * σ) ∈ T := by
  classical
  set i := F.embedding
  set z := F.gradingElement
  have hRY : R ∈ Y := hVY hR
  have hRT0 : R.map i ≤ R₂ := oR2.1
  have hzpow : ∀ (m : ℕ), z ^ ((-1 : ℤ) * (m : ℤ)) = z⁻¹ ^ m := fun m => by
    rw [neg_one_mul, zpow_neg, zpow_natCast, inv_pow]
  by_cases hz : z ∈ R₂
  · refine ⟨1, one_ne_zero, ?_, ?_⟩
    · intro c hc x hx
      simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal, Set.mem_ofPred_eq]
      left
      refine ⟨hz, ?_⟩
      apply Submodule.subset_span
      refine ⟨c, Set.mem_univ _, R, hRY, oR2, x, hx.1, ?_⟩
      rw [mul_one, one_mul, zpow_natCast]
    · intro T hT hA0 f hf
      have hf' := hf
      simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal, Set.mem_ofPred_eq] at hf'
      rcases hf' with ⟨-, hf'⟩ | ⟨hz', -⟩
      swap
      · exact absurd hz hz'
      refine Desingularization.WeakFactorization.Cobordism.DegreeCharts.div_mem_of_mem_spanIn hT ?_ hf'
      intro t ht
      simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.homogeneousGenerators, Set.mem_ofPred_eq] at ht
      obtain ⟨b, -, R0, hR0, hlo, g', hg', rfl⟩ := ht
      obtain rfl := uniq2 R0 hR0 hlo
      set c := min b a₀ with hc
      have hca : c ≤ a₀ + 1 := le_trans (min_le_right _ _) (Nat.le_succ _)
      have hcn : c ≤ (a₀ + b₀ + 1) := le_trans hca (by omega)
      have hgc : g' ∈ J0 c R0 := by
        rcases le_total b a₀ with h | h
        · rwa [hc, min_eq_left h]
        · rw [hc, min_eq_right h, ← H.generates_at_zero b h R0 hR0]
          exact hg'
      have hgi : g' ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R0 := by
        rw [levelIdeal_eq_zero_side H hca hR0]; exact hgc
      have hQ := ratio_mem_of_degreeChart_le H hV hVY a ha g hg hg0 ⟨0, hd⟩ hR hA0 (le_trans hRT0 hT) hcn hgi
      have hzT : z ∈ T := hT hz
      have hcb : c + (b - c) = b := Nat.add_sub_cancel' (min_le_left _ _)
      have key : i g' * z ^ ((1 : ℤ) * (b : ℤ)) / (i (g ⟨0, hd⟩) * z ^ a ⟨0, hd⟩ * 1)
          = i g' * z ^ c / (i (g ⟨0, hd⟩) * z ^ a ⟨0, hd⟩) * z ^ (b - c) := by
        rw [one_mul, zpow_natCast, mul_one]
        conv_lhs => rw [← hcb, pow_add]
        ring
      rw [key]
      exact T.mul_mem hQ (T.pow_mem hzT _)
  · have hz0 : z ≠ 0 := fun h => hz (h ▸ R₂.zero_mem)
    have hzi : z⁻¹ ∈ R₂ := hw.resolve_left hz
    refine ⟨z⁻¹ ^ (a₀ + b₀ + 1), pow_ne_zero _ (inv_ne_zero hz0), ?_, ?_⟩
    · intro c hc x hx
      simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal, Set.mem_ofPred_eq]
      right
      refine ⟨hz, ?_⟩
      apply Submodule.subset_span
      refine ⟨(a₀ + b₀ + 1) - c, Set.mem_univ _, R, hRY, oR2, x, hx.2, ?_⟩
      rw [hzpow]
      have hnc : a₀ + b₀ + 1 = c + (a₀ + b₀ + 1 - c) := (Nat.add_sub_cancel' hc).symm
      conv_lhs => rw [hnc, pow_add]
      rw [show i x * z ^ c * (z⁻¹ ^ c * z⁻¹ ^ (a₀ + b₀ + 1 - c)) = i x * (z ^ c * z⁻¹ ^ c) * z⁻¹ ^ (a₀ + b₀ + 1 - c) by ring,
        ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
    · intro T hT hA0 f hf
      have hf' := hf
      simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal, Set.mem_ofPred_eq] at hf'
      rcases hf' with ⟨hz', -⟩ | ⟨-, hf'⟩
      · exact absurd hz' hz
      refine Desingularization.WeakFactorization.Cobordism.DegreeCharts.div_mem_of_mem_spanIn hT ?_ hf'
      intro t ht
      simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.homogeneousGenerators, Set.mem_ofPred_eq] at ht
      obtain ⟨b, -, R0, hR0, hlo, g', hg', rfl⟩ := ht
      obtain rfl := uniq2 R0 hR0 hlo
      set b' := min b (b₀ + 1) with hb'
      have hb'n : b' ≤ (a₀ + b₀ + 1) := le_trans (min_le_right _ _) (by omega)
      set c := (a₀ + b₀ + 1) - b' with hc
      have hcn : c ≤ (a₀ + b₀ + 1) := Nat.sub_le _ _
      have hac : a₀ ≤ c := by omega
      have hnc : (a₀ + b₀ + 1) - c = b' := by omega
      have hgb : g' ∈ Jinf b' R0 := by
        rcases le_total b (b₀ + 1) with h | h
        · rwa [hb', min_eq_left h]
        · rw [hb', min_eq_right h, H.generates_at_infinity (b₀ + 1) (Nat.le_succ _) R0 hR0,
            ← H.generates_at_infinity b (by omega) R0 hR0]
          exact hg'
      have hgi : g' ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R0 := by
        rw [levelIdeal_eq_infinity_side H hac hcn hR0, hnc]; exact hgb
      have hQ := ratio_mem_of_degreeChart_le H hV hVY a ha g hg hg0 ⟨0, hd⟩ hR hA0 (le_trans hRT0 hT) hcn hgi
      have hziT : z⁻¹ ∈ T := hT hzi
      have hbb : b' + (b - b') = b := Nat.add_sub_cancel' (min_le_left _ _)
      have hcb : c + b' = (a₀ + b₀ + 1) := by omega
      have key : i g' * z ^ ((-1 : ℤ) * (b : ℤ)) / (i (g ⟨0, hd⟩) * z ^ a ⟨0, hd⟩ * z⁻¹ ^ (a₀ + b₀ + 1))
          = i g' * z ^ c / (i (g ⟨0, hd⟩) * z ^ a ⟨0, hd⟩) * z⁻¹ ^ (b - b') := by
        rw [hzpow]
        conv_lhs => rw [← hbb, ← hcb, pow_add, pow_add]
        have hzc : z ^ c * z⁻¹ ^ c = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
        calc i g' * (z⁻¹ ^ b' * z⁻¹ ^ (b - b')) / (i (g ⟨0, hd⟩) * z ^ a ⟨0, hd⟩ * (z⁻¹ ^ c * z⁻¹ ^ b'))
            = i g' * (z ^ c * z⁻¹ ^ c) * (z⁻¹ ^ b' * z⁻¹ ^ (b - b')) / (i (g ⟨0, hd⟩) * z ^ a ⟨0, hd⟩ * (z⁻¹ ^ c * z⁻¹ ^ b')) := by
              rw [hzc, mul_one]
          _ = i g' * z ^ c / (i (g ⟨0, hd⟩) * z ^ a ⟨0, hd⟩) * z⁻¹ ^ (b - b') := by
              have h1 : z⁻¹ ^ c ≠ 0 := pow_ne_zero _ (inv_ne_zero hz0)
              have h2 : z⁻¹ ^ b' ≠ 0 := pow_ne_zero _ (inv_ne_zero hz0)
              calc i g' * (z ^ c * z⁻¹ ^ c) * (z⁻¹ ^ b' * z⁻¹ ^ (b - b')) / (i (g ⟨0, hd⟩) * z ^ a ⟨0, hd⟩ * (z⁻¹ ^ c * z⁻¹ ^ b'))
                  = (i g' * z ^ c * z⁻¹ ^ (b - b')) * (z⁻¹ ^ c * z⁻¹ ^ b') / (i (g ⟨0, hd⟩) * z ^ a ⟨0, hd⟩ * (z⁻¹ ^ c * z⁻¹ ^ b')) := by ring
                _ = i g' * z ^ c * z⁻¹ ^ (b - b') / (i (g ⟨0, hd⟩) * z ^ a ⟨0, hd⟩) := mul_div_mul_right _ _ (mul_ne_zero h1 h2)
                _ = i g' * z ^ c / (i (g ⟨0, hd⟩) * z ^ a ⟨0, hd⟩) * z⁻¹ ^ (b - b') := by ring
      rw [key]
      exact T.mul_mem hQ (T.pow_mem hziT _)

end Desingularization.WeakFactorization.Cobordism.DegreeCharts
