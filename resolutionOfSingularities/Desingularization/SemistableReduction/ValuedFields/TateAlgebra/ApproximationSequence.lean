import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ExactnessCondition
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BestApproximation
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' P₀ : Subfield P)

def GeneratorCondition {M : ℕ} (v : Fin M → P) : Prop :=
  ∃ A : Matrix (Fin M) (Fin M) P, (∀ a l, A a l ∈ K') ∧ (∀ a, A a a ∈ P₀ ∧ A a a ≠ 0) ∧
    (∀ a l, a < l → A a l = 0) ∧ (∀ a, ‖∑ l, A a l * v l‖ ≤ 1) ∧
    ∀ c : Fin M → P, (∀ a, c a ∈ K') → ∀ a, ‖c a‖ ≤ ‖∑ b, c b * ∑ l, A b l * v l‖

def InductiveHypothesis {M : ℕ} (v : Fin M → P) : Prop :=
  ∀ g : Fin M → P, (∀ i, g i ∈ K') → ∑ i, g i * v i = 0 → ∀ i, g i = 0

lemma exists_best_approximation (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K') {M : ℕ} (x : Fin M → P) (z : P) :
    ∃ c : Fin M → K', ∀ c' : Fin M → K', ‖z - ∑ i, (c i : P) * x i‖ ≤ ‖z - ∑ i, (c' i : P) * x i‖ := by
  obtain ⟨c, hc⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.BestApproximation.isBestApproximation K' hsph M (fun b => fun _ : Fin 1 => x b) (fun _ => z)
  refine ⟨c, fun c' => ?_⟩
  have e : ∀ c'' : Fin M → K', ((fun _ : Fin 1 => z) - ∑ i, (c'' i : P) • fun _ : Fin 1 => x i) =
      fun _ : Fin 1 => z - ∑ i, (c'' i : P) * x i := fun c'' => by
    funext t; simp [Finset.sum_apply]
  have := hc c'
  rwa [e, e, pi_norm_const, pi_norm_const] at this

lemma approximationSequence_zero (v : Fin 0 → P) : GeneratorCondition K' P₀ v :=
  ⟨0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
    fun _ _ a => Fin.elim0 a⟩

variable {K' P₀}

lemma approximationSequence_succ (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K') (hle : P₀ ≤ K')
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P₀, ‖x‖ = r) {M : ℕ} (v : Fin (M + 1) → P)
    (hind : InductiveHypothesis K' v) (hIH : GeneratorCondition K' P₀ (fun i => v i.castSucc)) : GeneratorCondition K' P₀ v := by
  classical
  obtain ⟨A, hAm, hAd, hAt, hAle, hAo⟩ := hIH
  set x : Fin M → P := fun b => ∑ l, A b l * v l.castSucc with hx
  set z := v (Fin.last M)
  obtain ⟨cs, hcs⟩ := exists_best_approximation K' hsph x z
  set d := ‖z - ∑ i, (cs i : P) * x i‖
  have hd : 0 < d := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    have h0' : z - ∑ i, (cs i : P) * x i = 0 := norm_eq_zero.1 h0.symm
    have := hind (seminorm (fun l => -∑ b, (cs b : P) * A b l) 1) (fun i => ?_) ?_ (Fin.last M)
    · simp at this
    · refine Fin.lastCases ?_ (fun l => ?_) i
      · rw [partialSum_last]; exact K'.one_mem
      · rw [partialSum_cons]
        exact K'.neg_mem (K'.sum_mem fun b _ => K'.mul_mem (cs b).2 (hAm b l))
    · rw [Fin.sum_univ_castSucc]
      simp only [partialSum_cons, partialSum_last, one_mul]
      rw [← h0']
      simp only [hx, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
      abel
  obtain ⟨π, hπ, hπn⟩ := honto d⁻¹ (inv_nonneg.2 hd.le)
  have hπ0 : π ≠ 0 := fun h => by rw [h, norm_zero] at hπn; exact (inv_pos.2 hd).ne' hπn.symm
  set row : Fin M → P := fun l => -(π * ∑ b, (cs b : P) * A b l)
  set A' : Matrix (Fin (M + 1)) (Fin (M + 1)) P := seminorm (fun a => seminorm (A a) 0) (seminorm row π)
  have hx'cs : ∀ a, ∑ l, A' a.castSucc l * v l = x a := fun a => by
    rw [Fin.sum_univ_castSucc]; simp [A', hx]
  have hx'last : ∑ l, A' (Fin.last M) l * v l = π * (z - ∑ i, (cs i : P) * x i) := by
    rw [Fin.sum_univ_castSucc]
    simp only [A', partialSum_last, partialSum_cons, row, hx, z, mul_sub, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
    abel
  have hnlast : ‖∑ l, A' (Fin.last M) l * v l‖ = 1 := by
    rw [hx'last, norm_mul, hπn, inv_mul_cancel₀ hd.ne']
  refine ⟨A', fun a l => ?_, fun a => ?_, fun a l hal => ?_, fun a => ?_, fun c hc a => ?_⟩
  · refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun l => ?_) l
    · simp only [A', partialSum_last]; exact hle hπ
    · simp only [A', partialSum_last, partialSum_cons, row]
      exact K'.neg_mem (K'.mul_mem (hle hπ) (K'.sum_mem fun b _ => K'.mul_mem (cs b).2 (hAm b l)))
    · simp only [A', partialSum_last, partialSum_cons]; exact K'.zero_mem
    · simp only [A', partialSum_cons]; exact hAm a l
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · simp only [A', partialSum_last]; exact ⟨hπ, hπ0⟩
    · simp only [A', partialSum_cons]; exact hAd a
  · revert hal
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun l => ?_) l
    · intro h; exact absurd h (lt_irrefl _)
    · intro h; exact absurd h (not_lt.2 (Fin.le_last _))
    · intro _; simp [A']
    · intro h; simp only [A', partialSum_cons]; exact hAt a l (Fin.castSucc_lt_castSucc_iff.1 h)
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · rw [hnlast]
    · rw [hx'cs]; exact hAle a
  · set γ := c (Fin.last M)
    set c₀ : Fin M → P := fun b => c b.castSucc
    set tot := ∑ b, c b * ∑ l, A' b l * v l
    have htot : tot = ∑ b, c₀ b * x b + γ * (π * (z - ∑ i, (cs i : P) * x i)) := by
      simp only [tot]; rw [Fin.sum_univ_castSucc]; simp only [hx'cs, hx'last, c₀, γ]
    have hA : ‖γ‖ ≤ ‖tot‖ := by
      by_cases hγ : γ = 0
      · rw [hγ, norm_zero]; exact norm_nonneg _
      · have hmem : ∀ i, (cs i : P) - c₀ i / (γ * π) ∈ K' := fun i =>
          K'.sub_mem (cs i).2 (K'.div_mem (hc _) (K'.mul_mem (hc _) (hle hπ)))
        have hmin := hcs (fun i => ⟨_, hmem i⟩)
        have e : tot = (γ * π) * (z - ∑ i, ((cs i : P) - c₀ i / (γ * π)) * x i) := by
          rw [htot]
          simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
          have : ∀ i, γ * π * (c₀ i / (γ * π) * x i) = c₀ i * x i := fun i => by
            field_simp
          simp only [this]; ring
        rw [e, norm_mul, norm_mul, hπn]
        calc ‖γ‖ = ‖γ‖ * d⁻¹ * d := by field_simp
          _ ≤ ‖γ‖ * d⁻¹ * ‖z - ∑ i, ((cs i : P) - c₀ i / (γ * π)) * x i‖ := by gcongr
    refine Fin.lastCases ?_ (fun a => ?_) a
    · exact hA
    · have h1 := hAo c₀ (fun b => hc _) a
      have e : ∑ b, c₀ b * x b = tot + -(γ * (π * (z - ∑ i, (cs i : P) * x i))) := by rw [htot]; ring
      have h2 : ‖∑ b, c₀ b * x b‖ ≤ ‖tot‖ := by
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
        rw [norm_neg, norm_mul, ← hx'last, hnlast, mul_one]; exact hA
      exact h1.trans h2

theorem approximationSequence_spec (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K') (hle : P₀ ≤ K')
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P₀, ‖x‖ = r) {M : ℕ} (v : Fin M → P) (hind : InductiveHypothesis K' v) :
    GeneratorCondition K' P₀ v := by
  induction M with
  | zero => exact approximationSequence_zero K' P₀ v
  | succ M ih =>
    refine approximationSequence_succ hsph hle honto v hind (ih _ fun g hg h0 i => ?_)
    have := hind (seminorm g 0) (fun i => Fin.lastCases (by simpa using K'.zero_mem) (fun i => by simpa using hg i) i)
      (by rw [Fin.sum_univ_castSucc]; simpa using h0) i.castSucc
    simpa using this

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation
