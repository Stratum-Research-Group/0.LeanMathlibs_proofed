import Desingularization.LogResolution.PurelyInseparableApproximation.FrobeniusPowerCoeff
universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {β τ : Type*} [Fintype β] [DecidableEq β]
  [Fintype τ] [DecidableEq τ]

noncomputable def rowDet (u : τ → β → P) (σ : β → τ) : P := (Matrix.of fun J => u (σ J)).det

lemma rowDet_update (u : τ → β → P) (σ : β → τ) (J : β) (t : τ) :
    rowDet u (Function.update σ J t) = ((Matrix.of fun J => u (σ J)).updateRow J (u t)).det := by
  unfold rowDet
  congr 1
  ext a b
  by_cases h : a = J
  · subst h
    simp [Matrix.updateRow_self]
  · simp [Matrix.updateRow_ne h, Function.update_of_ne h]

lemma det_updateRow_sum (M : Matrix β β P) (J : β) {ι : Type*} (s : Finset ι) (g : ι → β → P) :
    (M.updateRow J (∑ i ∈ s, g i)).det = ∑ i ∈ s, (M.updateRow J (g i)).det := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have : M.updateRow J 0 = M.updateRow J ((0 : P) • (0 : β → P)) := by simp
    rw [this, Matrix.det_updateRow_smul, zero_mul]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Matrix.det_updateRow_add, ih, Finset.sum_insert has]

lemma exists_rowDet_ne_zero (u : τ → β → P) (γ : β → τ → P) (hsum : ∀ I, ∑ t, γ I t • u t = Pi.single I 1) :
    ∃ σ, rowDet u σ ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have h1 : (Matrix.of fun I => ∑ t, γ I t • u t).det = 1 := by
    have : (Matrix.of fun I => ∑ t, γ I t • u t) = 1 := by
      ext I K
      simp only [Matrix.of_apply, hsum, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, Matrix.det_one]
  have h2 : (Matrix.of fun I => ∑ t, γ I t • u t).det = 0 := by
    have e := MultilinearMap.map_sum
      ((Matrix.detRowAlternating (n := β) (R := P)) : MultilinearMap (RingHom.id P) (fun _ : β => β → P) P)
      (fun I t => γ I t • u t)
    change Matrix.det (fun I => ∑ t, γ I t • u t)
      = ∑ r : β → τ, Matrix.det (fun I => γ I (r I) • u (r I)) at e
    rw [show (Matrix.of fun I => ∑ t, γ I t • u t) = (fun I => ∑ t, γ I t • u t) from rfl, e]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have := (Matrix.detRowAlternating (n := β) (R := P)).map_smul_univ (fun I => γ I (σ I))
      (fun I => u (σ I))
    change Matrix.det (fun I => γ I (σ I) • u (σ I)) = (∏ I, γ I (σ I)) • rowDet u σ at this
    rw [this, h σ, smul_zero]
  rw [h1] at h2
  exact one_ne_zero h2

theorem exists_norm_le_norm_sum_smul_rows (u : τ → β → P) (γ : β → τ → P) (hγ : ∀ I t, ‖γ I t‖ ≤ 1)
    (hsum : ∀ I, ∑ t, γ I t • u t = Pi.single I 1) :
    ∃ σ : β → τ, ∀ Z : β → P, ∀ J, ‖Z J‖ ≤ ‖∑ J', Z J' • u (σ J')‖ := by
  classical
  obtain ⟨σ₀, h0⟩ := exists_rowDet_ne_zero u γ hsum
  obtain ⟨σ, -, hσ⟩ := Set.Finite.exists_maximalFor (fun σ => ‖rowDet u σ‖) Set.univ Set.finite_univ
    ⟨σ₀, trivial⟩
  have hmax : ∀ σ', ‖rowDet u σ'‖ ≤ ‖rowDet u σ‖ := fun σ' => by
    rcases le_total ‖rowDet u σ'‖ ‖rowDet u σ‖ with h | h
    · exact h
    · exact hσ trivial h
  have hpos : 0 < ‖rowDet u σ‖ := lt_of_lt_of_le (norm_pos_iff.2 h0) (hmax σ₀)
  refine ⟨σ, fun Z J => ?_⟩
  set M : Matrix β β P := Matrix.of fun J => u (σ J) with hM
  set w := ∑ J', Z J' • u (σ J') with hw
  have e1 : (M.updateRow J w).det = Z J * rowDet u σ := by
    have := Matrix.det_updateRow_sum M J Z
    rw [smul_eq_mul] at this
    exact this
  have hw2 : w = ∑ I, ∑ t, (w I * γ I t) • u t := by
    conv_lhs => rw [show w = ∑ I, w I • Pi.single I (1 : P) by
      ext K; simp [Finset.sum_apply, Pi.single_apply]]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← hsum I, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [smul_smul]
  have e2 : (M.updateRow J w).det = ∑ I, ∑ t, (w I * γ I t) * rowDet u (Function.update σ J t) := by
    rw [congrArg (fun v => (M.updateRow J v).det) hw2]
    rw [det_updateRow_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [det_updateRow_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.det_updateRow_smul, rowDet_update]
  have hb : ‖(M.updateRow J w).det‖ ≤ ‖w‖ * ‖rowDet u σ‖ := by
    rw [e2]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
    rw [norm_mul, norm_mul]
    have h1 := norm_le_pi_norm w I
    have h2 := hγ I t
    have h3 := hmax (Function.update σ J t)
    calc ‖w I‖ * ‖γ I t‖ * ‖rowDet u (Function.update σ J t)‖ ≤ ‖w‖ * 1 * ‖rowDet u σ‖ := by gcongr
      _ = _ := by ring
  rw [e1, norm_mul] at hb
  exact le_of_mul_le_mul_right hb hpos
end

end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
