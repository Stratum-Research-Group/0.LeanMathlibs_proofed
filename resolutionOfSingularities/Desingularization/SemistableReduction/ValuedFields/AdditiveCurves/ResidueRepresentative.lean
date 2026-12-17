import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.UnitBall
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}

lemma norm_sub_le (a b : M) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

lemma norm_sum_lt_one {ι : Type*} (S : Finset ι) (f : ι → M) (hf : ∀ i ∈ S, ‖f i‖ < 1) :
    ‖∑ i ∈ S, f i‖ < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hf i (Finset.mem_insert_self i S)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma exists_common_denominator_of_finset {r : ℕ} (σ : Fin r → M) (hσ : ∀ i, MemBaseField K' s (σ i)) :
    ∃ (a : Fin r → MvPolynomial (Fin e) K') (h : MvPolynomial (Fin e) K'),
      ‖aeval s h‖ = 1 ∧ ∀ i, σ i = aeval s (a i) / aeval s h := by
  classical
  choose a h hh hσ using hσ
  have hP : ∀ T : Finset (Fin r), ‖aeval s (∏ j ∈ T, h j)‖ = 1 := by
    intro T; rw [map_prod, norm_prod]; exact Finset.prod_eq_one (fun j _ => hh j)
  refine ⟨fun i => a i * ∏ j ∈ Finset.univ.erase i, h j, ∏ j, h j, hP _, fun i => ?_⟩
  rw [hσ i, ← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i), map_mul, map_mul,
    mul_div_mul_right _ _ (eval_ne_zero (hP _))]

variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}

lemma orthonormal_polynomial (hβ : BasisData K' K1 s β) (H : GeneratorSystem K' s) (a : Fin r → MvPolynomial (Fin e) K')
    (i : Fin r) : ‖aeval s (a i)‖ ≤ ‖∑ i', β i' * aeval s (a i')‖ :=
  eval_le K' s H.hs1 (a i) (norm_nonneg _) (fun I => hβ.2.1 a i I)

lemma orthonormal_residueLift (hβ : BasisData K' K1 s β) (H : GeneratorSystem K' s) (σ : Fin r → M) (hσ : ∀ i, MemBaseField K' s (σ i))
    (i : Fin r) : ‖σ i‖ ≤ ‖∑ i', β i' * σ i'‖ := by
  obtain ⟨a, h, hh, ha⟩ := exists_common_denominator_of_finset σ hσ
  have : ∑ i', β i' * σ i' = (∑ i', β i' * aeval s (a i')) / aeval s h := by
    rw [Finset.sum_div]; congr 1; ext i'; rw [ha i', mul_div_assoc]
  rw [this, ha i, norm_div, norm_div, hh, div_one, div_one]
  exact orthonormal_polynomial hβ H a i

lemma MemScalars.mem_residueLift {x : M} (hx : MemScalars K' s x) : MemBaseField K' s x := by
  obtain ⟨a, h, -, hh, rfl⟩ := hx; exact ⟨a, h, hh, rfl⟩

lemma GeneratorSystem.mem_unitBall_of_mem_residueLift (H : GeneratorSystem K' s) {x : M} (hx : MemBaseField K' s x) (h1 : ‖x‖ ≤ 1) : MemScalars K' s x := by
  obtain ⟨a, h, hh, rfl⟩ := hx
  refine ⟨a, h, H.isIntegralPolynomial_of_mem_unitBall a ?_, hh, rfl⟩
  rw [norm_div, hh, div_one] at h1; exact h1

variable (K' s β) in
def representative (x : M) (y : Fin r → FunctionField K' e) : Prop :=
  ∃ σ : Fin r → M, (∀ i, MemScalars K' s (σ i) ∧ radius K' s (σ i) = y i) ∧ ‖x - ∑ i, β i * σ i‖ < 1

lemma isRepresentative_exact {σ : Fin r → M} (hσ : ∀ i, MemScalars K' s (σ i)) :
    representative K' s β (∑ i, β i * σ i) (fun i => radius K' s (σ i)) :=
  ⟨σ, fun i => ⟨hσ i, rfl⟩, by simp⟩

lemma isRepresentative_of_isClose {x x' : M} {y : Fin r → FunctionField K' e} (hx : representative K' s β x y) (h : ‖x' - x‖ < 1) :
    representative K' s β x' y := by
  obtain ⟨σ, hσ, hn⟩ := hx
  refine ⟨σ, hσ, ?_⟩
  rw [show x' - ∑ i, β i * σ i = (x' - x) + (x - ∑ i, β i * σ i) by ring]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h hn)

lemma GeneratorSystem.isRepresentative_of_norm_lt (H : GeneratorSystem K' s) {x : M} (hx : ‖x‖ < 1) : representative K' s β x 0 :=
  ⟨0, fun _ => ⟨H.mem_unitBall_zero.1, H.mem_unitBall_zero.2⟩, by simpa using hx⟩

set_option maxHeartbeats 600000 in
lemma GeneratorSystem.isRepresentative_add (H : GeneratorSystem K' s) {x x' : M} {y y' : Fin r → FunctionField K' e} (hx : representative K' s β x y)
    (hx' : representative K' s β x' y') : representative K' s β (x + x') (y + y') := by
  obtain ⟨σ, hσ, hn⟩ := hx; obtain ⟨σ', hσ', hn'⟩ := hx'
  refine ⟨σ + σ', fun i => ?_, ?_⟩
  · have := H.mem_unitBall_add (hσ i).1 (hσ' i).1
    exact ⟨this.1, by rw [Pi.add_apply, this.2, (hσ i).2, (hσ' i).2, Pi.add_apply]⟩
  · have : x + x' - ∑ i, β i * (σ + σ') i = (x - ∑ i, β i * σ i) + (x' - ∑ i, β i * σ' i) := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
    rw [this]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hn hn')

lemma GeneratorSystem.isRepresentative_sum (H : GeneratorSystem K' s) {ι : Type*} (S : Finset ι) (f : ι → M) (g : ι → Fin r → FunctionField K' e)
    (hf : ∀ k ∈ S, representative K' s β (f k) (g k)) : representative K' s β (∑ k ∈ S, f k) (∑ k ∈ S, g k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using H.isRepresentative_of_norm_lt (β := β) (x := 0) (by simp)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact H.isRepresentative_add (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma GeneratorSystem.isRepresentative_mul_left (H : GeneratorSystem K' s) {c x : M} {y : Fin r → FunctionField K' e}
    (hc : MemScalars K' s c) (hx : representative K' s β x y) :
    representative K' s β (c * x) (fun i => radius K' s c * y i) := by
  obtain ⟨σ, hσ, hn⟩ := hx
  refine ⟨fun i => c * σ i, fun i => ?_, ?_⟩
  · have := H.mem_unitBall_mul hc (hσ i).1
    exact ⟨this.1, by rw [this.2, (hσ i).2]⟩
  · have : c * x - ∑ i, β i * (c * σ i) = c * (x - ∑ i, β i * σ i) := by
      rw [mul_sub, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _; ring
    rw [this, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (H.norm_le_one_of_mem_unitBall hc)) hn

lemma GeneratorSystem.isRepresentative_unique (H : GeneratorSystem K' s) (hβ : BasisData K' K1 s β) {x : M} {y y' : Fin r → FunctionField K' e}
    (hx : representative K' s β x y) (hx' : representative K' s β x y') : y = y' := by
  obtain ⟨σ, hσ, hn⟩ := hx; obtain ⟨σ', hσ', hn'⟩ := hx'
  have hd : ∀ i, MemScalars K' s (σ i - σ' i) := fun i => (H.mem_unitBall_sub (hσ i).1 (hσ' i).1).1
  have hsum : ‖∑ i, β i * (σ i - σ' i)‖ < 1 := by
    have : ∑ i, β i * (σ i - σ' i) = (x - ∑ i, β i * σ' i) - (x - ∑ i, β i * σ i) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [this]
    exact lt_of_le_of_lt (norm_sub_le _ _) (max_lt hn' hn)
  funext i
  have h1 := lt_of_le_of_lt (orthonormal_residueLift hβ H (fun i => σ i - σ' i) (fun i => (hd i).mem_residueLift) i) hsum
  have h2 := (H.residueProj_eq_zero_iff (hd i)).2 h1
  rw [(H.mem_unitBall_sub (hσ i).1 (hσ' i).1).2, sub_eq_zero, (hσ i).2, (hσ' i).2] at h2
  exact h2

lemma GeneratorSystem.isRepresentative_of_norm_sub_lt (H : GeneratorSystem K' s) (hβ : BasisData K' K1 s β) {x x' : M} {y : Fin r → FunctionField K' e}
    (hx : representative K' s β x y) (hx' : representative K' s β x' y) : ‖x - x'‖ < 1 := by
  obtain ⟨σ, hσ, hn⟩ := hx; obtain ⟨σ', hσ', hn'⟩ := hx'
  have hd : ∀ i, MemScalars K' s (σ i - σ' i) := fun i => (H.mem_unitBall_sub (hσ i).1 (hσ' i).1).1
  have hz : ∀ i, ‖σ i - σ' i‖ < 1 := fun i => by
    rw [← H.residueProj_eq_zero_iff (hd i), (H.mem_unitBall_sub (hσ i).1 (hσ' i).1).2, (hσ i).2, (hσ' i).2, sub_self]
  have hs : ‖∑ i, β i * (σ i - σ' i)‖ < 1 := by
    apply norm_sum_lt_one; intro i _; rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hβ.1 i).2) (hz i)
  have : x - x' = (x - ∑ i, β i * σ i) - (x' - ∑ i, β i * σ' i) + ∑ i, β i * (σ i - σ' i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [this]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hs)
  exact lt_of_le_of_lt (norm_sub_le _ _) (max_lt hn hn')

lemma GeneratorSystem.isRepresentative_zero_iff (H : GeneratorSystem K' s) (hβ : BasisData K' K1 s β) {x : M} :
    representative K' s β x 0 ↔ ‖x‖ < 1 := by
  constructor
  · intro hx
    have := H.isRepresentative_of_norm_sub_lt hβ hx (H.isRepresentative_of_norm_lt (β := β) (x := 0) (by simp))
    simpa using this
  · exact H.isRepresentative_of_norm_lt

lemma GeneratorSystem.isRepresentative_exists_of_norm_le_one (H : GeneratorSystem K' s) (hβ : BasisData K' K1 s β) {x : M} (hx : x ∈ K1)
    (h1 : ‖x‖ ≤ 1) : ∃ y, representative K' s β x y := by
  obtain ⟨a, h, hh, hn⟩ := hβ.2.2 x hx 1 one_pos
  set σ : Fin r → M := fun i => aeval s (a i) / aeval s h with hσd
  have hsum : ∑ i, β i * aeval s (a i) / aeval s h = ∑ i, β i * σ i := by
    apply Finset.sum_congr rfl; intro i _; rw [hσd, mul_div_assoc]
  rw [hsum] at hn
  have hK : ∀ i, MemBaseField K' s (σ i) := fun i => ⟨a i, h, hh, rfl⟩
  have hS : ‖∑ i, β i * σ i‖ ≤ 1 := by
    rw [show ∑ i, β i * σ i = x - (x - ∑ i, β i * σ i) by ring]
    exact (norm_sub_le _ _).trans (max_le h1 hn.le)
  have hI : ∀ i, MemScalars K' s (σ i) := fun i => H.mem_unitBall_of_mem_residueLift (hK i) ((orthonormal_residueLift hβ H σ hK i).trans hS)
  exact ⟨_, σ, fun i => ⟨hI i, rfl⟩, hn⟩

lemma GeneratorSystem.isRepresentative_exists (H : GeneratorSystem K' s) (hβ : BasisData K' K1 s β)
    (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) {x : M} (h1 : ‖x‖ ≤ 1) :
    ∃ y, representative K' s β x y := by
  by_cases h0 : x = 0
  · exact ⟨0, H.isRepresentative_of_norm_lt (by rw [h0, norm_zero]; exact one_pos)⟩
  obtain ⟨c, hc, hlt⟩ := himm x h0
  have hc1 : ‖c‖ ≤ 1 := by
    rw [show c = x - (x - c) by ring]
    exact (norm_sub_le _ _).trans (max_le h1 (hlt.le.trans h1))
  obtain ⟨y, hy⟩ := H.isRepresentative_exists_of_norm_le_one hβ hc hc1
  exact ⟨y, isRepresentative_of_isClose hy (lt_of_lt_of_le hlt h1)⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers
