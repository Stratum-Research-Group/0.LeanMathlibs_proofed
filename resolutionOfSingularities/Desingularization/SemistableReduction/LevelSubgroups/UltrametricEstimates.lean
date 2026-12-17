import Desingularization.SemistableReduction.LevelSubgroups.RestrictedPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_add_lt_of_lt {a b : P} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a + b‖ < r :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)

lemma norm_sub_lt_of_norm_lt {a b : P} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a - b‖ < r := by
  rw [sub_eq_add_neg]
  exact norm_add_lt_of_lt ha (by rwa [norm_neg])

lemma norm_add_le_of_le {a b : P} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ha hb)

lemma norm_sub_le_of_norm_le {a b : P} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact norm_add_le_of_le ha (by rwa [norm_neg])

lemma norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → P) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_lt_of_lt (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_mul_sub_mul_le {a b a' b' : P} {r : ℝ} (h1 : ‖a - a'‖ * ‖b‖ ≤ r) (h2 : ‖a'‖ * ‖b - b'‖ ≤ r) :
    ‖a * b - a' * b'‖ ≤ r := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  exact norm_add_le_of_le (by rwa [norm_mul]) (by rwa [norm_mul])

lemma norm_pow_sub_pow_le {a b : P} {δ : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ ≤ δ)
    (hδ : 0 ≤ δ) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ δ := by
  induction n with
  | zero => simpa using hδ
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine norm_mul_sub_mul_le ?_ ?_
    · exact le_trans (mul_le_of_le_one_right (norm_nonneg _) ha) ih
    · rw [norm_pow]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)) hab

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {A B : ι → P} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1) (hAB : ∀ i, ‖A i - B i‖ ≤ δ) :
    ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine norm_mul_sub_mul_le ?_ ?_
    · refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hAB a)
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hA i
    · exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hB a)) ih

lemma norm_finsuppProd_pow_sub_le {r : ℕ} {u w : Fin r → P} {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ ν, ‖u ν‖ ≤ 1)
    (hw : ∀ ν, ‖w ν‖ ≤ 1) (huw : ∀ ν, ‖u ν - w ν‖ ≤ δ) (I : Fin r →₀ ℕ) :
    ‖(I.prod fun m e => u m ^ e) - I.prod fun m e => w m ^ e‖ ≤ δ := by
  unfold Finsupp.prod
  exact norm_prod_sub_prod_le _ hδ
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu i))
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw i))
    (fun i => norm_pow_sub_pow_le (hu i) (hw i) (huw i) hδ _)

lemma norm_finsuppProd_pow_le_one {r : ℕ} {u : Fin r → P} (hu : ∀ ν, ‖u ν‖ ≤ 1) (I : Fin r →₀ ℕ) :
    ‖I.prod fun m e => u m ^ e‖ ≤ 1 := by
  unfold Finsupp.prod
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hu i)

lemma exists_nonneg_lt_forall_le {r : ℕ} (f : Fin r → ℝ) {R : ℝ} (hR : 0 < R) (h : ∀ ν, f ν < R) :
    ∃ δ, 0 ≤ δ ∧ δ < R ∧ ∀ ν, f ν ≤ δ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, le_rfl, hR, fun ν => ν.elim0⟩
  · haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    obtain ⟨ν₀, hν₀⟩ := Finite.exists_max f
    exact ⟨max (f ν₀) 0, le_max_right _ _, max_lt (h ν₀) hR,
      fun ν => (hν₀ ν).trans (le_max_left _ _)⟩

end
end Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
