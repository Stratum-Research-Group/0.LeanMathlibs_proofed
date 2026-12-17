import Desingularization.CompleteValuedFields.BoxPresentation

open scoped NNReal
universe u
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
open MvPowerSeries

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {v : Valuation K ℝ≥0} {n : ℕ} {Θ : K →ₐ[k] MvPowerSeries (Fin n) P} {p : ℕ}

lemma HasBoxPresentationLE.sum {N : ℕ} {c : ℝ} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) P}
    (h : ∀ i ∈ s, HasBoxPresentationLE v Θ p N c (f i)) : HasBoxPresentationLE v Θ p N c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasBoxPresentationLE.zero (v := v) (Θ := Θ) (p := p) N c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def HasUnitCostCoordinatePresentation (v : Valuation K ℝ≥0) (Θ : K →ₐ[k] MvPowerSeries (Fin n) P) : Prop :=
  ∀ i, ∃ (g : K) (a b : P), X i = a • Θ g + b • (1 : MvPowerSeries (Fin n) P) ∧ ‖a‖ * v g ≤ 1 ∧ ‖b‖ ≤ 1

variable (hX : HasUnitCostCoordinatePresentation v Θ)
include hX

lemma hasBoxPresentationLE_X (N : ℕ) (i : Fin n) : HasBoxPresentationLE v Θ p N 1 (X i) := by
  obtain ⟨g, a, b, he, ha, hb⟩ := hX i
  rw [he]
  have h1 := (HasBoxPresentationLE.smul_generator (v := v) (Θ := Θ) (p := p) N a g).mono ha
  have h2 := (HasBoxPresentationLE.smul_generator (v := v) (Θ := Θ) (p := p) N b 1).mono (by simpa using hb)
  rw [map_one] at h2
  exact h1.add h2

lemma hasBoxPresentationLE_prod_X_pow (N : ℕ) (I : Fin n →₀ ℕ) : HasBoxPresentationLE v Θ p N 1 (∏ i, X i ^ I i) := by
  classical
  have hone : HasBoxPresentationLE v Θ p N 1 (1 : MvPowerSeries (Fin n) P) := by
    have := HasBoxPresentationLE.smul_generator (v := v) (Θ := Θ) (p := p) N 1 1
    simpa using this
  have hpow : ∀ i (e : ℕ), HasBoxPresentationLE v Θ p N 1 ((X i : MvPowerSeries (Fin n) P) ^ e) := by
    intro i e
    induction e with
    | zero => simpa using hone
    | succ e ih => rw [pow_succ]; simpa using ih.mul zero_le_one zero_le_one (hasBoxPresentationLE_X hX N i)
  have : ∀ s : Finset (Fin n), HasBoxPresentationLE v Θ p N 1 (∏ i ∈ s, X i ^ I i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hone
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]; simpa using (hpow a (I a)).mul zero_le_one zero_le_one ih
  exact this _

lemma hasBoxPresentationLE_monomial (N : ℕ) (I : Fin n →₀ ℕ) (c : P) : HasBoxPresentationLE v Θ p N ‖c‖ (monomial I c) := by
  have : (monomial I c : MvPowerSeries (Fin n) P) = c • ∏ i, X i ^ I i := by
    rw [← monomial_one_eq_prod_X_pow, ← map_smul, smul_eq_mul, mul_one]
  rw [this]; simpa using (hasBoxPresentationLE_prod_X_pow hX N I).smul c

noncomputable def truncCostBound (p N : ℕ) (f : MvPowerSeries (Fin n) P) : ℝ := ∑ I ∈ boxExponents p N n, ‖coeff I f‖

lemma hasBoxPresentationLE_truncCostBound (N : ℕ) (f : MvPowerSeries (Fin n) P) : HasBoxPresentationLE v Θ p N (truncCostBound p N f) f := by
  refine HasBoxPresentationLE.congr ?_ (coeffEqOnBox_truncBox p N f).symm
  refine HasBoxPresentationLE.sum _ fun I hI => (hasBoxPresentationLE_monomial hX N I _).mono ?_
  exact Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hI

omit hX in
lemma truncCostBound_nonneg (N : ℕ) (f : MvPowerSeries (Fin n) P) : 0 ≤ truncCostBound p N f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit hX in
lemma isInBox_one_single (hp : 2 ≤ p) (l : Fin n) : IsInBox p 1 (Finsupp.single l 1) := by
  intro i
  by_cases h : i = l
  · subst h; simp; omega
  · simp [Finsupp.single_apply, Ne.symm h]; omega

omit hX in
lemma isInBox_zero (hp : 1 ≤ p) (N : ℕ) : IsInBox p N (0 : Fin n →₀ ℕ) := fun i => by
  simp; exact Nat.pow_pos (by omega)

variable (v Θ p) in
noncomputable def truncTensorSeminorm (N : ℕ) (f : MvPowerSeries (Fin n) P) : ℝ :=
  sInf {c | 0 ≤ c ∧ HasBoxPresentationLE v Θ p N c f}

lemma presentationCosts_nonempty (N : ℕ) (f : MvPowerSeries (Fin n) P) : {c | 0 ≤ c ∧ HasBoxPresentationLE v Θ p N c f}.Nonempty :=
  ⟨_, truncCostBound_nonneg N f, hasBoxPresentationLE_truncCostBound hX N f⟩

omit hX in
lemma bddBelow_presentationCosts (N : ℕ) (f : MvPowerSeries (Fin n) P) : BddBelow {c | 0 ≤ c ∧ HasBoxPresentationLE v Θ p N c f} :=
  ⟨0, fun _ hc => hc.1⟩

omit hX in
lemma truncTensorSeminorm_le {N : ℕ} {c : ℝ} {f : MvPowerSeries (Fin n) P} (hc : 0 ≤ c) (h : HasBoxPresentationLE v Θ p N c f) :
    truncTensorSeminorm v Θ p N f ≤ c := csInf_le (bddBelow_presentationCosts N f) ⟨hc, h⟩

lemma truncTensorSeminorm_nonneg (N : ℕ) (f : MvPowerSeries (Fin n) P) : 0 ≤ truncTensorSeminorm v Θ p N f :=
  le_csInf (presentationCosts_nonempty hX N f) fun _ hc => hc.1

lemma hasBoxPresentationLE_of_truncTensorSeminorm_lt {N : ℕ} {c : ℝ} {f : MvPowerSeries (Fin n) P} (h : truncTensorSeminorm v Θ p N f < c) :
    HasBoxPresentationLE v Θ p N c f := by
  obtain ⟨c', ⟨_, hc'⟩, hlt⟩ := exists_lt_of_csInf_lt (presentationCosts_nonempty hX N f) h
  exact hc'.mono hlt.le

lemma truncTensorSeminorm_le_of_forall_lt {N : ℕ} {a : ℝ} {f : MvPowerSeries (Fin n) P} (ha : 0 ≤ a)
    (h : ∀ c, a < c → HasBoxPresentationLE v Θ p N c f) : truncTensorSeminorm v Θ p N f ≤ a :=
  le_of_forall_gt_imp_ge_of_dense fun c hc => truncTensorSeminorm_le (ha.trans hc.le) (h c hc)

lemma truncTensorSeminorm_congr {N : ℕ} {f g : MvPowerSeries (Fin n) P} (h : CoeffEqOnBox p N f g) :
    truncTensorSeminorm v Θ p N f = truncTensorSeminorm v Θ p N g := by
  unfold truncTensorSeminorm; congr 1; ext c
  exact ⟨fun ⟨h0, h1⟩ => ⟨h0, h1.congr h.symm⟩, fun ⟨h0, h1⟩ => ⟨h0, h1.congr h⟩⟩

lemma truncTensorSeminorm_smul_le (N : ℕ) (b : P) (f : MvPowerSeries (Fin n) P) :
    truncTensorSeminorm v Θ p N (b • f) ≤ ‖b‖ * truncTensorSeminorm v Θ p N f := by
  refine truncTensorSeminorm_le_of_forall_lt hX (by have := truncTensorSeminorm_nonneg (p := p) hX N f; positivity) fun c hc => ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using HasBoxPresentationLE.zero (v := v) (Θ := Θ) (p := p) N c
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have := (hasBoxPresentationLE_of_truncTensorSeminorm_lt hX (c := c / ‖b‖) (f := f) (by rwa [lt_div_iff₀ hb', mul_comm])).smul b
  rwa [mul_div_cancel₀ _ hb'.ne'] at this

lemma isUltrametricSeminorm_truncTensorSeminorm (N : ℕ) : IsUltrametricSeminorm (P := P) (truncTensorSeminorm v Θ p N) where
  add f g := truncTensorSeminorm_le_of_forall_lt hX (le_max_of_le_left (truncTensorSeminorm_nonneg hX N f)) fun c hc =>
    (hasBoxPresentationLE_of_truncTensorSeminorm_lt hX (lt_of_le_of_lt (le_max_left _ _) hc)).add
      (hasBoxPresentationLE_of_truncTensorSeminorm_lt hX (lt_of_le_of_lt (le_max_right _ _) hc))
  smul b f := by
    refine le_antisymm (truncTensorSeminorm_smul_le hX N b f) ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [norm_zero, zero_mul]; exact truncTensorSeminorm_nonneg hX N _
    have := truncTensorSeminorm_smul_le (p := p) hX N b⁻¹ (b • f)
    rw [smul_smul, inv_mul_cancel₀ hb, one_smul, norm_inv] at this
    rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hb)] at this

lemma truncTensorSeminorm_mono {N N' : ℕ} (hp : 1 ≤ p) (hN : N ≤ N') (f : MvPowerSeries (Fin n) P) :
    truncTensorSeminorm v Θ p N f ≤ truncTensorSeminorm v Θ p N' f :=
  csInf_le_csInf (bddBelow_presentationCosts N f) (presentationCosts_nonempty hX N' f) fun _ ⟨h0, h1⟩ => ⟨h0, h1.of_level_le hp hN⟩

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
