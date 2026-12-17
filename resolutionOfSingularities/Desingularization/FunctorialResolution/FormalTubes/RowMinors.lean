import Desingularization.FunctorialResolution.FormalTubes.FittingConditions
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

section
variable {R : Type*} [CommRing R]

def rowMinorsIdeal {N : ℕ} (P : (Fin N → R) → Prop) (p : ℕ) : Ideal R :=
  Ideal.span {x | ∃ (r : Fin p → Fin N → R) (c : Fin p ↪ Fin N), (∀ a, P (r a)) ∧
    x = (Matrix.of fun a b => r a (c b)).det}

theorem det_submatrix_mem_rowMinorsIdeal {N p : ℕ} {P : (Fin N → R) → Prop} (r : Fin p → Fin N → R) (c : Fin p ↪ Fin N)
    (h : ∀ a, P (r a)) : (Matrix.of fun a b => r a (c b)).det ∈ rowMinorsIdeal P p := by
  exact Ideal.subset_span ⟨r, c, h, rfl⟩

theorem rowMinorsIdeal_zero {N : ℕ} (P : (Fin N → R) → Prop) : rowMinorsIdeal P 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h0 := det_submatrix_mem_rowMinorsIdeal (P := P) (Fin.elim0 : Fin 0 → Fin N → R)
    (Function.Embedding.ofIsEmpty) (fun a => a.elim0)
  simpa [Matrix.det_isEmpty] using h0

theorem rowMinorsIdeal_succ_le {N p : ℕ} (P : (Fin N → R) → Prop) :
    rowMinorsIdeal P (p + 1) ≤ rowMinorsIdeal P p := by
  refine Ideal.span_le.2 ?_
  rintro x ⟨r, c, hr, rfl⟩
  rw [Matrix.det_succ_column_zero]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
  exact det_submatrix_mem_rowMinorsIdeal (r ∘ i.succAbove) ((Fin.succEmb p).trans c) (fun a => hr _)

theorem det_mul_mem_span_minors {p N : ℕ} (A : Matrix (Fin p) (Fin N) R) (B : Matrix (Fin N) (Fin p) R) :
    (A * B).det ∈ Ideal.span {x | ∃ d : Fin p ↪ Fin N, x = (Matrix.of fun a b => A a (d b)).det} := by
  classical
  have key : (A * B).det = ∑ f : Fin p → Fin N,
      (∏ b, B (f b) b) * (Matrix.of fun a b => A a (f b)).det := by
    simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
      Fintype.piFinset_univ, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [key]
  refine Ideal.sum_mem _ fun f _ => Ideal.mul_mem_left _ _ ?_
  by_cases hf : Function.Injective f
  · exact Ideal.subset_span ⟨⟨f, hf⟩, rfl⟩
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hf
      obtain ⟨i, j, h, hne⟩ := hf
      exact ⟨i, j, h, hne⟩
    rw [Matrix.det_zero_of_column_eq hne (fun a => by simp [hij])]
    exact Ideal.zero_mem _

theorem fin_cons_apply_of_ne_zero {N : ℕ} {α : Type*} (y : α) (t : Fin N → α) (q : Fin (N + 1))
    (hq : q ≠ 0) : (Fin.cons y t : Fin (N + 1) → α) q = t (q.pred hq) := by
  induction q using Fin.cases with
  | zero => exact (hq rfl).elim
  | succ i => rw [Fin.cons_succ, Fin.pred_succ]

theorem det_cons_submatrix_mem_rowMinorsIdeal {N k : ℕ} (P : (Fin N → R) → Prop) (u : Fin (k + 1) → R)
    (s : Fin (k + 1) → Fin N → R) (hs : ∀ b, P (s b)) (d : Fin (k + 1) ↪ Fin (N + 1)) :
    (Matrix.of fun b e => (Fin.cons (u b) (s b) : Fin (N + 1) → R) (d e)).det ∈ rowMinorsIdeal P k := by
  classical
  have hj : ∃ j : Fin (k + 1), ∀ e : Fin k, d (j.succAbove e) ≠ 0 := by
    by_cases h : ∃ e, d e = 0
    · obtain ⟨e0, he0⟩ := h
      exact ⟨e0, fun e he => Fin.succAbove_ne e0 e (d.injective (he.trans he0.symm))⟩
    · simp only [not_exists] at h
      exact ⟨0, fun e => h _⟩
  obtain ⟨j, hj⟩ := hj
  rw [Matrix.det_succ_column _ j]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
  let c : Fin k ↪ Fin N := ⟨fun e => (d (j.succAbove e)).pred (hj e), fun e e' h =>
    Fin.succAbove_right_injective (d.injective (Fin.pred_inj.1 h))⟩
  have hc := det_submatrix_mem_rowMinorsIdeal (P := P) (s ∘ i.succAbove) c (fun a => hs _)
  convert hc using 2
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, c,
    Function.Embedding.coeFn_mk]
  exact fin_cons_apply_of_ne_zero _ _ _ (hj b)

end

section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem minorsIdeal_eq_rowMinorsIdeal (j n : ℕ) (m : Fin n → M) :
    minorsIdeal (R := R) j n m = rowMinorsIdeal (fun t : Fin n → R => ∑ i, t i • m i = 0) (n - j) := rfl

theorem minorsIdeal_comp_perm_le (j n : ℕ) (m : Fin n → M) (σ : Equiv.Perm (Fin n)) :
    minorsIdeal (R := R) j n (m ∘ σ) ≤ minorsIdeal j n m := by
  rw [minorsIdeal_eq_rowMinorsIdeal, minorsIdeal_eq_rowMinorsIdeal]
  refine Ideal.span_le.2 ?_
  rintro x ⟨r, c, hr, rfl⟩
  have hrel : ∀ a, ∑ i, (r a ∘ σ.symm) i • m i = 0 := by
    intro a
    rw [← Equiv.sum_comp σ]
    simpa using hr a
  have h0 := det_submatrix_mem_rowMinorsIdeal (P := fun t : Fin n → R => ∑ i, t i • m i = 0)
    (fun a => r a ∘ σ.symm) (c.trans σ.toEmbedding) hrel
  simpa using h0

theorem minorsIdeal_comp_perm (j n : ℕ) (m : Fin n → M) (σ : Equiv.Perm (Fin n)) :
    minorsIdeal (R := R) j n (m ∘ σ) = minorsIdeal j n m := by
  refine le_antisymm (minorsIdeal_comp_perm_le j n m σ) ?_
  have h0 := minorsIdeal_comp_perm_le (R := R) j n (m ∘ σ) σ⁻¹
  have h1 : (m ∘ σ) ∘ ⇑σ⁻¹ = m := by
    funext i
    simp
  rw [h1] at h0
  exact h0

theorem minorsIdeal_comp_equiv (j : ℕ) {n n' : ℕ} (m : Fin n' → M) (e : Fin n ≃ Fin n') :
    minorsIdeal (R := R) j n (m ∘ e) = minorsIdeal j n' m := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  exact minorsIdeal_comp_perm j n m e

theorem rowMinorsIdeal_le_cons_relations {n : ℕ} (m : Fin n → M) (a : Fin n → R) (k : ℕ) :
    rowMinorsIdeal (fun t : Fin n → R => ∑ i, t i • m i = 0) k ≤
      rowMinorsIdeal (fun t : Fin (n + 1) → R =>
        ∑ i, t i • (Fin.cons (∑ i, a i • m i) m : Fin (n + 1) → M) i = 0) (k + 1) := by
  refine Ideal.span_le.2 ?_
  rintro x ⟨r, c, hr, rfl⟩
  let rows : Fin (k + 1) → Fin (n + 1) → R :=
    Fin.cons (Fin.cons 1 (-a) : Fin (n + 1) → R) (fun b => (Fin.cons 0 (r b) : Fin (n + 1) → R))
  have hdinj : Function.Injective (Fin.cons 0 (fun e => (c e).succ) : Fin (k + 1) → Fin (n + 1)) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, Fin.succ_injective _ |>.comp c.injective⟩
    rintro ⟨e, he⟩
    exact Fin.succ_ne_zero _ he
  let d : Fin (k + 1) ↪ Fin (n + 1) := ⟨Fin.cons 0 (fun e => (c e).succ), hdinj⟩
  have hrows : ∀ b, ∑ i, rows b i • (Fin.cons (∑ i, a i • m i) m : Fin (n + 1) → M) i = 0 := by
    intro b
    induction b using Fin.cases with
    | zero => simp [rows, Fin.sum_univ_succ]
    | succ b => simp [rows, Fin.sum_univ_succ, hr b]
  have hmem := det_submatrix_mem_rowMinorsIdeal
    (P := fun t : Fin (n + 1) → R => ∑ i, t i • (Fin.cons (∑ i, a i • m i) m : Fin (n + 1) → M) i = 0)
    rows d hrows
  have h1 : (Matrix.of fun a b => rows a (d b)).submatrix (Fin.succAbove 0) Fin.succ =
      Matrix.of fun a b => r a (c b) := by
    ext a b
    simp [rows, d]
  have hdet : (Matrix.of fun a b => rows a (d b)).det = (Matrix.of fun a b => r a (c b)).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, h1]
    simp [rows, d]
  rwa [hdet] at hmem

theorem cons_relations_rowMinorsIdeal_le {n : ℕ} (m : Fin n → M) (a : Fin n → R) (k : ℕ) :
    rowMinorsIdeal (fun t : Fin (n + 1) → R =>
        ∑ i, t i • (Fin.cons (∑ i, a i • m i) m : Fin (n + 1) → M) i = 0) (k + 1) ≤
      rowMinorsIdeal (fun t : Fin n → R => ∑ i, t i • m i = 0) k := by
  refine Ideal.span_le.2 ?_
  rintro x ⟨t, d, ht, rfl⟩
  let u : Fin (k + 1) → R := fun b => t b 0
  let s : Fin (k + 1) → Fin n → R := fun b i => t b i.succ + t b 0 * a i
  have hs : ∀ b, ∑ i, s b i • m i = 0 := by
    intro b
    have h : ∑ i, t b i • (Fin.cons (∑ i, a i • m i) m : Fin (n + 1) → M) i = 0 := ht b
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero, Fin.cons_succ] at h
    simp only [s, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [add_comm]
    exact h
  let A : Matrix (Fin (k + 1)) (Fin (n + 1)) R :=
    Matrix.of fun b q => (Fin.cons (u b) (s b) : Fin (n + 1) → R) q
  let B : Matrix (Fin (n + 1)) (Fin (k + 1)) R :=
    Matrix.of fun q e => Fin.cases ((Fin.cons 1 (-a) : Fin (n + 1) → R) (d e))
      (fun i => if d e = i.succ then (1 : R) else 0) q
  have hAB : (Matrix.of fun b e => t b (d e)) = A * B := by
    ext b e
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, A, B, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ, Fin.cons_zero, Fin.cons_succ]
    generalize d e = q
    induction q using Fin.cases with
    | zero =>
      simp [u]
      exact Finset.sum_eq_zero fun x _ => if_neg (Fin.succ_ne_zero x).symm
    | succ q => simp [u, s]
  rw [hAB]
  refine (Ideal.span_le.2 ?_) (det_mul_mem_span_minors A B)
  rintro y ⟨d', rfl⟩
  exact det_cons_submatrix_mem_rowMinorsIdeal _ u s hs d'

theorem minorsIdeal_cons_of_mem_span (j n : ℕ) (m : Fin n → M) (x : M)
    (hx : x ∈ Submodule.span R (Set.range m)) :
    minorsIdeal (R := R) j (n + 1) (Fin.cons x m : Fin (n + 1) → M) = minorsIdeal j n m := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
  rw [minorsIdeal_eq_rowMinorsIdeal, minorsIdeal_eq_rowMinorsIdeal]
  rcases le_or_gt j n with h | h
  · have h1 : n + 1 - j = n - j + 1 := by omega
    rw [h1]
    exact le_antisymm (cons_relations_rowMinorsIdeal_le m a _) (rowMinorsIdeal_le_cons_relations m a _)
  · have h1 : n + 1 - j = 0 := by omega
    have h2 : n - j = 0 := by omega
    rw [h1, h2, rowMinorsIdeal_zero, rowMinorsIdeal_zero]

theorem minorsIdeal_snoc_of_mem_span (j n : ℕ) (m : Fin n → M) (x : M)
    (hx : x ∈ Submodule.span R (Set.range m)) :
    minorsIdeal (R := R) j (n + 1) (Fin.snoc m x : Fin (n + 1) → M) = minorsIdeal j n m := by
  rw [Fin.snoc_eq_cons_rotate]
  have h0 := minorsIdeal_comp_perm (R := R) j (n + 1) (Fin.cons x m : Fin (n + 1) → M) (finRotate _)
  rw [show (fun i => (Fin.cons x m : Fin (n + 1) → M) (finRotate _ i)) =
      (Fin.cons x m : Fin (n + 1) → M) ∘ finRotate _ from rfl, h0]
  exact minorsIdeal_cons_of_mem_span j n m x hx

theorem minorsIdeal_append_of_mem_span (j : ℕ) {n : ℕ} (m : Fin n → M) : ∀ (p : ℕ) (b : Fin p → M),
    (∀ i, b i ∈ Submodule.span R (Set.range m)) →
      minorsIdeal (R := R) j (n + p) (Fin.append m b) = minorsIdeal j n m := by
  intro p
  induction p with
  | zero =>
    intro b _
    have h0 : Fin.append m b = m ∘ (finCongr (Nat.add_zero n)) := by
      funext i
      exact Fin.append_right_nil m b rfl ▸ rfl
    rw [h0, minorsIdeal_comp_equiv]
  | succ p ih =>
    intro b hb
    have e1 : Fin.append m b = Fin.snoc (Fin.append m (Fin.init b)) (b (Fin.last p)) := by
      conv_lhs => rw [← Fin.snoc_init_self b]
      exact Fin.append_snoc _ _ _
    have hle : Submodule.span R (Set.range m) ≤
        Submodule.span R (Set.range (Fin.append m (Fin.init b))) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd p i, Fin.append_left _ _ _⟩
    rw [e1]
    exact (minorsIdeal_snoc_of_mem_span j (n + p) _ _ (hle (hb _))).trans (ih _ fun i => hb _)

end

theorem fittingIdeal_eq_minorsIdeal_of_span_eq_top : FittingIdealIndependence.{u} := by
  intro R M _ _ _ j n m hm
  have key : ∀ {n' : ℕ} (m' : Fin n' → M), Submodule.span R (Set.range m') = ⊤ →
      minorsIdeal (R := R) j n' m' = minorsIdeal j n m := by
    intro n' m' hm'
    have h1 : minorsIdeal (R := R) j (n + n') (Fin.append m m') = minorsIdeal j n m :=
      minorsIdeal_append_of_mem_span j m n' m' (fun i => by rw [hm]; exact Submodule.mem_top)
    have h2 : minorsIdeal (R := R) j (n' + n) (Fin.append m' m) = minorsIdeal j n' m' :=
      minorsIdeal_append_of_mem_span j m' n m (fun i => by rw [hm']; exact Submodule.mem_top)
    have h3 : Fin.append m' m ∘ finAddFlip = Fin.append m m' := by
      funext i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp
    rw [← h2, ← h1, ← h3, minorsIdeal_comp_equiv]
  apply le_antisymm
  · unfold fittingIdeal
    refine iSup_le fun n' => iSup_le fun m' => iSup_le fun hm' => ?_
    exact (key m' hm').le
  · unfold fittingIdeal
    exact le_iSup_of_le n (le_iSup_of_le m (le_iSup_of_le hm le_rfl))

end Desingularization.FunctorialResolution.FormalTubes
