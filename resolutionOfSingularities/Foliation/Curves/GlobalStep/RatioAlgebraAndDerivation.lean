import Mathlib

namespace Foliation.Curves.GlobalStep
universe u

section Adj
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem derivation_mem_adjoin_of_mem (θ : Derivation k L L) (S : Set L) (hS : ∀ s ∈ S, θ s ∈ Algebra.adjoin k S) :
    ∀ b ∈ Algebra.adjoin k S, θ b ∈ Algebra.adjoin k S := by
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

theorem valuation_derivation_pos_on_adjoin (μ : AddValuation L (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0)
    (θ : Derivation k L L) (S : Set L) (hS : ∀ s ∈ S, 0 ≤ μ s ∧ 0 < μ (θ s)) :
    ∀ b ∈ Algebra.adjoin k S, 0 ≤ μ b ∧ 0 < μ (θ b) := by
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    rw [Derivation.map_algebraMap, AddValuation.map_zero]
    refine ⟨?_, WithTop.coe_lt_top 0⟩
    by_cases hr : r = 0
    · rw [hr, map_zero, AddValuation.map_zero]; exact le_top
    · rw [hk r hr]
  | add x y _ _ hx hy =>
    rw [θ.map_add]
    exact ⟨le_trans (le_min hx.1 hy.1) (AddValuation.map_add μ _ _),
      lt_of_lt_of_le (lt_min hx.2 hy.2) (AddValuation.map_add μ _ _)⟩
  | mul x y _ _ hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, AddValuation.map_mul]
    refine ⟨add_nonneg hx.1 hy.1, lt_of_lt_of_le (lt_min ?_ ?_) (AddValuation.map_add μ _ _)⟩
    · rw [AddValuation.map_mul]; exact lt_of_lt_of_le hy.2 (le_add_of_nonneg_left hx.1)
    · rw [AddValuation.map_mul]; exact lt_of_lt_of_le hx.2 (le_add_of_nonneg_left hy.1)

def ratioAlgebraGenerators (A' : Set L) (I1 I2 : Set L) (e e' r : L) : Set L :=
  A' ∪ (fun x => x / e) '' I1 ∪ (fun x => x / e') '' I2 ∪ {r}

theorem derivation_preserves_ratioAlgebra (θ : Derivation k L L) (A' I1 I2 : Set L) {e e' r : L} (he : e ≠ 0) (he' : e' ≠ 0)
    (heI : e ∈ I1) (heI' : e' ∈ I2) (hA : ∀ x ∈ A', θ x ∈ A') (h1 : ∀ x ∈ I1, θ x ∈ I1) (h2 : ∀ x ∈ I2, θ x ∈ I2)
    (hr : θ r = r * (θ r / r)) (hrq : θ r / r ∈ Algebra.adjoin k (ratioAlgebraGenerators A' I1 I2 e e' r)) :
    ∀ b ∈ Algebra.adjoin k (ratioAlgebraGenerators A' I1 I2 e e' r), θ b ∈ Algebra.adjoin k (ratioAlgebraGenerators A' I1 I2 e e' r) := by
  apply derivation_mem_adjoin_of_mem
  have mA : ∀ x ∈ A', x ∈ Algebra.adjoin k (ratioAlgebraGenerators A' I1 I2 e e' r) :=
    fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl hx)))
  have m1 : ∀ x ∈ I1, x / e ∈ Algebra.adjoin k (ratioAlgebraGenerators A' I1 I2 e e' r) :=
    fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
  have m2 : ∀ x ∈ I2, x / e' ∈ Algebra.adjoin k (ratioAlgebraGenerators A' I1 I2 e e' r) :=
    fun x hx => Algebra.subset_adjoin (Or.inl (Or.inr ⟨x, hx, rfl⟩))
  have mr : r ∈ Algebra.adjoin k (ratioAlgebraGenerators A' I1 I2 e e' r) := Algebra.subset_adjoin (Or.inr rfl)
  rintro s (((hs | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl)
  · exact mA _ (hA s hs)
  · have hq : θ (x / e) = θ x / e - (x / e) * (θ e / e) := by
      rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    rw [hq]; exact Subalgebra.sub_mem _ (m1 _ (h1 x hx)) (Subalgebra.mul_mem _ (m1 x hx) (m1 _ (h1 e heI)))
  · have hq : θ (x / e') = θ x / e' - (x / e') * (θ e' / e') := by
      rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    rw [hq]; exact Subalgebra.sub_mem _ (m2 _ (h2 x hx)) (Subalgebra.mul_mem _ (m2 x hx) (m2 _ (h2 e' heI')))
  · rw [hr]; exact Subalgebra.mul_mem _ mr hrq

theorem logDeriv_pow_mul_pow_div (θ : Derivation k L L) {t e e' : L} (ht : t ≠ 0) (he : e ≠ 0) (he' : e' ≠ 0) (N M : ℕ) :
    θ (t ^ N * e ^ M / e') = (t ^ N * e ^ M / e') * ((N : L) * (θ t / t) + (M : L) * (θ e / e) - θ e' / e') := by
  rw [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  rcases N with _ | N <;> rcases M with _ | M <;> (field_simp; push_cast; ring)

theorem derivation_inv_eq_mul_neg_logDeriv (θ : Derivation k L L) {r : L} (hr : r ≠ 0) : θ r⁻¹ = r⁻¹ * (-(θ r / r)) := by
  rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp

end Adj

section Vals
variable {L : Type u} [Field L]

theorem exists_int_valuation_eq' (ν : AddValuation L (WithTop ℤ)) {x : L} (hx : x ≠ 0) : ∃ a : ℤ, ν x = a := by
  have h1 : ν x ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hx
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h1
  exact ⟨a, ha.symm⟩

theorem valuation_div_nonneg_of_le (μ : AddValuation L (WithTop ℤ)) {x e : L} (he : e ≠ 0) (h : μ e ≤ μ x) :
    0 ≤ μ (x / e) := by
  by_cases hx : x = 0
  · rw [hx, zero_div, AddValuation.map_zero]; exact le_top
  obtain ⟨a, ha⟩ := exists_int_valuation_eq' μ hx; obtain ⟨b, hb⟩ := exists_int_valuation_eq' μ he
  rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, ha, hb]
  rw [ha, hb] at h
  have : b ≤ a := WithTop.coe_le_coe.1 h
  rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega

theorem valuation_div_pos_of_lt (μ : AddValuation L (WithTop ℤ)) {x e : L} (he : e ≠ 0) (h : μ e < μ x) :
    0 < μ (x / e) := by
  by_cases hx : x = 0
  · rw [hx, zero_div, AddValuation.map_zero]; exact WithTop.coe_lt_top 0
  obtain ⟨a, ha⟩ := exists_int_valuation_eq' μ hx; obtain ⟨b, hb⟩ := exists_int_valuation_eq' μ he
  rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, ha, hb]
  rw [ha, hb] at h
  have : b < a := WithTop.coe_lt_coe.1 h
  rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega

end Vals

section Bq9
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem derivation_ratioAlgebra_into_maxIdeal (μ : AddValuation L (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0)
    (θ : Derivation k L L) (A' I1 I2 : Set L) {e e' r q : L} (he : e ≠ 0) (he' : e' ≠ 0)
    (heI : e ∈ I1) (heI' : e' ∈ I2)
    (hA : ∀ x ∈ A', 0 ≤ μ x ∧ 0 < μ (θ x))
    (h1 : ∀ x ∈ I1, μ e ≤ μ x ∧ μ e < μ (θ x)) (h2 : ∀ x ∈ I2, μ e' ≤ μ x ∧ μ e' < μ (θ x))
    (hr : 0 < μ r) (hrq : θ r = r * q) (hq : 0 ≤ μ q) :
    ∀ b ∈ Algebra.adjoin k (ratioAlgebraGenerators A' I1 I2 e e' r), 0 ≤ μ b ∧ 0 < μ (θ b) := by
  apply valuation_derivation_pos_on_adjoin μ hk θ
  have hdiv : ∀ (ε : L) (I : Set L), ε ≠ 0 → ε ∈ I → (∀ x ∈ I, μ ε ≤ μ x ∧ μ ε < μ (θ x)) →
      ∀ x ∈ I, 0 ≤ μ (x / ε) ∧ 0 < μ (θ (x / ε)) := by
    intro ε I hε hεI hI x hx
    refine ⟨valuation_div_nonneg_of_le μ hε (hI x hx).1, ?_⟩
    have hq : θ (x / ε) = θ x / ε - (x / ε) * (θ ε / ε) := by
      rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    rw [hq]
    refine lt_of_lt_of_le (lt_min (valuation_div_pos_of_lt μ hε (hI x hx).2) ?_) (AddValuation.map_sub μ _ _)
    rw [AddValuation.map_mul]
    exact lt_of_lt_of_le (valuation_div_pos_of_lt μ hε (hI ε hεI).2) (le_add_of_nonneg_left (valuation_div_nonneg_of_le μ hε (hI x hx).1))
  rintro s (((hs | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl)
  · exact hA s hs
  · exact hdiv e I1 he heI h1 x hx
  · exact hdiv e' I2 he' heI' h2 x hx
  · refine ⟨hr.le, ?_⟩
    rw [hrq, AddValuation.map_mul]; exact lt_of_lt_of_le hr (le_add_of_nonneg_right hq)

end Bq9

section B1
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem min_nsmul_le_nsmul_of_min_le (N : ℕ) {a b c : WithTop ℤ} (h : min a b ≤ c) : min (N • a) (N • b) ≤ N • c := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left (nsmul_le_nsmul_right hab N)]; rw [min_eq_left hab] at h; exact nsmul_le_nsmul_right h N
  · rw [min_eq_right (nsmul_le_nsmul_right hab N)]; rw [min_eq_right hab] at h; exact nsmul_le_nsmul_right h N

theorem tDerivation_bound_on_span_of_generators (μ : AddValuation L (WithTop ℤ)) (δ : Derivation k L L) (A' : Subalgebra k L)
    (hμA : ∀ x ∈ A', 0 ≤ μ x) (hδA : ∀ x ∈ A', δ x ∈ A') (t : L) (T : ℤ) (hT : μ t = T)
    (N : ℕ) (hN : 0 < N) (A Hn : ℤ) (hHn : 0 ≤ Hn) (G : Set L)
    (hG : ∀ g ∈ G, ∃ c ∈ A', ∃ w : L, t * δ g = c * t * g + t * w ∧ ((N * A - Hn : ℤ) : WithTop ℤ) ≤ N • μ w)
    (hIA : ∀ x ∈ Submodule.span A' G, (A : WithTop ℤ) ≤ μ x) :
    ∀ x ∈ Submodule.span A' G, ((N * A + N * T - Hn : ℤ) : WithTop ℤ) ≤ N • μ (t * δ x) := by

  have hctx : ∀ c ∈ A', ∀ x ∈ Submodule.span A' G, ((N * A + N * T - Hn : ℤ) : WithTop ℤ) ≤ N • μ (c * t * x) := by
    intro c hc x hx
    rw [AddValuation.map_mul, AddValuation.map_mul, hT, nsmul_add, nsmul_add]
    have h1 : (0 : WithTop ℤ) ≤ N • μ c := nsmul_nonneg (hμA c hc) N
    have h2 : N • (A : WithTop ℤ) ≤ N • μ x := nsmul_le_nsmul_right (hIA x hx) N
    calc ((N * A + N * T - Hn : ℤ) : WithTop ℤ) ≤ ((N * T + N * A : ℤ) : WithTop ℤ) := by
          rw [WithTop.coe_le_coe]; linarith
      _ = 0 + N • (T : WithTop ℤ) + N • (A : WithTop ℤ) := by
          rw [zero_add, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_inj,
            nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ N • μ c + N • (T : WithTop ℤ) + N • μ x := add_le_add (add_le_add h1 le_rfl) h2
  intro x hx
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨c, hc, w, heq, hw⟩ := hG g hg
    rw [heq]
    have hgI : g ∈ Submodule.span A' G := Submodule.subset_span hg
    refine le_trans (le_min (hctx c hc g hgI) ?_) (min_nsmul_le_nsmul_of_min_le N (AddValuation.map_add μ _ _))
    rw [AddValuation.map_mul, nsmul_add, hT]
    calc ((N * A + N * T - Hn : ℤ) : WithTop ℤ) = N • (T : WithTop ℤ) + ((N * A - Hn : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_inj, nsmul_eq_mul]; ring
      _ ≤ N • (T : WithTop ℤ) + N • μ w := add_le_add le_rfl hw
  | zero =>
    rw [map_zero, mul_zero, AddValuation.map_zero]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [succ_nsmul, WithTop.add_top]; exact le_top
  | add x y hx hy ihx ihy =>
    rw [δ.map_add, mul_add]
    exact le_trans (le_min ihx ihy) (min_nsmul_le_nsmul_of_min_le N (AddValuation.map_add μ _ _))
  | smul a x hx ihx =>
    have hsm : (a • x : L) = (a : L) * x := rfl
    rw [hsm, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    refine le_trans (le_min ?_ ?_) (min_nsmul_le_nsmul_of_min_le N (AddValuation.map_add μ _ _))
    · rw [show t * ((a : L) * δ x) = (a : L) * (t * δ x) by ring, AddValuation.map_mul, nsmul_add]
      exact le_trans ihx (le_add_of_nonneg_left (nsmul_nonneg (hμA a a.2) N))
    · rw [show t * (x * δ (a : L)) = δ (a : L) * t * x by ring]
      exact hctx _ (hδA a a.2) x hx

end B1

end Foliation.Curves.GlobalStep
