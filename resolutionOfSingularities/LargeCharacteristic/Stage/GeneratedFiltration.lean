import LargeCharacteristic.Stage.PhaseOneDefs

noncomputable section

namespace LargeCharacteristic

variable {A : Type*} [CommRing A] (G : ℝ → Ideal A)

theorem generatedFiltration_le_iff (a : ℝ) (J : Ideal A) :
    generatedFiltration G a ≤ J ↔
      ∀ (m : ℕ) (b : Fin m → ℝ), (∀ i, 0 < b i ∧ b i ≤ 1) → a ≤ ∑ i, b i → ∏ i, G (b i) ≤ J := by
  simp only [generatedFiltration, iSup_le_iff, and_imp]

theorem prod_le_generatedFiltration {a : ℝ} {m : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i ∧ b i ≤ 1)
    (ha : a ≤ ∑ i, b i) : ∏ i, G (b i) ≤ generatedFiltration G a :=
  le_iSup₂_of_le m b (le_iSup_of_le ⟨hb, ha⟩ le_rfl)

theorem generatedFiltration_eq_top {a : ℝ} (ha : a ≤ 0) : generatedFiltration G a = ⊤ := by
  refine eq_top_iff.2 ?_
  have := prod_le_generatedFiltration G (m := 0) (a := a) Fin.elim0 (fun i => i.elim0) (by simpa using ha)
  simpa using this

theorem generatedFiltration_antitoneLevel : Antitone (generatedFiltration G) := by
  intro a a' h
  rw [generatedFiltration_le_iff]
  intro m b hb hs
  exact prod_le_generatedFiltration G b hb (h.trans hs)

theorem le_generatedFiltration {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) : G b ≤ generatedFiltration G b := by
  have := prod_le_generatedFiltration G (m := 1) (a := b) (fun _ => b) (fun _ => ⟨hb, hb1⟩) (by simp)
  simpa using this

theorem generatedFiltration_mul (a a' : ℝ) :
    generatedFiltration G a * generatedFiltration G a' ≤ generatedFiltration G (a + a') := by
  simp only [generatedFiltration, Ideal.iSup_mul, Ideal.mul_iSup, iSup_le_iff, and_imp]
  intro m' b' hb' hs' m b hb hs
  have := prod_le_generatedFiltration G (a := a + a') (Fin.append b b') (fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hb, hb']) (by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      linarith)
  rw [Fin.prod_univ_add] at this
  simp only [Fin.append_left, Fin.append_right] at this
  exact this

theorem generatedFiltration_map_eq {B : Type*} [CommRing B] (f : A →+* B) (a : ℝ) :
    (generatedFiltration G a).map f = generatedFiltration (fun b => (G b).map f) a := by
  simp only [generatedFiltration, Ideal.map_iSup]
  congr 1; ext1 m; congr 1; ext1 b; congr 1; ext1 h
  exact map_prod (Ideal.mapHom f) _ _

theorem generatedFiltration_odd_le {N : ℕ} (hN : Even N) (hN0 : 0 < N)
    (hG : ∀ (i : ℤ) (a : ℝ), 0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a →
      a ≤ (2 * i + 2) / N → G a = G ((2 * i + 2) / N))
    {i : ℤ} (hi : Odd i) :
    generatedFiltration G ((i : ℝ) / N) ≤ generatedFiltration G (((i + 1 : ℤ) : ℝ) / N) := by
  rw [generatedFiltration_le_iff]
  intro m b hb hs
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨M, hM⟩ := hN
  set n : Fin m → ℤ := fun k => ⌈(N : ℝ) * b k / 2⌉ with hn_def
  have hn : ∀ k, 0 < n k := fun k => Int.ceil_pos.2 (by have := (hb k).1; positivity)
  have hnN : ∀ k, 2 * n k ≤ N := by
    intro k
    have h1 : n k ≤ M := by
      refine Int.ceil_le.2 ?_
      have := (hb k).2
      have hMr : (N : ℝ) = M + M := by exact_mod_cast hM
      rw [hMr]
      push_cast
      nlinarith [(hb k).1]
    omega
  have hG' : ∀ k, G (b k) = G (2 * n k / N) := by
    intro k
    have h1 : (N : ℝ) * b k / 2 ≤ n k := Int.le_ceil _
    have h2 : (n k : ℝ) < (N : ℝ) * b k / 2 + 1 := Int.ceil_lt_add_one _
    have := hG (n k - 1) (b k) (by linarith [hn k]) (by linarith [hnN k]) (by
      rw [div_lt_iff₀ hNr]
      push_cast
      linarith) (by
      rw [le_div_iff₀ hNr]
      push_cast
      linarith)
    rw [this]
    congr 1
    push_cast
    ring
  have hsum : (((i + 1 : ℤ) : ℝ) / N) ≤ ∑ k, 2 * (n k : ℝ) / N := by
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hNr.le
    have h3 : (i : ℝ) ≤ N * ∑ k, b k := by
      rw [div_le_iff₀ hNr] at hs
      linarith
    have h4 : (N : ℝ) * ∑ k, b k ≤ ∑ k, 2 * (n k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have : (N : ℝ) * b k / 2 ≤ n k := Int.le_ceil _
      linarith
    have h5 : i ≤ ∑ k, 2 * n k := by
      have : ((∑ k, 2 * n k : ℤ) : ℝ) = ∑ k, 2 * (n k : ℝ) := by push_cast; rfl
      exact_mod_cast (h3.trans h4).trans this.symm.le
    obtain ⟨t, ht⟩ := hi
    have h6 : i + 1 ≤ ∑ k, 2 * n k := by
      rw [← Finset.mul_sum] at h5 ⊢
      omega
    have : ((∑ k, 2 * n k : ℤ) : ℝ) = ∑ k, 2 * (n k : ℝ) := by push_cast; rfl
    rw [← this]
    exact_mod_cast h6
  have := prod_le_generatedFiltration G (fun k => 2 * (n k : ℝ) / N) (fun k => ⟨by
    have := hn k
    positivity, by
    rw [div_le_one hNr]
    exact_mod_cast hnN k⟩) hsum
  simp only [hG']
  exact this

theorem generatedFiltration_le_of_forall (J : Ideal A) (hG : ∀ b, 0 < b → b ≤ 1 → G b ≤ J) {a : ℝ}
    (ha : 0 < a) : generatedFiltration G a ≤ J := by
  rw [generatedFiltration_le_iff]
  intro m b hb hs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at hs
    linarith
  · exact Ideal.prod_le_inf.trans ((Finset.inf_le (Finset.mem_univ ⟨0, hm⟩)).trans
      (hG _ (hb _).1 (hb _).2))

theorem generatedFiltration_not_le (J : Ideal A) [J.IsPrime] (h1 : ¬ G 1 ≤ J) (a : ℝ) :
    ¬ generatedFiltration G a ≤ J := by
  intro h
  obtain ⟨x, hx, hxJ⟩ := Set.not_subset.1 h1
  have hpow : x ^ ⌈a⌉₊ ∈ ∏ _i : Fin ⌈a⌉₊, G 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Ideal.pow_mem_pow hx _
  have hle := prod_le_generatedFiltration G (a := a) (fun _ : Fin ⌈a⌉₊ => (1 : ℝ))
    (fun _ => ⟨one_pos, le_rfl⟩) (by simpa using Nat.le_ceil a)
  exact hxJ (Ideal.IsPrime.mem_of_pow_mem ‹_› _ (h (hle hpow)))

theorem generatedFiltration_pow_mem {y : A} {a : ℝ} (hy : y ∈ generatedFiltration G a) (n : ℕ) :
    y ^ n ∈ generatedFiltration G (n * a) := by
  induction n with
  | zero => simp [generatedFiltration_eq_top G le_rfl]
  | succ n ih =>
    rw [pow_succ]
    have := generatedFiltration_mul G (n * a) a (Ideal.mul_mem_mul ih hy)
    convert this using 2
    push_cast
    ring

theorem generatedFiltration_prod_pow_mem {ι : Type*} (s : Finset ι) (y : ι → A) (a : ι → ℝ)
    (n : ι → ℕ) (hy : ∀ t ∈ s, y t ∈ generatedFiltration G (a t)) :
    ∏ t ∈ s, y t ^ n t ∈ generatedFiltration G (∑ t ∈ s, (n t : ℝ) * a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [generatedFiltration_eq_top G le_rfl]
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact generatedFiltration_mul G _ _ (Ideal.mul_mem_mul
      (generatedFiltration_pow_mem G (hy t (Finset.mem_insert_self _ _)) _)
      (ih fun t' ht' => hy t' (Finset.mem_insert_of_mem ht')))

end LargeCharacteristic

end
