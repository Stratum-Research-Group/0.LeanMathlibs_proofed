import Mathlib

universe u v

namespace LargeCharacteristic.BlowUp

private lemma veronese_exists_large {m L : ℕ} (b d : Fin m → ℕ)
    (h : m * L < ∑ i, b i * d i + m) : ∃ i, L ≤ b i * d i := by
  by_contra hne
  simp only [not_exists, not_le] at hne
  have hs : ∑ i, (b i * d i + 1) ≤ ∑ _i : Fin m, L :=
    Finset.sum_le_sum fun i _ => Nat.succ_le_of_lt (hne i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hs
  linarith

private lemma veronese_deg_sub {m : ℕ} (d b b' : Fin m → ℕ) (h : b' ≤ b) :
    ∑ i, (b - b') i * d i + ∑ i, b' i * d i = ∑ i, b i * d i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_mul, Pi.sub_apply, Nat.sub_add_cancel (h i)]

private lemma veronese_peel {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i) (L : ℕ)
    (hL : ∀ i, d i ∣ L) :
    ∀ (j : ℕ) (b : Fin m → ℕ), j * L + m * L < ∑ i, b i * d i + m →
      ∃ b' : Fin m → ℕ, b' ≤ b ∧ ∑ i, b' i * d i = (j + 1) * L := by
  have chunk : ∀ b : Fin m → ℕ, m * L < ∑ i, b i * d i + m →
      ∃ b₁ : Fin m → ℕ, b₁ ≤ b ∧ ∑ i, b₁ i * d i = L := by
    intro b hb
    obtain ⟨i, hi⟩ := veronese_exists_large b d hb
    obtain ⟨t, ht⟩ := hL i
    have hti : t ≤ b i := by
      refine Nat.le_of_mul_le_mul_left ?_ (hd i)
      rw [← ht, mul_comm]
      exact hi
    refine ⟨Pi.single i t, fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using hti
      · simp [hk]
    · simp [Pi.single_apply, ht, mul_comm]
  intro j
  induction j with
  | zero =>
    intro b hb
    obtain ⟨b₁, hle, hdeg⟩ := chunk b (by linarith)
    exact ⟨b₁, hle, by rw [hdeg]; ring⟩
  | succ j ih =>
    intro b hb
    obtain ⟨b₁, hle, hdeg⟩ := chunk b (by nlinarith)
    have hsum := veronese_deg_sub d b b₁ hle
    obtain ⟨b₂, hle₂, hdeg₂⟩ := ih (b - b₁) (by nlinarith)
    refine ⟨b₁ + b₂, fun k => ?_, ?_⟩
    · have h1 : b₂ k ≤ b k - b₁ k := hle₂ k
      have h2 : b₁ k ≤ b k := hle k
      show b₁ k + b₂ k ≤ b k
      omega
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hdeg, hdeg₂]
      ring

private lemma veronese_prod_mem {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {m : ℕ} (y : Fin m → A)
    (d : Fin m → ℕ) (hy : ∀ i, y i ∈ 𝒜 (d i)) (b : Fin m → ℕ) :
    ∏ i, y i ^ b i ∈ 𝒜 (∑ i, b i * d i) := by
  have := SetLike.prod_pow_mem_graded 𝒜 d y b (F := Finset.univ) (fun k _ => hy k)
  simpa [smul_eq_mul] using this

private lemma veronese_monomial_mem {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {m : ℕ} (y : Fin m → A)
    (d : Fin m → ℕ) (hy : ∀ i, y i ∈ 𝒜 (d i)) (c : ℕ)
    (hpeel : ∀ (n : ℕ) (b : Fin m → ℕ), 1 ≤ n → ∑ i, b i * d i = (n + 1) * c →
      ∃ b' : Fin m → ℕ, b' ≤ b ∧ ∑ i, b' i * d i = c) :
    ∀ n, 1 ≤ n → ∀ b : Fin m → ℕ, ∑ i, b i * d i = n * c → ∏ i, y i ^ b i ∈ 𝒜 c ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro b hb
    rw [pow_one]
    have := veronese_prod_mem 𝒜 y d hy b
    rwa [hb, one_mul] at this
  | succ n hn ih =>
    intro b hb
    obtain ⟨b', hle, hdeg⟩ := hpeel n b hn hb
    have hsum := veronese_deg_sub d b b' hle
    have hrest : ∑ i, (b - b') i * d i = n * c := by
      rw [hb, hdeg] at hsum
      linarith
    have hsplit : ∏ i, y i ^ b i = (∏ i, y i ^ (b - b') i) * ∏ i, y i ^ b' i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, Pi.sub_apply, Nat.sub_add_cancel (hle i)]
    rw [hsplit, pow_succ]
    refine Submodule.mul_mem_mul (ih _ hrest) ?_
    have := veronese_prod_mem 𝒜 y d hy b'
    rwa [hdeg] at this

theorem veronese_eq_pow {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {m : ℕ} (y : Fin m → A) (d : Fin m → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hy : ∀ i, y i ∈ 𝒜 (d i)) (hgen : Algebra.adjoin R (Set.range y) = ⊤)
    (c : ℕ) (hc : m * Finset.univ.lcm d ∣ c) (n : ℕ) (hn : 1 ≤ n) :
    𝒜 (n * c) = 𝒜 c ^ n := by
  classical
  have hL : ∀ i, d i ∣ Finset.univ.lcm d := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have hpeel : ∀ (n : ℕ) (b : Fin m → ℕ), 1 ≤ n → ∑ i, b i * d i = (n + 1) * c →
      ∃ b' : Fin m → ℕ, b' ≤ b ∧ ∑ i, b' i * d i = c := by
    intro n b hn hb
    by_cases hc0 : c = 0
    · exact ⟨0, fun i => Nat.zero_le _, by simp [hc0]⟩
    obtain ⟨k, hk⟩ := hc
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hc0 hk
    have hm0 : m ≠ 0 := by rintro rfl; simp at hk; exact hc0 hk
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero hm0 hk0)
    have hcj : c = (j + 1) * Finset.univ.lcm d := by
      rw [hk, ← Nat.succ_eq_add_one, ← hj]; ring
    have hmj : m ≤ j + 1 := by
      rw [← Nat.succ_eq_add_one, ← hj]
      exact Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hk0)
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    set L := Finset.univ.lcm d
    have h1 : m * L ≤ (j + 1) * L := Nat.mul_le_mul_right L hmj
    have h2 : 2 * ((j + 1) * L) ≤ (n + 1) * ((j + 1) * L) := Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * ((j + 1) * L) = 2 * (j * L) + 2 * L := by ring
    have h4 : (j + 1) * L = j * L + L := by ring
    obtain ⟨b', hle, hdeg⟩ := veronese_peel d hd L hL j b (by rw [hb, hcj]; linarith)
    exact ⟨b', hle, by rw [hdeg, hcj]⟩
  have hmain := veronese_monomial_mem 𝒜 y d hy c hpeel
  apply le_antisymm
  · intro x hx
    have key : ∀ z ∈ Submodule.span R (Submonoid.closure (Set.range y) : Set A),
        GradedAlgebra.proj 𝒜 (n * c) z ∈ 𝒜 c ^ n := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.mp hz
        rw [GradedAlgebra.proj_apply]
        by_cases hdeg : ∑ i, b i * d i = n * c
        · rw [DirectSum.decompose_of_mem_same 𝒜 (hdeg ▸ veronese_prod_mem 𝒜 y d hy b)]
          exact hmain n hn b hdeg
        · rw [DirectSum.decompose_of_mem_ne 𝒜 (veronese_prod_mem 𝒜 y d hy b) hdeg]
          exact Submodule.zero_mem _
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    have hx' : x ∈ Submodule.span R (Submonoid.closure (Set.range y) : Set A) := by
      rw [← Algebra.adjoin_eq_span, hgen]; trivial
    have := key x hx'
    rwa [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hx] at this
  · clear hmain hpeel
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [pow_succ, Submodule.mul_le]
      intro a ha b hb
      have := SetLike.mul_mem_graded (ih ha) hb
      rwa [show n * c + c = (n + 1) * c by ring] at this

end LargeCharacteristic.BlowUp
