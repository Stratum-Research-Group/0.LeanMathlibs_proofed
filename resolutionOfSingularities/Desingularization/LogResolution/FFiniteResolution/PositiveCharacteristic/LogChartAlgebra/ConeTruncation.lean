import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SaturationAdjoinTranslates
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

variable {r : ℕ} {ι : Type} [Fintype ι]

structure ConeTruncationData (Q : AddSubmonoid (Fin r → ℤ)) (G : Finset (Fin r → ℤ)) (φ : ι → ((Fin r → ℤ) →+ ℤ))
    (W : (Fin r → ℤ) →+ ℤ) (N : ℕ) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) : Prop where
  hG : AddSubmonoid.closure (G : Set (Fin r → ℤ)) = Q
  hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ φ i a
  hW : ∀ a ∈ Q, 0 ≤ W a
  hN : 0 < N
  hΓQ : Γ ⊆ Q
  hΓN : ∀ g ∈ Γ, (N : ℤ) ≤ W g
  hV : ∀ l ∈ G, 0 < W l → ∃ g ∈ Γ, W l • g = (N : ℤ) • l
  hj : j ∈ Γ

variable {Q : AddSubmonoid (Fin r → ℤ)} {G : Finset (Fin r → ℤ)} {φ : ι → ((Fin r → ℤ) →+ ℤ)}
  {W : (Fin r → ℤ) →+ ℤ} {N : ℕ} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ}

lemma ConeTruncationData.smul_sub_weight_smul_mem_closureAddTranslates (h : ConeTruncationData Q G φ W N Γ j) {a : Fin r → ℤ} (ha : a ∈ Q) :
    (N : ℤ) • a - W a • j ∈ closureAddTranslates Q Γ j := by
  rw [← h.hG] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem l hl =>
    have hlQ : l ∈ Q := h.hG ▸ AddSubmonoid.subset_closure hl
    rcases (h.hW l hlQ).lt_or_eq with hpos | h0
    · obtain ⟨g, hg, hgl⟩ := h.hV l (Finset.mem_coe.mp hl) hpos
      have : (N : ℤ) • l - W l • j = W l • (g - j) := by rw [smul_sub, hgl]
      rw [this]; exact zsmul_mem_of_nonneg hpos.le (sub_mem_closureAddTranslates hg)
    · rw [← h0, zero_smul, sub_zero]; exact mem_closureAddTranslates_of_mem (zsmul_mem_of_nonneg (by positivity) hlQ)
  | zero => simp
  | add x y _ _ h1 h2 =>
    have : (N : ℤ) • (x + y) - W (x + y) • j
        = ((N : ℤ) • x - W x • j) + ((N : ℤ) • y - W y • j) := by
      rw [map_add, add_smul, smul_add]; abel
    rw [this]; exact add_mem h1 h2

lemma ConeTruncationData.weight_eq_of_isFace (h : ConeTruncationData Q G φ W N Γ j) {F : Set (Fin r → ℤ)} (hF : IsFace (saturationAdjoin Q Γ j) F)
    (hFQ : ∀ a ∈ Q, a ∈ F → a = 0) : W j = N := by
  have hjQ := h.hΓQ h.hj
  have hle := h.hΓN j h.hj
  have hN0 : (0 : ℤ) < N := by exact_mod_cast h.hN
  by_contra hne
  have hlt : (N : ℤ) < W j := lt_of_le_of_ne hle (Ne.symm hne)
  have haQ : (W j - N) • j ∈ Q := zsmul_mem_of_nonneg (by linarith) hjQ
  have hna : -((W j - N) • j) ∈ saturationAdjoin Q Γ j := by
    have : -((W j - N) • j) = (N : ℤ) • j - W j • j := by rw [sub_smul]; abel
    rw [this]; exact mem_saturationAdjoin_of_mem_closureAddTranslates (h.smul_sub_weight_smul_mem_closureAddTranslates hjQ)
  have haF : (W j - N) • j ∈ F :=
    hF.2.2.2 _ (mem_saturationAdjoin_of_mem_closureAddTranslates (mem_closureAddTranslates_of_mem haQ)) _ hna (by simpa using hF.2.1)
  have h0 := hFQ _ haQ haF
  have hWa : W ((W j - N) • j) = (W j - N) * W j := by rw [map_zsmul, smul_eq_mul]
  rw [h0, map_zero] at hWa
  have : 0 < (W j - N) * W j := mul_pos (by linarith) (by linarith)
  linarith

lemma ConeTruncationData.weight_nonneg_of_mem_saturationAdjoin (h : ConeTruncationData Q G φ W N Γ j) (hWj : W j = N) {x : Fin r → ℤ}
    (hx : x ∈ saturationAdjoin Q Γ j) : 0 ≤ W x :=
  nonneg_int_of_mem_saturationAdjoin W h.hW (fun g hg => by rw [map_sub, hWj]; linarith [h.hΓN g hg]) hx

lemma ConeTruncationData.functional_nonneg_of_mem_saturationAdjoin (h : ConeTruncationData Q G φ W N Γ j) {i : ι} (hi : φ i j = 0) {x : Fin r → ℤ}
    (hx : x ∈ saturationAdjoin Q Γ j) : 0 ≤ φ i x :=
  nonneg_int_of_mem_saturationAdjoin (φ i) (fun a ha => (h.hQ a).1 ha i)
    (fun g hg => by rw [map_sub, hi, sub_zero]; exact (h.hQ g).1 (h.hΓQ hg) i) hx

lemma neg_le_sum_natAbs (f : ι → ℤ) (i : ι) : -(f i) ≤ ((∑ k, (f k).natAbs : ℕ) : ℤ) := by
  have h1 : (f i).natAbs ≤ ∑ k, (f k).natAbs :=
    Finset.single_le_sum (f := fun k => (f k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h2 : -(f i) ≤ ((f i).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
  have h3 : (((f i).natAbs : ℕ) : ℤ) ≤ ((∑ k, (f k).natAbs : ℕ) : ℤ) := by exact_mod_cast h1
  linarith

lemma ConeTruncationData.mem_saturationAdjoin_of_nonneg (h : ConeTruncationData Q G φ W N Γ j) (hWj : W j = N) {z : Fin r → ℤ} (hz0 : 0 ≤ W z)
    (hzφ : ∀ i, φ i j = 0 → 0 ≤ φ i z) : z ∈ saturationAdjoin Q Γ j := by
  have hjQ := h.hΓQ h.hj
  have hN0 : (0 : ℤ) < N := by exact_mod_cast h.hN
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ((∑ k, (φ k z).natAbs : ℕ) : ℤ) + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; omega
  have hmge : ∀ i, -(φ i z) + 1 ≤ m := fun i => by
    have := neg_le_sum_natAbs (fun k => φ k z) i; omega
  have hz'Q : z + m • j ∈ Q := by
    rw [h.hQ]; intro i
    rw [map_add, map_zsmul, smul_eq_mul]
    by_cases hij : φ i j = 0
    · rw [hij, mul_zero, add_zero]; exact hzφ i hij
    · have hpos : 1 ≤ φ i j := by have := (h.hQ j).1 hjQ i; omega
      have := hmge i
      nlinarith
  have hX := h.smul_sub_weight_smul_mem_closureAddTranslates hz'Q
  have hWz' : W (z + m • j) = W z + m * N := by rw [map_add, map_zsmul, hWj, smul_eq_mul]
  have hid : (W z + m * N) • z
      = m • ((N : ℤ) • (z + m • j) - (W z + m * N) • j) + (W z) • (z + m • j) := by
    module
  have hpos : 0 < W z + m * N := by nlinarith
  refine ⟨(W z + m * N).toNat, by omega, ?_⟩
  rw [← natCast_zsmul, Int.toNat_of_nonneg hpos.le, hid]
  rw [hWz'] at hX
  exact add_mem (zsmul_mem_of_nonneg (by omega) hX) (zsmul_mem_of_nonneg hz0 (mem_closureAddTranslates_of_mem hz'Q))

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation
