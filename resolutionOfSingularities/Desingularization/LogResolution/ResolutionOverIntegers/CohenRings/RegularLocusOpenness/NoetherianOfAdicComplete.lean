import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.AdicNoetherian

variable {S : Type*} [CommRing S] (x : S)

theorem span_singleton_pow_smul_top_eq (m : ℕ) :
    (Ideal.span {x} ^ m • ⊤ : Submodule S S) = Ideal.span {x ^ m} := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]

def leadingCoeffIdeal (J : Ideal S) (k : ℕ) : Ideal S where
  carrier := {a | ∃ b, x ^ k * a + x ^ (k + 1) * b ∈ J}
  add_mem' := by
    rintro a a' ⟨b, hb⟩ ⟨b', hb'⟩
    refine ⟨b + b', ?_⟩
    have : x ^ k * (a + a') + x ^ (k + 1) * (b + b') =
        (x ^ k * a + x ^ (k + 1) * b) + (x ^ k * a' + x ^ (k + 1) * b') := by ring
    rw [this]; exact J.add_mem hb hb'
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨b, hb⟩
    refine ⟨c * b, ?_⟩
    have : x ^ k * (c • a) + x ^ (k + 1) * (c * b) = c * (x ^ k * a + x ^ (k + 1) * b) := by
      rw [smul_eq_mul]; ring
    rw [this]; exact J.mul_mem_left c hb

theorem mem_leadingCoeffIdeal {J : Ideal S} {k : ℕ} {a : S} : a ∈ leadingCoeffIdeal x J k ↔ ∃ b, x ^ k * a + x ^ (k + 1) * b ∈ J :=
  Iff.rfl

theorem leadingCoeffIdeal_mono (J : Ideal S) {k l : ℕ} (h : k ≤ l) : leadingCoeffIdeal x J k ≤ leadingCoeffIdeal x J l := by
  intro a ha
  obtain ⟨b, hb⟩ := (mem_leadingCoeffIdeal x).1 ha
  obtain ⟨d, rfl⟩ : ∃ d, l = k + d := ⟨l - k, by omega⟩
  refine (mem_leadingCoeffIdeal x).2 ⟨b, ?_⟩
  have : x ^ (k + d) * a + x ^ (k + d + 1) * b = x ^ d * (x ^ k * a + x ^ (k + 1) * b) := by ring
  rw [this]; exact J.mul_mem_left _ hb

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.AdicNoetherian

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.AdicNoetherian

variable {S : Type*} [CommRing S] (x : S)

theorem exists_decomposition_pow_succ {ι : Type*} [Fintype ι] (J : Ideal S) (K : ℕ) (kf : ι → ℕ) (aa bb : ι → S)
    (_hkK : ∀ i, kf i ≤ K)
    (happ : ∀ m, ∀ a ∈ leadingCoeffIdeal x J m, ∃ r : ι → S, ∃ c, (∀ i, kf i ≠ min m K → r i = 0) ∧
      a = ∑ i, r i * aa i + x * c)
    (m : ℕ) (f' : S) (hf' : f' ∈ J) (ha : ∃ a, f' = x ^ m * a)
    (hg : ∀ i, x ^ kf i * aa i + x ^ (kf i + 1) * bb i ∈ J) :
    ∃ (r : ι → S) (f'' : S), f'' ∈ J ∧ (∃ a, f'' = x ^ (m + 1) * a) ∧
      (∀ i, ∃ d, r i = x ^ (m - K) * d) ∧
      f' = ∑ i, r i * (x ^ kf i * aa i + x ^ (kf i + 1) * bb i) + f'' := by
  obtain ⟨a, rfl⟩ := ha
  have hal : a ∈ leadingCoeffIdeal x J m := (mem_leadingCoeffIdeal x).2 ⟨0, by simpa using hf'⟩
  obtain ⟨r0, c, hr0, hac⟩ := happ m a hal
  set kk := min m K with hkk
  have hkm : kk ≤ m := min_le_left _ _
  refine ⟨fun i => r0 i * x ^ (m - kk), x ^ (m + 1) * (c - ∑ i, r0 i * bb i), ?_, ⟨_, rfl⟩, ?_, ?_⟩
  rotate_left
  · intro i
    refine ⟨r0 i * x ^ ((m - kk) - (m - K)), ?_⟩
    have h1 : m - K ≤ m - kk := by omega
    have : x ^ (m - kk) = x ^ (m - K) * x ^ ((m - kk) - (m - K)) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  · have hterm : ∀ i, r0 i * x ^ (m - kk) * (x ^ kf i * aa i + x ^ (kf i + 1) * bb i) =
        x ^ m * (r0 i * aa i) + x ^ (m + 1) * (r0 i * bb i) := by
      intro i
      by_cases hi : kf i = kk
      · rw [hi]
        obtain ⟨d, hd⟩ : ∃ d, m = kk + d := ⟨m - kk, by omega⟩
        have : m - kk = d := by omega
        rw [this, hd]; ring
      · rw [hr0 i hi]; ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hac]
    ring
  · have hterm : ∀ i, r0 i * x ^ (m - kk) * (x ^ kf i * aa i + x ^ (kf i + 1) * bb i) =
        x ^ m * (r0 i * aa i) + x ^ (m + 1) * (r0 i * bb i) := by
      intro i
      by_cases hi : kf i = kk
      · rw [hi]
        obtain ⟨d, hd⟩ : ∃ d, m = kk + d := ⟨m - kk, by omega⟩
        have : m - kk = d := by omega
        rw [this, hd]; ring
      · rw [hr0 i hi]; ring
    have hsum : ∑ i, r0 i * x ^ (m - kk) * (x ^ kf i * aa i + x ^ (kf i + 1) * bb i) ∈ J :=
      J.sum_mem (fun i _ => J.mul_mem_left _ (hg i))
    have : x ^ (m + 1) * (c - ∑ i, r0 i * bb i) =
        x ^ m * a - ∑ i, r0 i * x ^ (m - kk) * (x ^ kf i * aa i + x ^ (kf i + 1) * bb i) := by
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hac]
      ring
    rw [this]; exact J.sub_mem hf' hsum

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.AdicNoetherian

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.AdicNoetherian

variable {S : Type*} [CommRing S] (x : S)

theorem fg_of_isAdicComplete [IsAdicComplete (Ideal.span {x}) S] (hN : IsNoetherianRing (S ⧸ Ideal.span {x}))
    (J : Ideal S) : J.FG := by
  classical
  let π := Ideal.Quotient.mk (Ideal.span {x})
  let F : ℕ →o Ideal (S ⧸ Ideal.span {x}) :=
    ⟨fun k => (leadingCoeffIdeal x J k).map π, fun k l h => Ideal.map_mono (leadingCoeffIdeal_mono x J h)⟩
  obtain ⟨K, hK⟩ := monotone_stabilizes_iff_noetherian.2 hN F
  choose T hT using fun k => IsNoetherian.noetherian (F k)
  let ι := Σ k : Fin (K + 1), ↥(T k)
  have hmemF : ∀ i : ι, (i.2 : S ⧸ Ideal.span {x}) ∈ (leadingCoeffIdeal x J i.1).map π := by
    intro i
    have : (i.2 : S ⧸ Ideal.span {x}) ∈ F i.1 := by
      rw [← hT i.1]; exact Submodule.subset_span (Finset.mem_coe.2 i.2.2)
    exact this
  choose aa haa hπaa using fun i : ι =>
    (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).1 (hmemF i)
  choose bb hbb using fun i : ι => (mem_leadingCoeffIdeal x).1 (haa i)
  let kf : ι → ℕ := fun i => (i.1 : ℕ)
  have hkK : ∀ i, kf i ≤ K := fun i => Nat.lt_succ_iff.1 i.1.2
  let g : ι → S := fun i => x ^ kf i * aa i + x ^ (kf i + 1) * bb i
  have hg : ∀ i, g i ∈ J := hbb
  have happ : ∀ m, ∀ a ∈ leadingCoeffIdeal x J m, ∃ r : ι → S, ∃ c, (∀ i, kf i ≠ min m K → r i = 0) ∧
      a = ∑ i, r i * aa i + x * c := by
    intro m a ha
    set kk := min m K with hkk
    have hkkK : kk < K + 1 := by omega
    let k' : Fin (K + 1) := ⟨kk, hkkK⟩
    have hFm : F m = F k' := by
      by_cases hmK : m ≤ K
      · have : kk = m := by omega
        simp only [k', this]
      · have h1 := hK m (by omega)
        have : kk = K := by omega
        simp only [k', this]; exact h1.symm
    have hπa : π a ∈ Submodule.span (S ⧸ Ideal.span {x}) (T (k' : ℕ) : Set (S ⧸ Ideal.span {x})) := by
      rw [hT (k' : ℕ), ← hFm]; exact Ideal.mem_map_of_mem π ha
    have key0 : ∀ z ∈ Submodule.span (S ⧸ Ideal.span {x}) (T (k' : ℕ) : Set (S ⧸ Ideal.span {x})),
        ∃ r : ι → S, (∀ i, kf i ≠ kk → r i = 0) ∧ z = π (∑ i, r i * aa i) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        refine ⟨fun i => if i = ⟨k', ⟨z, hz⟩⟩ then 1 else 0, fun i hi => ?_, ?_⟩
        · dsimp only; rw [if_neg]; rintro rfl; exact hi rfl
        · dsimp only
          rw [Finset.sum_eq_single (⟨k', ⟨z, hz⟩⟩ : ι)]
          · rw [if_pos rfl, one_mul, hπaa]
          · intro b _ hb; rw [if_neg hb, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
      | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
      | add z z' _ _ h h' =>
        obtain ⟨r, hr, hrz⟩ := h
        obtain ⟨r', hr', hrz'⟩ := h'
        refine ⟨r + r', fun i hi => by simp [hr i hi, hr' i hi], ?_⟩
        rw [hrz, hrz', ← map_add, ← Finset.sum_add_distrib]
        simp only [Pi.add_apply, add_mul]
      | smul s z _ h =>
        obtain ⟨r, hr, hrz⟩ := h
        obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s
        refine ⟨fun i => s' * r i, fun i hi => by simp [hr i hi], ?_⟩
        rw [hrz, smul_eq_mul, ← map_mul, Finset.mul_sum]
        simp only [mul_assoc]
        rfl
    obtain ⟨r, hr, hrπ⟩ := key0 (π a) hπa
    have hmem : a - ∑ i, r i * aa i ∈ Ideal.span {x} := Ideal.Quotient.eq.1 hrπ
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
    exact ⟨r, c, hr, by rw [mul_comm x c, hc]; ring⟩
  refine ⟨Finset.univ.image g, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact hg i
  intro f hf
  choose R' F' hF'J hF'a hR'd hF'eq using
    fun m f' hf' ha => exists_decomposition_pow_succ x J K kf aa bb hkK happ m f' hf' ha hg
  let sq : (m : ℕ) → {f' : S // f' ∈ J ∧ ∃ a, f' = x ^ m * a} := fun m =>
    Nat.rec (motive := fun m => {f' : S // f' ∈ J ∧ ∃ a, f' = x ^ m * a}) ⟨f, hf, f, by simp⟩
      (fun m z => ⟨F' m z.1 z.2.1 z.2.2, hF'J m z.1 z.2.1 z.2.2, hF'a m z.1 z.2.1 z.2.2⟩) m
  let co : ℕ → ι → S := fun m => R' m (sq m).1 (sq m).2.1 (sq m).2.2
  let P : ℕ → ι → S := fun m i => ∑ j ∈ Finset.range m, co j i
  have hinv : ∀ m, f = ∑ i, P m i * g i + (sq m).1 := by
    intro m
    induction m with
    | zero => simp [P, sq]
    | succ m ih =>
      have h1 := hF'eq m (sq m).1 (sq m).2.1 (sq m).2.2
      have h2 : (sq (m + 1)).1 = F' m (sq m).1 (sq m).2.1 (sq m).2.2 := rfl
      rw [← h2] at h1
      nth_rewrite 1 [ih]
      rw [h1]
      simp only [P, Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]
      simp only [co, g]
      ring
  have hcauchy : ∀ i m n, m ≤ n → P (n + K) i - P (m + K) i ∈ Ideal.span {x ^ m} := by
    intro i m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have hs : P (n + 1 + K) i = P (n + K) i + co (n + K) i := by
        simp only [P]
        rw [show n + 1 + K = (n + K) + 1 by omega, Finset.sum_range_succ]
      rw [hs, show P (n + K) i + co (n + K) i - P (m + K) i =
        (P (n + K) i - P (m + K) i) + co (n + K) i by ring]
      refine Ideal.add_mem _ ih ?_
      obtain ⟨d, hd⟩ := hR'd (n + K) (sq (n + K)).1 (sq (n + K)).2.1 (sq (n + K)).2.2 i
      rw [show co (n + K) i = x ^ (n + K - K) * d from hd, show n + K - K = m + (n - m) by omega,
        pow_add, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hlim : ∀ i, ∃ L : S, ∀ n, P (n + K) i - L ∈ Ideal.span {x ^ n} := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {x}) (fun n => P (n + K) i)
      (fun {m n} hmn => by
        rw [SModEq.sub_mem, span_singleton_pow_smul_top_eq]
        have := hcauchy i m n hmn
        rw [show P (m + K) i - P (n + K) i = -(P (n + K) i - P (m + K) i) by ring]
        exact (Ideal.span {x ^ m}).neg_mem this)
    refine ⟨L, fun n => ?_⟩
    have := SModEq.sub_mem.1 (hL n)
    rwa [span_singleton_pow_smul_top_eq] at this
  choose L hL using hlim
  have hfL : f = ∑ i, L i * g i := by
    rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := Ideal.span {x}) _ (fun n => ?_)
    rw [SModEq.sub_mem, sub_zero, span_singleton_pow_smul_top_eq]
    have e : f - ∑ i, L i * g i = ∑ i, (P (n + K) i - L i) * g i + (sq (n + K)).1 := by
      nth_rewrite 1 [hinv (n + K)]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (hL i n))) ?_
    obtain ⟨a, ha⟩ := (sq (n + K)).2.2
    rw [ha, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [hfL]
  refine Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Submodule.subset_span ?_))
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem g (Finset.mem_univ i))

theorem isNoetherianRing_of_isAdicComplete [IsAdicComplete (Ideal.span {x}) S]
    (hN : IsNoetherianRing (S ⧸ Ideal.span {x})) : IsNoetherianRing S :=
  ⟨fun J => fg_of_isAdicComplete x hN J⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.AdicNoetherian
