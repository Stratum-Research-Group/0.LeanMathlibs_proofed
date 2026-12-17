import Mathlib

open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FaceDerivations

variable {r : ℕ} {K : Type*} [Field K]

def MemFace (Q : AddSubmonoid (Fin r → ℤ)) (κ : (Fin r → ℤ) → K) (q : Fin r → ℤ) : Prop := q ∈ Q ∧ κ q ≠ 0

def GeneratesModuloFace (Q : AddSubmonoid (Fin r → ℤ)) (κ : (Fin r → ℤ) → K) (T : Finset (Fin r → ℤ)) : Prop :=
  ∀ a ∈ Q, ∃ (d : (Fin r → ℤ) → ℕ) (f₁ f₂ : Fin r → ℤ), MemFace Q κ f₁ ∧ MemFace Q κ f₂ ∧
    a + f₂ = f₁ + ∑ u ∈ T, d u • u

def IsGeneratingOffFace (Q : AddSubmonoid (Fin r → ℤ)) (κ : (Fin r → ℤ) → K) (T : Finset (Fin r → ℤ)) : Prop :=
  (∀ u ∈ T, u ∈ Q ∧ κ u = 0) ∧ GeneratesModuloFace Q κ T

variable {Q : AddSubmonoid (Fin r → ℤ)} {κ : (Fin r → ℤ) → K}

theorem apply_nsmul_eq_pow (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) {a : Fin r → ℤ} (ha : a ∈ Q)
    (n : ℕ) : κ (n • a) = κ a ^ n := by
  induction n with
  | zero => rw [zero_smul, h0, pow_zero]
  | succ n ih => rw [succ_nsmul, hmul _ (Q.nsmul_mem ha n) _ ha, ih, pow_succ]

theorem add_sum_mem_and_apply_eq_mul_prod (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) (Y : Fin r → ℤ) (hY : Y ∈ Q)
    (T : Finset (Fin r → ℤ)) (hT : ∀ u ∈ T, u ∈ Q) (e : (Fin r → ℤ) → ℕ) :
    Y + ∑ u ∈ T, e u • u ∈ Q ∧ κ (Y + ∑ u ∈ T, e u • u) = κ Y * ∏ u ∈ T, κ u ^ e u := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hY
  | @insert a s ha ih =>
    have hs : ∀ u ∈ s, u ∈ Q := fun u hu => hT u (Finset.mem_insert_of_mem hu)
    have haQ : a ∈ Q := hT a (Finset.mem_insert_self a s)
    obtain ⟨h1, h2⟩ := ih hs
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have he : Y + (e a • a + ∑ u ∈ s, e u • u) = (Y + ∑ u ∈ s, e u • u) + e a • a := by abel
    rw [he]
    refine ⟨Q.add_mem h1 (Q.nsmul_mem haQ _), ?_⟩
    rw [hmul _ h1 _ (Q.nsmul_mem haQ _), h2, apply_nsmul_eq_pow hmul h0 haQ]
    ring

theorem memFace_zero (h0 : κ 0 = 1) : MemFace Q κ 0 := ⟨Q.zero_mem, by rw [h0]; exact one_ne_zero⟩

theorem memFace_add (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) {a b : Fin r → ℤ} (ha : MemFace Q κ a)
    (hb : MemFace Q κ b) : MemFace Q κ (a + b) :=
  ⟨Q.add_mem ha.1 hb.1, by rw [hmul _ ha.1 _ hb.1]; exact mul_ne_zero ha.2 hb.2⟩

theorem memFace_nsmul (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) {a : Fin r → ℤ}
    (ha : MemFace Q κ a) (n : ℕ) : MemFace Q κ (n • a) :=
  ⟨Q.nsmul_mem ha.1 n, by rw [apply_nsmul_eq_pow hmul h0 ha.1]; exact pow_ne_zero _ ha.2⟩

theorem memFace_of_memFace_add (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) {a b : Fin r → ℤ} (ha : a ∈ Q) (hb : b ∈ Q)
    (h : MemFace Q κ (a + b)) : MemFace Q κ a :=
  ⟨ha, fun h' => h.2 (by rw [hmul _ ha _ hb, h', zero_mul])⟩

theorem memFace_sum (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) (T : Finset (Fin r → ℤ))
    (e : (Fin r → ℤ) → ℕ) (hT : ∀ u ∈ T, MemFace Q κ u) : MemFace Q κ (∑ u ∈ T, e u • u) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using memFace_zero (Q := Q) h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memFace_add hmul (memFace_nsmul hmul h0 (hT a (Finset.mem_insert_self a s)) _)
      (ih fun u hu => hT u (Finset.mem_insert_of_mem hu))

theorem exists_isGeneratingOffFace (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) (hQ : Q.FG) :
    ∃ T, IsGeneratingOffFace Q κ T := by
  classical
  obtain ⟨G, hG, -⟩ := hQ.exists_minimal_closure_eq
  have hGQ : ∀ g ∈ G, g ∈ Q := fun g hg => by rw [← hG]; exact AddSubmonoid.subset_closure (Finset.mem_coe.2 hg)
  refine ⟨G.filter (fun g => ¬ MemFace Q κ g), fun u hu => ?_, fun a ha => ?_⟩
  · rw [Finset.mem_filter] at hu
    exact ⟨hGQ u hu.1, by by_contra h; exact hu.2 ⟨hGQ u hu.1, h⟩⟩
  · rw [← hG, AddSubmonoid.mem_closure_finset] at ha
    obtain ⟨n, -, rfl⟩ := ha
    refine ⟨n, ∑ g ∈ G.filter (fun g => MemFace Q κ g), n g • g, 0,
      memFace_sum hmul h0 _ n (fun u hu => (Finset.mem_filter.1 hu).2), memFace_zero h0, ?_⟩
    rw [add_zero, Finset.sum_filter_add_sum_filter_not]

theorem exists_isGeneratingOffFace_card_minimal (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) (hQ : Q.FG) :
    ∃ T, IsGeneratingOffFace Q κ T ∧ ∀ T', IsGeneratingOffFace Q κ T' → T.card ≤ T'.card := by
  classical
  have hex : ∃ n, ∃ T, IsGeneratingOffFace Q κ T ∧ T.card = n := by
    obtain ⟨T, hT⟩ := exists_isGeneratingOffFace hmul h0 hQ
    exact ⟨_, T, hT, rfl⟩
  obtain ⟨T, hT, hc⟩ := Nat.find_spec hex
  exact ⟨T, hT, fun T' hT' => hc ▸ Nat.find_min' hex ⟨T', hT', rfl⟩⟩

theorem isGeneratingOffFace_erase (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) {T : Finset (Fin r → ℤ)}
    (hT : IsGeneratingOffFace Q κ T) {t : Fin r → ℤ} (ht : t ∈ T) {X Y : Fin r → ℤ} (hX : MemFace Q κ X) (hY : MemFace Q κ Y)
    (c : (Fin r → ℤ) → ℕ) (h : t + X = Y + ∑ u ∈ T.erase t, c u • u) : IsGeneratingOffFace Q κ (T.erase t) := by
  classical
  refine ⟨fun u hu => hT.1 u (Finset.mem_of_mem_erase hu), fun a ha => ?_⟩
  obtain ⟨d, f₁, f₂, h₁, h₂, hs⟩ := hT.2 a ha
  refine ⟨fun u => d u + d t * c u, f₁ + d t • Y, f₂ + d t • X, memFace_add hmul h₁ (memFace_nsmul hmul h0 hY _),
    memFace_add hmul h₂ (memFace_nsmul hmul h0 hX _), ?_⟩
  have hD : ∑ u ∈ T, d u • u = d t • t + ∑ u ∈ T.erase t, d u • u := (Finset.add_sum_erase T _ ht).symm
  rw [hD] at hs
  have h' : d t • t + d t • X = d t • Y + ∑ u ∈ T.erase t, (d t * c u) • u := by
    rw [← smul_add, h, smul_add, Finset.smul_sum]
    simp_rw [mul_smul]
  have hsplit : ∑ u ∈ T.erase t, (d u + d t * c u) • u =
      ∑ u ∈ T.erase t, d u • u + ∑ u ∈ T.erase t, (d t * c u) • u := by
    rw [← Finset.sum_add_distrib]; simp_rw [add_smul]
  rw [hsplit]
  calc a + (f₂ + d t • X) = (a + f₂) + d t • X := by abel
    _ = f₁ + (d t • t + ∑ u ∈ T.erase t, d u • u) + d t • X := by rw [hs]
    _ = f₁ + ∑ u ∈ T.erase t, d u • u + (d t • t + d t • X) := by abel
    _ = _ := by rw [h']; abel

theorem coeff_eq_zero_of_memFace_eq_add_sum (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) {T : Finset (Fin r → ℤ)}
    (hT : IsGeneratingOffFace Q κ T) {X Y : Fin r → ℤ} (hX : MemFace Q κ X) (hY : Y ∈ Q) (e : (Fin r → ℤ) → ℕ)
    (h : X = Y + ∑ u ∈ T, e u • u) : ∀ u ∈ T, e u = 0 := by
  intro u hu
  by_contra hne
  have hTQ : ∀ v ∈ T, v ∈ Q := fun v hv => (hT.1 v hv).1
  have h2 := (add_sum_mem_and_apply_eq_mul_prod hmul h0 Y hY T hTQ e).2
  rw [← h] at h2
  apply hX.2
  rw [h2, Finset.prod_eq_zero hu (by rw [(hT.1 u hu).2, zero_pow hne]), mul_zero]

theorem coeff_eq_single_of_add_eq_add_sum (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) {T : Finset (Fin r → ℤ)}
    (hT : IsGeneratingOffFace Q κ T) (hmin : ∀ T', IsGeneratingOffFace Q κ T' → T.card ≤ T'.card) {t : Fin r → ℤ} (ht : t ∈ T)
    {X Y : Fin r → ℤ} (hX : MemFace Q κ X) (hY : MemFace Q κ Y) (D : (Fin r → ℤ) → ℕ)
    (h : t + X = Y + ∑ u ∈ T, D u • u) : D t = 1 ∧ ∀ u ∈ T, u ≠ t → D u = 0 := by
  classical
  have hD : ∑ u ∈ T, D u • u = D t • t + ∑ u ∈ T.erase t, D u • u := (Finset.add_sum_erase T _ ht).symm
  rw [hD] at h
  rcases Nat.eq_zero_or_pos (D t) with h0t | hpos
  · exfalso
    rw [h0t, zero_smul, zero_add] at h
    have hg := isGeneratingOffFace_erase hmul h0 hT ht hX hY D h
    have hc := hmin _ hg
    rw [Finset.card_erase_of_mem ht] at hc
    have hc' : 0 < T.card := Finset.card_pos.2 ⟨t, ht⟩
    omega
  · obtain ⟨k, hk⟩ : ∃ k, D t = k + 1 := ⟨D t - 1, by omega⟩
    obtain ⟨e, het, heu⟩ : ∃ e : (Fin r → ℤ) → ℕ, e t = k ∧ ∀ u, u ≠ t → e u = D u :=
      ⟨Function.update D t k, by simp, fun u hu => by simp [hu]⟩
    have he : X = Y + ∑ u ∈ T, e u • u := by
      have hE : ∑ u ∈ T, e u • u = e t • t + ∑ u ∈ T.erase t, e u • u := (Finset.add_sum_erase T _ ht).symm
      have hS : ∑ u ∈ T.erase t, e u • u = ∑ u ∈ T.erase t, D u • u :=
        Finset.sum_congr rfl fun u hu => by rw [heu u (Finset.ne_of_mem_erase hu)]
      rw [hE, hS, het]
      rw [hk, succ_nsmul] at h
      have h2 : t + X = t + (Y + (k • t + ∑ u ∈ T.erase t, D u • u)) := by rw [h]; abel
      exact add_left_cancel h2
    have hz := coeff_eq_zero_of_memFace_eq_add_sum hmul h0 hT hX hY.1 e he
    refine ⟨by have := hz t ht; omega, fun u hu hne => ?_⟩
    rw [← heu u hne]
    exact hz u hu

variable (Q κ) in
noncomputable def faceDerivation (t q : Fin r → ℤ) : K := by
  classical
  exact if h : ∃ p : (Fin r → ℤ) × (Fin r → ℤ), MemFace Q κ p.1 ∧ MemFace Q κ p.2 ∧ q + p.1 = t + p.2 then
    κ h.choose.2 / κ h.choose.1 else 0

theorem faceDerivation_eq_div (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) {t q f f' : Fin r → ℤ} (hf : MemFace Q κ f)
    (hf' : MemFace Q κ f') (h : q + f = t + f') : faceDerivation Q κ t q = κ f' / κ f := by
  classical
  have hex : ∃ p : (Fin r → ℤ) × (Fin r → ℤ), MemFace Q κ p.1 ∧ MemFace Q κ p.2 ∧ q + p.1 = t + p.2 :=
    ⟨(f, f'), hf, hf', h⟩
  unfold faceDerivation
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  set p := hex.choose
  rw [div_eq_div_iff h1.2 hf.2, ← hmul _ h2.1 _ hf.1, ← hmul _ hf'.1 _ h1.1]
  congr 1
  have h4 : t + (p.2 + f) = t + (f' + p.1) := by
    calc t + (p.2 + f) = (t + p.2) + f := by abel
      _ = (q + p.1) + f := by rw [h3]
      _ = (q + f) + p.1 := by abel
      _ = (t + f') + p.1 := by rw [h]
      _ = t + (f' + p.1) := by abel
  exact add_left_cancel h4

theorem faceDerivation_eq_zero_of_not_exists {t q : Fin r → ℤ}
    (hn : ¬ ∃ p : (Fin r → ℤ) × (Fin r → ℤ), MemFace Q κ p.1 ∧ MemFace Q κ p.2 ∧ q + p.1 = t + p.2) :
    faceDerivation Q κ t q = 0 := by
  classical
  unfold faceDerivation
  rw [dif_neg hn]

theorem faceDerivation_eq_zero_of_memFace (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) {t q : Fin r → ℤ} (ht : t ∈ Q)
    (hκt : κ t = 0) (hq : MemFace Q κ q) : faceDerivation Q κ t q = 0 := by
  apply faceDerivation_eq_zero_of_not_exists
  rintro ⟨p, hf, hf', h⟩
  have h2 : κ (q + p.1) = κ (t + p.2) := by rw [h]
  rw [hmul _ hq.1 _ hf.1, hmul _ ht _ hf'.1, hκt, zero_mul] at h2
  exact mul_ne_zero hq.2 hf.2 h2

theorem faceDerivation_add_of_memFace_left (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) {t a b : Fin r → ℤ} (ha : MemFace Q κ a)
    (_hb : b ∈ Q) : faceDerivation Q κ t (a + b) = κ a * faceDerivation Q κ t b := by
  classical
  by_cases hex : ∃ p : (Fin r → ℤ) × (Fin r → ℤ), MemFace Q κ p.1 ∧ MemFace Q κ p.2 ∧ b + p.1 = t + p.2
  · obtain ⟨p, h1, h2, h3⟩ := hex
    have h4 : a + b + p.1 = t + (p.2 + a) := by
      rw [show t + (p.2 + a) = (t + p.2) + a by abel, ← h3]; abel
    rw [faceDerivation_eq_div hmul h1 h2 h3, faceDerivation_eq_div hmul h1 (memFace_add hmul h2 ha) h4, hmul _ h2.1 _ ha.1]
    ring
  · rw [faceDerivation_eq_zero_of_not_exists hex, mul_zero]
    apply faceDerivation_eq_zero_of_not_exists
    rintro ⟨p, h1, h2, h3⟩
    refine hex ⟨(a + p.1, p.2), memFace_add hmul ha h1, h2, ?_⟩
    show b + (a + p.1) = t + p.2
    rw [← h3]; abel

theorem faceDerivation_add (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) {T : Finset (Fin r → ℤ)}
    (hT : IsGeneratingOffFace Q κ T) (hmin : ∀ T', IsGeneratingOffFace Q κ T' → T.card ≤ T'.card) {t : Fin r → ℤ} (ht : t ∈ T)
    {a b : Fin r → ℤ} (ha : a ∈ Q) (hb : b ∈ Q) :
    faceDerivation Q κ t (a + b) = κ a * faceDerivation Q κ t b + κ b * faceDerivation Q κ t a := by
  classical
  have htQ := (hT.1 t ht).1
  have hκt := (hT.1 t ht).2
  by_cases hFa : κ a = 0 <;> by_cases hFb : κ b = 0
  · rw [hFa, hFb, zero_mul, zero_mul, add_zero]
    apply faceDerivation_eq_zero_of_not_exists
    rintro ⟨p, h1, h2, h3⟩
    obtain ⟨d, e₁, e₂, he₁, he₂, hd⟩ := hT.2 a ha
    obtain ⟨d', e₁', e₂', he₁', he₂', hd'⟩ := hT.2 b hb
    have hsum : ∑ u ∈ T, (d u + d' u) • u = ∑ u ∈ T, d u • u + ∑ u ∈ T, d' u • u := by
      rw [← Finset.sum_add_distrib]; simp_rw [add_smul]
    have heq : t + (p.2 + e₂ + e₂') = (p.1 + e₁ + e₁') + ∑ u ∈ T, (d u + d' u) • u := by
      have h5 : t + (p.2 + e₂ + e₂') = (a + e₂) + (b + e₂') + p.1 := by
        rw [show t + (p.2 + e₂ + e₂') = (t + p.2) + e₂ + e₂' by abel, ← h3]; abel
      rw [h5, hd, hd', hsum]; abel
    obtain ⟨hk1, hk2⟩ := coeff_eq_single_of_add_eq_add_sum hmul h0 hT hmin ht (memFace_add hmul (memFace_add hmul h2 he₂) he₂')
      (memFace_add hmul (memFace_add hmul h1 he₁) he₁') _ heq
    rcases Nat.eq_zero_or_pos (d t) with hdt | hdt
    · have hz : ∀ u ∈ T, d u = 0 := fun u hu => by
        by_cases hut : u = t
        · rw [hut, hdt]
        · have := hk2 u hu hut; omega
      have hS : ∑ u ∈ T, d u • u = 0 := Finset.sum_eq_zero fun u hu => by rw [hz u hu, zero_smul]
      rw [hS, add_zero] at hd
      exact (memFace_of_memFace_add hmul ha he₂.1 (hd ▸ he₁)).2 hFa
    · have hz : ∀ u ∈ T, d' u = 0 := fun u hu => by
        by_cases hut : u = t
        · rw [hut]; omega
        · have := hk2 u hu hut; omega
      have hS : ∑ u ∈ T, d' u • u = 0 := Finset.sum_eq_zero fun u hu => by rw [hz u hu, zero_smul]
      rw [hS, add_zero] at hd'
      exact (memFace_of_memFace_add hmul hb he₂'.1 (hd' ▸ he₁')).2 hFb
  · rw [hFa, zero_mul, zero_add, add_comm a b, faceDerivation_add_of_memFace_left hmul ⟨hb, hFb⟩ ha]
  · rw [hFb, zero_mul, add_zero, faceDerivation_add_of_memFace_left hmul ⟨ha, hFa⟩ hb]
  · rw [faceDerivation_eq_zero_of_memFace hmul htQ hκt ⟨ha, hFa⟩, faceDerivation_eq_zero_of_memFace hmul htQ hκt ⟨hb, hFb⟩,
      faceDerivation_eq_zero_of_memFace hmul htQ hκt (memFace_add hmul ⟨ha, hFa⟩ ⟨hb, hFb⟩)]
    ring

theorem faceDerivation_self (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) (t : Fin r → ℤ) :
    faceDerivation Q κ t t = 1 := by
  rw [faceDerivation_eq_div hmul (memFace_zero h0) (memFace_zero h0) rfl, h0, div_one]

theorem faceDerivation_eq_zero_of_ne (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) {T : Finset (Fin r → ℤ)}
    (hT : IsGeneratingOffFace Q κ T) (hmin : ∀ T', IsGeneratingOffFace Q κ T' → T.card ≤ T'.card) {t u : Fin r → ℤ} (ht : t ∈ T)
    (hu : u ∈ T) (hne : u ≠ t) : faceDerivation Q κ t u = 0 := by
  classical
  apply faceDerivation_eq_zero_of_not_exists
  rintro ⟨p, h1, h2, h3⟩
  have hs : ∑ v ∈ T, (if v = u then 1 else 0) • v = u := by
    simp [ite_smul, Finset.sum_ite_eq', hu]
  have heq : t + p.2 = p.1 + ∑ v ∈ T, (if v = u then 1 else 0) • v := by
    rw [hs, ← h3]; abel
  have := (coeff_eq_single_of_add_eq_add_sum hmul h0 hT hmin ht h2 h1 _ heq).1
  by_cases htu : t = u
  · exact hne htu.symm
  · rw [if_neg htu] at this; exact absurd this zero_ne_one

theorem exists_isGeneratingOffFace_dual_derivations (hmul : ∀ a ∈ Q, ∀ b ∈ Q, κ (a + b) = κ a * κ b) (h0 : κ 0 = 1) (hQ : Q.FG) :
    ∃ T : Finset (Fin r → ℤ), IsGeneratingOffFace Q κ T ∧
      ∀ t ∈ T, ∃ δ : (Fin r → ℤ) → K, (∀ a ∈ Q, ∀ b ∈ Q, δ (a + b) = κ a * δ b + κ b * δ a) ∧ δ t = 1 ∧
        ∀ u ∈ T, u ≠ t → δ u = 0 := by
  obtain ⟨T, hT, hmin⟩ := exists_isGeneratingOffFace_card_minimal hmul h0 hQ
  exact ⟨T, hT, fun t ht => ⟨faceDerivation Q κ t, fun a ha b hb => faceDerivation_add hmul h0 hT hmin ht ha hb,
    faceDerivation_self hmul h0 t, fun u hu hne => faceDerivation_eq_zero_of_ne hmul h0 hT hmin ht hu hne⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FaceDerivations
