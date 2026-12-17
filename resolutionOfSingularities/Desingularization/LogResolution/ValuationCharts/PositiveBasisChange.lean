import Desingularization.LogResolution.LocalMonomialization.ChartHenselizationProperties
open Finset

namespace Desingularization.LogResolution.LocalUniformizationCharts

namespace PositiveBasisChange

variable {r : ℕ}

def weightedSum (h : Fin r → ℝ) (c : Fin r → ℤ) : ℝ := ∑ k, (c k : ℝ) * h k

def WeightedSumInjective (h : Fin r → ℝ) : Prop := ∀ c, weightedSum h c = 0 → c = 0

lemma weightedSum_add (h : Fin r → ℝ) (c d : Fin r → ℤ) : weightedSum h (c + d) = weightedSum h c + weightedSum h d := by
  simp [weightedSum, add_mul, Finset.sum_add_distrib]

lemma weightedSum_sub (h : Fin r → ℝ) (c d : Fin r → ℤ) : weightedSum h (c - d) = weightedSum h c - weightedSum h d := by
  simp [weightedSum, sub_mul, Finset.sum_sub_distrib]

lemma weightedSum_single (h : Fin r → ℝ) (j : Fin r) (n : ℤ) : weightedSum h (Pi.single j n) = n * h j := by
  simp [weightedSum, Pi.single_apply]

lemma weightedSum_update (h : Fin r → ℝ) (i : Fin r) (x : ℝ) (c : Fin r → ℤ) :
    weightedSum (Function.update h i x) c = weightedSum h c + c i * (x - h i) := by
  have : Function.update h i x = h + Pi.single i (x - h i) := by
    ext k; by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk, hk]
  rw [this]; simp [weightedSum, mul_add, Finset.sum_add_distrib, Pi.single_apply]

def transvectionEquiv (i j : Fin r) (hij : i ≠ j) : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) where
  toFun c := c + Pi.single j (c i)
  invFun c := c - Pi.single j (c i)
  map_add' c d := by
    ext k; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> ring
  map_smul' n c := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv c := by
    ext k; simp [Pi.single_apply, hij]
  right_inv c := by
    ext k; simp [Pi.single_apply, hij]

lemma transvectionEquiv_apply (i j : Fin r) (hij : i ≠ j) (c : Fin r → ℤ) : transvectionEquiv i j hij c = c + Pi.single j (c i) := rfl

lemma transvectionEquiv_eq_update (i j : Fin r) (hij : i ≠ j) (c : Fin r → ℤ) :
    transvectionEquiv i j hij c = Function.update c j (c j + c i) := by
  ext k; by_cases hk : k = j
  · subst hk; simp [transvectionEquiv_apply]
  · simp [transvectionEquiv_apply, hk]

def IsPositiveBasisChange (h : Fin r → ℝ) (e : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) (h' : Fin r → ℝ) : Prop :=
  (∀ c, weightedSum h' (e c) = weightedSum h c) ∧ (∀ c, 0 ≤ c → c ≤ e c) ∧ ∀ k, 0 < h' k

lemma IsPositiveBasisChange.refl {h : Fin r → ℝ} (hp : ∀ k, 0 < h k) : IsPositiveBasisChange h (LinearEquiv.refl ℤ _) h :=
  ⟨fun _ => rfl, fun _ _ => le_rfl, hp⟩

lemma IsPositiveBasisChange.trans {h h1 h2 : Fin r → ℝ} {e1 e2 : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)}
    (s1 : IsPositiveBasisChange h e1 h1) (s2 : IsPositiveBasisChange h1 e2 h2) : IsPositiveBasisChange h (e1.trans e2) h2 := by
  refine ⟨fun c => ?_, fun c hc => ?_, s2.2.2⟩
  · simp only [LinearEquiv.trans_apply]; rw [s2.1, s1.1]
  · have := s1.2.1 c hc
    exact this.trans (s2.2.1 _ (hc.trans this))

lemma weightedSumInjective_of_weightedSum_eq {h h' : Fin r → ℝ} {e : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)}
    (he : ∀ c, weightedSum h' (e c) = weightedSum h c) (hi : WeightedSumInjective h) : WeightedSumInjective h' := by
  intro c hc
  have h2 : e.symm c = 0 := hi (e.symm c) (by rw [← he, e.apply_symm_apply, hc])
  exact (LinearEquiv.map_eq_zero_iff e.symm).1 h2

lemma ne_of_weightedSumInjective {h : Fin r → ℝ} (hi : WeightedSumInjective h) {i j : Fin r} (hij : i ≠ j) : h i ≠ h j := by
  intro heq
  have := hi (Pi.single i 1 - Pi.single j 1) (by rw [weightedSum_sub, weightedSum_single, weightedSum_single, heq]; ring)
  have h2 := congrFun this i
  simp [hij] at h2

lemma isPositiveBasisChange_transvectionEquiv {h : Fin r → ℝ} (hp : ∀ k, 0 < h k) {i j : Fin r} (hij : i ≠ j) (hlt : h j < h i) :
    IsPositiveBasisChange h (transvectionEquiv i j hij) (Function.update h i (h i - h j)) := by
  refine ⟨fun c => ?_, fun c hc => ?_, fun k => ?_⟩
  · have hTi : (c + Pi.single j (c i) : Fin r → ℤ) i = c i := by simp [Pi.single_apply, hij]
    rw [transvectionEquiv_apply, weightedSum_update, weightedSum_add, weightedSum_single, hTi]; ring
  · intro k
    have h0 := hc i
    simp only [Pi.zero_apply] at h0
    simp only [transvectionEquiv_apply, Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  · by_cases hk : k = i
    · subst hk; simp; linarith
    · rw [Function.update_of_ne hk]; exact hp k

lemma exists_pos_of_weightedSum_pos {h : Fin r → ℝ} {a : Fin r → ℤ} (hp : ∀ k, 0 < h k) (hv : 0 < weightedSum h a) :
    ∃ i, 0 < a i := by
  by_contra hc; push Not at hc
  have : weightedSum h a ≤ 0 := Finset.sum_nonpos fun k _ => by
    have h1 : (a k : ℝ) ≤ 0 := by exact_mod_cast hc k
    nlinarith [hp k]
  linarith

lemma exists_isPositiveBasisChange_pos_apply_of_lt_nat_mul (i j : Fin r) (hij : i ≠ j) : ∀ n : ℕ, ∀ (h : Fin r → ℝ) (a : Fin r → ℤ), (∀ k, 0 < h k) →
    WeightedSumInjective h → 0 ≤ a → 0 < a i → h j < n * h i → ∃ e h', IsPositiveBasisChange h e h' ∧ 0 < e a j := by
  intro n
  induction n with
  | zero => intro h a hp _ _ _ hn; simp at hn; linarith [hp j]
  | succ n ih =>
    intro h a hp hI ha hai hn
    rcases lt_or_gt_of_ne (ne_of_weightedSumInjective hI (Ne.symm hij)) with hlt | hgt
    · refine ⟨_, _, isPositiveBasisChange_transvectionEquiv hp hij hlt, ?_⟩
      have h0 := ha j
      simp only [Pi.zero_apply] at h0
      rw [transvectionEquiv_eq_update]; simp; omega
    · have s := isPositiveBasisChange_transvectionEquiv hp (Ne.symm hij) hgt
      have q1 : 0 < (transvectionEquiv j i (Ne.symm hij) a) i := by
        have h0 := ha j
        simp only [Pi.zero_apply] at h0
        rw [transvectionEquiv_eq_update]; simp; omega
      have q2 : Function.update h j (h j - h i) j < n * Function.update h j (h j - h i) i := by
        rw [Function.update_self, Function.update_of_ne hij]
        push_cast at hn; linarith
      obtain ⟨e, h', s2, hpos⟩ := ih _ (transvectionEquiv j i (Ne.symm hij) a) s.2.2 (weightedSumInjective_of_weightedSum_eq s.1 hI)
        (le_trans ha (s.2.1 a ha)) q1 q2
      exact ⟨_, _, s.trans s2, by simpa using hpos⟩

lemma exists_isPositiveBasisChange_pos_apply_of_nonneg {h : Fin r → ℝ} {a : Fin r → ℤ} (hp : ∀ k, 0 < h k) (hI : WeightedSumInjective h) (ha : 0 ≤ a)
    {i j : Fin r} (hij : i ≠ j) (hai : 0 < a i) : ∃ e h', IsPositiveBasisChange h e h' ∧ 0 < e a j := by
  obtain ⟨n, hn⟩ := exists_nat_gt (h j / h i)
  exact exists_isPositiveBasisChange_pos_apply_of_lt_nat_mul i j hij n h a hp hI ha hai (by rwa [div_lt_iff₀ (hp i)] at hn)

lemma exists_isPositiveBasisChange_pos_on_of_nonneg {h : Fin r → ℝ} {a : Fin r → ℤ} (hp : ∀ k, 0 < h k) (hI : WeightedSumInjective h) (ha : 0 ≤ a) {i : Fin r}
    (hai : 0 < a i) (J : Finset (Fin r)) : ∃ e h', IsPositiveBasisChange h e h' ∧ ∀ j ∈ J, 0 < e a j := by
  induction J using Finset.induction_on with
  | empty => exact ⟨_, _, IsPositiveBasisChange.refl hp, by simp⟩
  | insert j J hj ih =>
    obtain ⟨e1, h1, s1, hJ⟩ := ih
    have ha1 : 0 ≤ e1 a := le_trans ha (s1.2.1 a ha)
    have hai1 : 0 < e1 a i := lt_of_lt_of_le hai (s1.2.1 a ha i)
    by_cases hji : j = i
    · subst hji
      refine ⟨e1, h1, s1, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      exacts [hai1, hJ k hk]
    · obtain ⟨e2, h2, s2, hpos⟩ := exists_isPositiveBasisChange_pos_apply_of_nonneg s1.2.2 (weightedSumInjective_of_weightedSum_eq s1.1 hI) ha1 (Ne.symm hji) hai1
      refine ⟨_, _, s1.trans s2, fun k hk => ?_⟩
      simp only [LinearEquiv.trans_apply]
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hpos
      · exact lt_of_lt_of_le (hJ k hk) (s2.2.1 _ ha1 k)

def maxCountMeasure (f : Fin r → ℕ) : ℕ := (univ.sup f) * (r + 1) + (univ.filter (fun k => f k = univ.sup f)).card

lemma sup_univ_eq_of_forall_le (f : Fin r → ℕ) (i : Fin r) (hi : ∀ k, f k ≤ f i) : univ.sup f = f i :=
  le_antisymm (Finset.sup_le fun k _ => hi k) (Finset.le_sup (mem_univ i))

lemma maxCountMeasure_update_lt (f : Fin r → ℕ) (m : Fin r) (x : ℕ) (hm : f m = univ.sup f) (hx : x < f m) :
    maxCountMeasure (Function.update f m x) < maxCountMeasure f := by
  have hle : univ.sup (Function.update f m x) ≤ univ.sup f := by
    apply Finset.sup_le; intro k _
    by_cases hk : k = m
    · subst hk; simp; omega
    · rw [Function.update_of_ne hk]; exact Finset.le_sup (mem_univ k)
  rcases lt_or_eq_of_le hle with hlt | heq
  · unfold maxCountMeasure
    have c1 : (univ.filter (fun k => Function.update f m x k =
        univ.sup (Function.update f m x))).card ≤ r := by
      simpa using Finset.card_filter_le univ
        (fun k => Function.update f m x k = univ.sup (Function.update f m x))
    have h3 : univ.sup (Function.update f m x) * (r + 1) + (r + 1) ≤ univ.sup f * (r + 1) := by
      have := Nat.mul_le_mul_right (r + 1) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this; exact this
    omega
  · have hsub : univ.filter (fun k => Function.update f m x k = univ.sup f) ⊂
        univ.filter (fun k => f k = univ.sup f) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨m, by simp [hm], ?_⟩
        simp; omega
      · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢
        by_cases hkm : k = m
        · subst hkm; simp at hk; omega
        · rw [Function.update_of_ne hkm] at hk; exact hk
    have := Finset.card_lt_card hsub
    unfold maxCountMeasure; rw [heq]; omega

lemma maxCountMeasure_update_eq (f : Fin r → ℕ) (m k : Fin r) (x : ℕ) (hkm : k ≠ m) (hk : f k = univ.sup f)
    (hfm : f m < univ.sup f) (hx : x < univ.sup f) : maxCountMeasure (Function.update f m x) = maxCountMeasure f := by
  have hsup : univ.sup (Function.update f m x) = univ.sup f := by
    apply le_antisymm
    · apply Finset.sup_le; intro l _; by_cases hl : l = m
      · subst hl; simp; omega
      · rw [Function.update_of_ne hl]; exact Finset.le_sup (mem_univ l)
    · rw [← hk]
      have := Finset.le_sup (f := Function.update f m x) (mem_univ k)
      rwa [Function.update_of_ne hkm] at this
  have hfil : univ.filter (fun l => Function.update f m x l = univ.sup f) =
      univ.filter (fun l => f l = univ.sup f) := by
    ext l; simp only [mem_filter, mem_univ, true_and]
    by_cases hl : l = m
    · subst hl; simp; omega
    · rw [Function.update_of_ne hl]
  unfold maxCountMeasure; rw [hsup, hfil]

def posPart (c : Fin r → ℤ) : Fin r → ℕ := fun k => (c k).toNat
def negPart (c : Fin r → ℤ) : Fin r → ℕ := fun k => (-c k).toNat
def posNegMeasure (c : Fin r → ℤ) : ℕ := maxCountMeasure (posPart c) + maxCountMeasure (negPart c)

lemma posPart_update (c : Fin r → ℤ) (m : Fin r) (y : ℤ) :
    posPart (Function.update c m y) = Function.update (posPart c) m y.toNat := by
  ext k; by_cases hk : k = m
  · subst hk; simp [posPart]
  · simp [posPart, Function.update_of_ne hk]

lemma negPart_update (c : Fin r → ℤ) (m : Fin r) (y : ℤ) :
    negPart (Function.update c m y) = Function.update (negPart c) m (-y).toNat := by
  ext k; by_cases hk : k = m
  · subst hk; simp [negPart]
  · simp [negPart, Function.update_of_ne hk]

lemma exists_isPositiveBasisChange_nonneg_of_weightedSum_pos : ∀ m : ℕ, ∀ (h : Fin r → ℝ) (a : Fin r → ℤ), posNegMeasure a < m → (∀ k, 0 < h k) → WeightedSumInjective h →
    0 < weightedSum h a → ∃ e h', IsPositiveBasisChange h e h' ∧ 0 ≤ e a := by
  intro m
  induction m with
  | zero => intro h a hm; exact absurd hm (Nat.not_lt_zero _)
  | succ m ih =>
    intro h a hm hp hI hv
    by_cases hn : 0 ≤ a
    · exact ⟨_, _, IsPositiveBasisChange.refl hp, hn⟩
    have cont : ∀ (e1 : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) h1, IsPositiveBasisChange h e1 h1 → posNegMeasure (e1 a) < posNegMeasure a →
        ∃ e h', IsPositiveBasisChange h e h' ∧ 0 ≤ e a := by
      intro e1 h1 s1 hlt
      obtain ⟨e2, h2, s2, hnn⟩ := ih h1 (e1 a) (by omega) s1.2.2 (weightedSumInjective_of_weightedSum_eq s1.1 hI)
        (by rw [s1.1]; exact hv)
      exact ⟨_, _, s1.trans s2, by simpa using hnn⟩
    obtain ⟨j0, hj0⟩ : ∃ j, a j < 0 := by
      by_contra hc; push Not at hc; exact hn (fun j => hc j)
    obtain ⟨i0, hi0⟩ := exists_pos_of_weightedSum_pos hp hv
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ a ⟨i0, mem_univ _⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image univ a ⟨j0, mem_univ _⟩
    have hai : 0 < a i := lt_of_lt_of_le hi0 (hi i0 (mem_univ _))
    have haj : a j < 0 := lt_of_le_of_lt (hj j0 (mem_univ _)) hj0
    have hij : i ≠ j := by rintro rfl; omega
    have supP : univ.sup (posPart a) = posPart a i :=
      sup_univ_eq_of_forall_le _ _ (fun k => by simp only [posPart]; have := hi k (mem_univ k); omega)
    have supN : univ.sup (negPart a) = negPart a j :=
      sup_univ_eq_of_forall_le _ _ (fun k => by simp only [negPart]; have := hj k (mem_univ k); omega)
    rcases lt_or_gt_of_ne (ne_of_weightedSumInjective hI (Ne.symm hij)) with hlt | hgt
    · refine cont _ _ (isPositiveBasisChange_transvectionEquiv hp hij hlt) ?_
      rw [transvectionEquiv_eq_update]; unfold posNegMeasure; rw [posPart_update, negPart_update]
      have e1 : maxCountMeasure (Function.update (posPart a) j (a j + a i).toNat) = maxCountMeasure (posPart a) :=
        maxCountMeasure_update_eq _ j i _ hij supP.symm (by rw [supP]; simp only [posPart]; omega)
          (by rw [supP]; simp only [posPart]; omega)
      have e2 : maxCountMeasure (Function.update (negPart a) j (-(a j + a i)).toNat) < maxCountMeasure (negPart a) :=
        maxCountMeasure_update_lt _ j _ supN.symm (by simp only [negPart]; omega)
      omega
    · refine cont _ _ (isPositiveBasisChange_transvectionEquiv hp (Ne.symm hij) hgt) ?_
      rw [transvectionEquiv_eq_update]; unfold posNegMeasure; rw [posPart_update, negPart_update]
      have e1 : maxCountMeasure (Function.update (posPart a) i (a i + a j).toNat) < maxCountMeasure (posPart a) :=
        maxCountMeasure_update_lt _ i _ supP.symm (by simp only [posPart]; omega)
      have e2 : maxCountMeasure (Function.update (negPart a) i (-(a i + a j)).toNat) = maxCountMeasure (negPart a) :=
        maxCountMeasure_update_eq _ i j _ (Ne.symm hij) supN.symm (by rw [supN]; simp only [negPart]; omega)
          (by rw [supN]; simp only [negPart]; omega)
      omega

lemma exists_isPositiveBasisChange_all_pos {h : Fin r → ℝ} {a : Fin r → ℤ} (hp : ∀ k, 0 < h k) (hI : WeightedSumInjective h) (hv : 0 < weightedSum h a) :
    ∃ e h', IsPositiveBasisChange h e h' ∧ ∀ j, 0 < e a j := by
  obtain ⟨e1, h1, s1, hnn⟩ := exists_isPositiveBasisChange_nonneg_of_weightedSum_pos (posNegMeasure a + 1) h a (Nat.lt_succ_self _) hp hI hv
  obtain ⟨i, hi⟩ := exists_pos_of_weightedSum_pos s1.2.2 (a := e1 a) (by rw [s1.1]; exact hv)
  obtain ⟨e2, h2, s2, hall⟩ := exists_isPositiveBasisChange_pos_on_of_nonneg s1.2.2 (weightedSumInjective_of_weightedSum_eq s1.1 hI) hnn hi univ
  exact ⟨_, _, s1.trans s2, fun j => by simpa using hall j (mem_univ j)⟩

lemma exists_isPositiveBasisChange_all_pos_finset {h : Fin r → ℝ} (hp : ∀ k, 0 < h k) (hI : WeightedSumInjective h) (S : Finset (Fin r → ℤ))
    (hS : ∀ a ∈ S, 0 < weightedSum h a) : ∃ e h', IsPositiveBasisChange h e h' ∧ ∀ a ∈ S, ∀ j, 0 < e a j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_, _, IsPositiveBasisChange.refl hp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨e1, h1, s1, hS1⟩ := ih (fun b hb => hS b (mem_insert_of_mem hb))
    obtain ⟨e2, h2, s2, hpos⟩ := exists_isPositiveBasisChange_all_pos s1.2.2 (weightedSumInjective_of_weightedSum_eq s1.1 hI) (a := e1 a)
      (by rw [s1.1]; exact hS a (mem_insert_self a S))
    refine ⟨_, _, s1.trans s2, fun b hb j => ?_⟩
    simp only [LinearEquiv.trans_apply]
    rcases mem_insert.1 hb with rfl | hb
    · exact hpos j
    · have h0 : 0 ≤ e1 b := fun k => (hS1 b hb k).le
      exact lt_of_lt_of_le (hS1 b hb j) (s2.2.1 _ h0 j)

def signChangeEquiv (s : Fin r → ℤ) (hs : ∀ k, s k * s k = 1) : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) where
  toFun c := fun k => s k * c k
  invFun c := fun k => s k * c k
  map_add' c d := by ext k; simp [mul_add]
  map_smul' n c := by ext k; simp; ring
  left_inv c := by ext k; simp only; rw [← mul_assoc, hs, one_mul]
  right_inv c := by ext k; simp only; rw [← mul_assoc, hs, one_mul]

lemma signChangeEquiv_apply (s : Fin r → ℤ) (hs : ∀ k, s k * s k = 1) (c : Fin r → ℤ) (k : Fin r) :
    signChangeEquiv s hs c k = s k * c k := rfl

end PositiveBasisChange

open Desingularization.LogResolution.LocalUniformizationCharts.PositiveBasisChange

theorem perronPositiveBasis : Desingularization.LogResolution.LocalMonomialization.PerronPositiveBasis := by
  intro r g hg S hS
  have hg0 : ∀ k, g k ≠ 0 := fun k => hg.ne_zero k
  let s : Fin r → ℤ := fun k => if 0 < g k then 1 else -1
  have hs : ∀ k, s k * s k = 1 := by intro k; simp only [s]; split_ifs <;> norm_num
  let e0 := signChangeEquiv s hs
  let h0 : Fin r → ℝ := fun k => (s k : ℝ) * g k
  have hv0 : ∀ c, PositiveBasisChange.weightedSum h0 (e0 c) = PositiveBasisChange.weightedSum g c := by
    intro c; unfold PositiveBasisChange.weightedSum; apply Finset.sum_congr rfl; intro k _
    have h1 : (s k : ℝ) * s k = 1 := by exact_mod_cast hs k
    simp only [e0, signChangeEquiv_apply, h0]; push_cast
    linear_combination ((c k : ℝ) * g k) * h1
  have hp0 : ∀ k, 0 < h0 k := by
    intro k; by_cases hk : 0 < g k
    · simp [h0, s, hk]
    · have : g k < 0 := lt_of_le_of_ne (not_lt.1 hk) (hg0 k)
      simp [h0, s, hk]; linarith
  have hIg : WeightedSumInjective g := by
    intro c hc
    have h1 : ∑ k, c k • g k = 0 := by simpa [PositiveBasisChange.weightedSum, zsmul_eq_mul] using hc
    funext k; exact Fintype.linearIndependent_iff.1 hg c h1 k
  obtain ⟨e, h', st, hpos⟩ := exists_isPositiveBasisChange_all_pos_finset hp0 (weightedSumInjective_of_weightedSum_eq hv0 hIg) (S.image e0) (by
    intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; rw [hv0]; exact hS a ha)
  let E := e0.trans e
  have key : ∀ x, PositiveBasisChange.weightedSum g x = PositiveBasisChange.weightedSum h' (E x) := fun x => by rw [← hv0, ← st.1]; rfl
  refine ⟨(Pi.basisFun ℤ (Fin r)).map E.symm, fun j => ?_, fun a ha j => ?_⟩
  · have hb : ((Pi.basisFun ℤ (Fin r)).map E.symm) j = E.symm (Pi.single j 1) := by simp
    rw [hb]; change 0 < PositiveBasisChange.weightedSum g _; rw [key, LinearEquiv.apply_symm_apply, weightedSum_single]
    simpa using st.2.2 j
  · simp only [Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Pi.basisFun_repr]
    exact hpos _ (mem_image_of_mem _ ha) j

end Desingularization.LogResolution.LocalUniformizationCharts
