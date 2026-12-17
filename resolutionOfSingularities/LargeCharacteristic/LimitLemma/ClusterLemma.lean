import LargeCharacteristic.LimitLemma.GraphLemma

noncomputable section

namespace LargeCharacteristic

open Polynomial

def nearRoots {L : Type*} [Field L] (nuHat : RealValuation L) {r : ℕ} (th : Fin r → L) (t : ℝ) :
    Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun a => (t : WithTop ℝ) < nuHat (th a)

namespace RootSetting

variable {A AO AK : Type*} [CommRing A] [IsDomain A] [CommRing AO] [CommRing AK] [IsDomain AK]
  (S : RootSetting A AO AK)

private theorem half_sum {r : ℕ} (g : Fin r → Fin r → ℝ) (hg : ∀ a b, g a b = g b a)
    (hd : ∀ a, g a a = 0) :
    ∑ a, ∑ b, (if a < b then g a b else 0) = (1 / 2) * ∑ a, ∑ b, g a b := by
  have h1 : ∀ a b, g a b = (if a < b then g a b else 0) + (if b < a then g b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le)]; ring
    · subst h; simp [hd]
    · rw [if_neg (not_lt.2 h.le), if_pos h, hg]; ring
  have h2 : ∑ a, ∑ b, (if b < a then g b a else 0) = ∑ a, ∑ b, (if a < b then g a b else 0) :=
    Finset.sum_comm
  have h3 : ∑ a, ∑ b, g a b = ∑ a, ∑ b, (if a < b then g a b else 0)
      + ∑ a, ∑ b, (if b < a then g b a else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h1 a b
  rw [h3, h2]; ring

private theorem sum_ind_mul {r : ℕ} (s : Finset (Fin r)) (f : Fin r → ℝ) :
    ∑ a, (if a ∈ s then (1 : ℝ) else 0) * f a = ∑ a ∈ s, f a := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private theorem sum_ind {r : ℕ} (s : Finset (Fin r)) :
    ∑ a, (if a ∈ s then (1 : ℝ) else 0) = s.card := by
  have := sum_ind_mul s (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; simp

private theorem exists_split {α : Type*} [DecidableEq α] (N : Finset α) (rel : α → α → Prop)
    [DecidableRel rel] (hrefl : ∀ a, rel a a) (hsymm : ∀ a b, rel a b → rel b a)
    (htrans : ∀ a b c, rel a b → rel b c → rel a c)
    (hsmall : ∀ a ∈ N, ((N.filter (rel a)).card : ℝ) ≤ 9 / 10 * N.card) :
    ∃ V ⊆ N, (∀ x ∈ V, ∀ y ∈ N, rel x y → y ∈ V) ∧ 1 / 10 * (N.card : ℝ) ≤ V.card ∧
      (V.card : ℝ) ≤ 9 / 10 * N.card := by
  have hj : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have key : ∀ k : ℕ, ∀ U : Finset α, U.card = k → U ⊆ N → (∀ x ∈ U, ∀ y ∈ N, rel x y → y ∈ U) →
      1 / 10 * (N.card : ℝ) ≤ U.card → ∃ V ⊆ N, (∀ x ∈ V, ∀ y ∈ N, rel x y → y ∈ V) ∧
        1 / 10 * (N.card : ℝ) ≤ V.card ∧ (V.card : ℝ) ≤ 9 / 10 * N.card := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro U hk hUN hUc hU1
      by_cases hU9 : (U.card : ℝ) ≤ 9 / 10 * N.card
      · exact ⟨U, hUN, hUc, hU1, hU9⟩
      · rw [not_le] at hU9
        have hUpos : 0 < U.card := by
          have : (0 : ℝ) < U.card := lt_of_le_of_lt (by positivity) hU9
          exact_mod_cast this
        obtain ⟨a, ha⟩ := Finset.card_pos.1 hUpos
        have hCaU : N.filter (rel a) ⊆ U := by
          intro x hx
          rw [Finset.mem_filter] at hx
          exact hUc a ha x hx.1 hx.2
        have hCac : ∀ x ∈ N.filter (rel a), ∀ y ∈ N, rel x y → y ∈ N.filter (rel a) := by
          intro x hx y hy hxy
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hy, htrans a x y hx.2 hxy⟩
        have haC : a ∈ N.filter (rel a) := Finset.mem_filter.2 ⟨hUN ha, hrefl a⟩
        by_cases hCa1 : 1 / 10 * (N.card : ℝ) ≤ (N.filter (rel a)).card
        · exact ⟨N.filter (rel a), Finset.filter_subset _ _, hCac, hCa1, hsmall a (hUN ha)⟩
        · rw [not_le] at hCa1
          have hlt : (U \ N.filter (rel a)).card < k := by
            rw [← hk]
            exact Finset.card_lt_card (Finset.sdiff_ssubset hCaU ⟨a, haC⟩)
          refine ih _ hlt (U \ N.filter (rel a)) rfl (Finset.sdiff_subset.trans hUN) ?_ ?_
          · intro x hx y hy hxy
            rw [Finset.mem_sdiff] at hx ⊢
            refine ⟨hUc x hx.1 y hy hxy, fun hyC => hx.2 ?_⟩
            rw [Finset.mem_filter] at hyC ⊢
            exact ⟨hUN hx.1, htrans a y x hyC.2 (hsymm x y hxy)⟩
          · have hc : ((U \ N.filter (rel a)).card : ℝ) = U.card - (N.filter (rel a)).card := by
              rw [Finset.card_sdiff_of_subset hCaU, Nat.cast_sub (Finset.card_le_card hCaU)]
            rw [hc]
            linarith
  exact key N.card N rfl (subset_refl N) (fun x _ y hy _ => hy) (by linarith)

private theorem double_sum_mul {r : ℕ} (k : ℝ) (x y : Fin r → ℝ) :
    ∑ a, ∑ b, k * (x a * y b) = k * ((∑ a, x a) * ∑ b, y b) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private theorem cluster_false_of_split {F : Type*} [Field F] [Algebra A F]
    {r : ℕ} (Wt : AO[X]) (hWt : Wt.Monic) (hWdeg : Wt.natDegree = r)
    (th : Fin r → F)
    (hth : (S.redPoly Wt).map (algebraMap A F) = ∏ a, (X - C (th a)))
    (nuHat : RealValuation F) (hnuHat : S.IsNuExtension nuHat)
    (Xs : ℝ) (hXs : 0 < Xs)
    (aW oW : ℝ) (haW : (aW : WithTop ℝ) ≤ S.nuKO Wt)
    (hoW : (oW : WithTop ℝ) ≤ S.Ord (S.redPoly Wt))
    (tv : Fin r → ℝ) (N : Finset (Fin r))
    (hmem : ∀ a, a ∈ N ↔ ((S.R - 100 * Xs : ℝ) : WithTop ℝ) < nuHat (th a))
    (htv : ∀ a, a ∉ N → nuHat (th a) ≤ ((tv a : ℝ) : WithTop ℝ))
    (hnear : 1 ≤ N.card) (hfar : (r : ℝ) - N.card ≤ 3 / 100 * N.card)
    (haW' : (∑ a ∈ Nᶜ, tv a) + N.card * (S.R - 3 * Xs) ≤ aW)
    (hoW' : (r : ℝ) - oW ≤ 1 / 1000 * N.card)
    (S1 S2 : Finset (Fin r)) (hS1 : S1 ⊆ N) (hS2 : S2 ⊆ N) (hdisj : Disjoint S1 S2)
    (hcover : ∀ a ∈ N, a ∈ S1 ∨ a ∈ S2) (hcard : S1.card ≤ S2.card)
    (hS1big : 1 / 10 * (N.card : ℝ) ≤ S1.card)
    (hcross : ∀ a ∈ S1, ∀ b ∈ S2,
      nuHat (th a - th b) ≤ ((S.R + S.Z / 2 - 70 * Xs : ℝ) : WithTop ℝ)) : False := by
  classical
  have hj1 : (1 : ℝ) ≤ N.card := by exact_mod_cast hnear
  have hS1pos : (0 : ℝ) < S1.card := lt_of_lt_of_le (by linarith) hS1big
  have hS2pos : (0 : ℝ) < S2.card := lt_of_lt_of_le hS1pos (by exact_mod_cast hcard)
  have hjr : (N.card : ℝ) ≤ r := by
    have := Finset.card_le_univ N
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hcompl : ((Nᶜ).card : ℝ) = r - N.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by exact_mod_cast hjr)]
  have hnotS1 : ∀ a, a ∉ N → a ∉ S1 := fun a ha h => ha (hS1 h)
  have hnotS2 : ∀ a, a ∉ N → a ∉ S2 := fun a ha h => ha (hS2 h)
  have hS12 : ∀ a, a ∈ S1 → a ∉ S2 := fun a h1 h2 => Finset.disjoint_left.1 hdisj h1 h2

  have hfn : ∀ a b, a ∉ N → b ∈ N → nuHat (th a - th b) ≤ ((tv a : ℝ) : WithTop ℝ) := by
    intro a b ha hb
    have hA : nuHat (th a) ≤ ((S.R - 100 * Xs : ℝ) : WithTop ℝ) := not_lt.1 (fun h => ha ((hmem a).2 h))
    have hB := (hmem b).1 hb
    refine le_trans ?_ (htv a ha)
    by_contra hc
    rw [not_le] at hc
    have h1 : nuHat (th a) < min (nuHat (th a - th b)) (nuHat (th b)) :=
      lt_min hc (lt_of_le_of_lt hA hB)
    have h2 := AddValuation.map_add nuHat (th a - th b) (th b)
    rw [sub_add_cancel] at h2
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)

  set j : ℝ := (N.card : ℝ) with hjdef
  set Rp : ℝ := S.R + S.Z / 2 - 70 * Xs with hRp
  have hjne : j ≠ 0 := by linarith
  have hcardR : (S1.card : ℝ) ≤ S2.card := by exact_mod_cast hcard
  let I : Finset (Fin r) → Fin r → ℚ := fun s a => if a ∈ s then 1 else 0
  let IR : Finset (Fin r) → Fin r → ℝ := fun s a => if a ∈ s then 1 else 0
  have hcast : ∀ s x, ((I s x : ℚ) : ℝ) = IR s x := by
    intro s x; simp only [I, IR]; split_ifs <;> simp
  have IRin : ∀ s a, a ∈ s → IR s a = 1 := fun s a h => by simp [IR, h]
  have IRout : ∀ s a, a ∉ s → IR s a = 0 := fun s a h => by simp [IR, h]
  let om : Fin r → Fin r → ℚ := fun a b =>
    (1 / (N.card : ℚ)) * (I Nᶜ a * I N b + I N a * I Nᶜ b)
      + (1 / (2 * (S2.card : ℚ))) * (I S1 a * I S2 b + I S2 a * I S1 b)
  have homR : ∀ a b, ((om a b : ℚ) : ℝ) = (1 / j) * (IR Nᶜ a * IR N b + IR N a * IR Nᶜ b)
      + (1 / (2 * (S2.card : ℝ))) * (IR S1 a * IR S2 b + IR S2 a * IR S1 b) := by
    intro a b
    simp only [om]
    push_cast
    simp only [hcast, hjdef]
  have hI : ∀ s a, 0 ≤ I s a := by intro s a; simp only [I]; split_ifs <;> norm_num
  have om_symm : ∀ a b, om a b = om b a := by intro a b; simp only [om]; ring
  have om_nonneg : ∀ a b, 0 ≤ om a b := by
    intro a b
    refine add_nonneg (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (hI _ _) (hI _ _))
      (mul_nonneg (hI _ _) (hI _ _)))) (mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (hI _ _) (hI _ _)) (mul_nonneg (hI _ _) (hI _ _))))
  have hrow : ∀ a, ∑ b, ((om a b : ℚ) : ℝ) = (1 / j) * (IR Nᶜ a * j + IR N a * (r - j))
      + (1 / (2 * (S2.card : ℝ))) * (IR S1 a * S2.card + IR S2 a * S1.card) := by
    intro a
    simp only [homR, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [IR, sum_ind, hcompl, ← hjdef]
  have hKd : ∀ a, (∑ b ∈ Finset.univ.erase a, om a b) + (fun _ => (0 : ℚ)) a * ((0 : ℕ) : ℚ)
      ≤ 1 := by
    intro a
    simp only [zero_mul, add_zero]
    have h1 : ∑ b ∈ Finset.univ.erase a, om a b ≤ ∑ b, om a b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun b _ _ => om_nonneg a b)
    refine le_trans h1 ?_
    have h2 : ((∑ b, om a b : ℚ) : ℝ) ≤ 1 := by
      push_cast
      rw [hrow a]
      have hm : ((r : ℝ) - j) / j ≤ 3 / 100 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      by_cases ha : a ∈ N
      · have hac : a ∉ Nᶜ := fun h => (Finset.mem_compl.1 h) ha
        rcases hcover a ha with h | h
        · rw [IRout _ _ hac, IRin _ _ ha, IRin _ _ h, IRout _ _ (hS12 a h)]
          have e : 1 / j * (0 * j + 1 * ((r : ℝ) - j)) + 1 / (2 * (S2.card : ℝ))
              * (1 * S2.card + 0 * S1.card) = ((r : ℝ) - j) / j + 1 / 2 := by
            have h4 : (S2.card : ℝ) / S2.card = 1 := div_self hS2pos.ne'
            calc _ = ((r : ℝ) - j) / j + 1 / 2 * ((S2.card : ℝ) / S2.card) := by ring
              _ = _ := by rw [h4, mul_one]
          rw [e]; linarith
        · have hS1a : a ∉ S1 := fun h1 => hS12 a h1 h
          rw [IRout _ _ hac, IRin _ _ ha, IRin _ _ h, IRout _ _ hS1a]
          have e : 1 / j * (0 * j + 1 * ((r : ℝ) - j)) + 1 / (2 * (S2.card : ℝ))
              * (0 * S2.card + 1 * S1.card) = ((r : ℝ) - j) / j + S1.card / (2 * S2.card) := by
            ring
          have h3 : (S1.card : ℝ) / (2 * S2.card) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          rw [e]; linarith
      · rw [IRin _ _ (Finset.mem_compl.2 ha), IRout _ _ ha, IRout _ _ (hnotS1 a ha),
          IRout _ _ (hnotS2 a ha)]
        have e : 1 / j * (1 * j + 0 * ((r : ℝ) - j)) + 1 / (2 * (S2.card : ℝ))
            * (0 * S2.card + 0 * S1.card) = 1 := by
          have h4 : j / j = 1 := div_self hjne
          calc _ = j / j := by ring
            _ = 1 := h4
        rw [e]
    exact_mod_cast h2

  let T : Fin r → Fin r → ℝ := fun a b => if a ∈ N then (if b ∈ N then Rp else tv b) else tv a
  have hnc : ∀ a, a ∈ N → a ∉ Nᶜ := fun a ha h => (Finset.mem_compl.1 h) ha
  have hT : ∀ a b, a < b → 0 < om a b → nuHat (th a - th b) ≤ ((T a b : ℝ) : WithTop ℝ) := by
    intro a b _ hpos
    have hposR : (0 : ℝ) < om a b := by exact_mod_cast hpos
    rw [homR] at hposR
    by_cases ha : a ∈ N
    · by_cases hb : b ∈ N
      · simp only [T, if_pos ha, if_pos hb]
        rw [IRout _ _ (hnc a ha), IRout _ _ (hnc b hb), IRin _ _ ha, IRin _ _ hb] at hposR
        rcases hcover a ha with haS | haS <;> rcases hcover b hb with hbS | hbS
        · rw [IRin _ _ haS, IRin _ _ hbS, IRout _ _ (hS12 a haS), IRout _ _ (hS12 b hbS)] at hposR
          linarith
        · exact hcross a haS b hbS
        · rw [← neg_sub, AddValuation.map_neg]; exact hcross b hbS a haS
        · have h1 : a ∉ S1 := fun h => hS12 a h haS
          have h2 : b ∉ S1 := fun h => hS12 b h hbS
          rw [IRin _ _ haS, IRin _ _ hbS, IRout _ _ h1, IRout _ _ h2] at hposR
          linarith
      · simp only [T, if_pos ha, if_neg hb]
        rw [← neg_sub, AddValuation.map_neg]; exact hfn b a hb ha
    · by_cases hb : b ∈ N
      · simp only [T, if_neg ha]; exact hfn a b ha hb
      · rw [IRout _ _ ha, IRout _ _ hb, IRin _ _ (Finset.mem_compl.2 ha),
          IRin _ _ (Finset.mem_compl.2 hb), IRout _ _ (hnotS1 a ha), IRout _ _ (hnotS2 a ha),
          IRout _ _ (hnotS1 b hb), IRout _ _ (hnotS2 b hb)] at hposR
        linarith
  have haG : (((0 : ℝ)) : WithTop ℝ) ≤ S.nuKO 1 := by
    unfold RootSetting.nuKO RootSetting.nuK
    rw [Polynomial.map_one, le_rootGaussValue_iff]
    intro i
    rw [one_comp, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  have hoG : (((0 : ℝ)) : WithTop ℝ) ≤ S.Ord (S.redPoly 1) := by
    unfold RootSetting.redPoly RootSetting.Ord
    rw [Polynomial.map_one, le_rootGaussValue_iff]
    intro i
    rw [one_comp, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  have key := S.graph_lower_bound Wt 1 hWt monic_one hWdeg natDegree_one th hth nuHat hnuHat
    aW 0 oW 0 haW haG hoW hoG om om_symm om_nonneg (fun _ => 0) (fun _ => le_rfl) 1
    zero_le_one hKd T (fun _ => 0) hT (fun _ h => absurd h (lt_irrefl 0))

  have hdiag : ∀ a, IR Nᶜ a * IR N a = 0 ∧ IR S1 a * IR S2 a = 0 := by
    intro a
    by_cases ha : a ∈ N
    · refine ⟨by rw [IRout _ _ (hnc a ha)]; ring, ?_⟩
      rcases hcover a ha with h | h
      · rw [IRout _ _ (hS12 a h)]; ring
      · rw [IRout _ _ (fun h1 => hS12 a h1 h)]; ring
    · exact ⟨by rw [IRout _ _ ha]; ring, by rw [IRout _ _ (hnotS1 a ha)]; ring⟩
  have hΩ : (∑ a, ∑ b, if a < b then ((om a b : ℚ) : ℝ) else 0)
      = ((r : ℝ) - j) + S1.card / 2 := by
    rw [half_sum (fun a b => ((om a b : ℚ) : ℝ)) (fun a b => by rw [om_symm])
      (fun a => by rw [homR, mul_comm (IR N a), (hdiag a).1, mul_comm (IR S2 a), (hdiag a).2]; ring)]
    simp only [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [IR, sum_ind, hcompl, ← hjdef]
    have h4 : (S2.card : ℝ) / S2.card = 1 := div_self hS2pos.ne'
    have h5 : j / j = 1 := div_self hjne
    calc _ = ((r : ℝ) - j) * (j / j) + (S1.card / 2) * ((S2.card : ℝ) / S2.card) := by ring
      _ = _ := by rw [h4, h5, mul_one, mul_one]
  let g : Fin r → Fin r → ℝ := fun a b =>
    (1 / j) * ((IR Nᶜ a * tv a) * IR N b) + (1 / j) * (IR N a * (IR Nᶜ b * tv b))
      + (Rp / (2 * S2.card)) * (IR S1 a * IR S2 b) + (Rp / (2 * S2.card)) * (IR S2 a * IR S1 b)
  have hg : ∀ a b, ((om a b : ℚ) : ℝ) * T a b = g a b := by
    intro a b
    rw [homR]
    simp only [g, T]
    by_cases ha : a ∈ N
    · by_cases hb : b ∈ N
      · rw [if_pos ha, if_pos hb, IRout _ _ (hnc a ha), IRout _ _ (hnc b hb)]; ring
      · rw [if_pos ha, if_neg hb, IRout _ _ hb, IRout _ _ (hnotS1 b hb), IRout _ _ (hnotS2 b hb)]
        ring
    · rw [if_neg ha, IRout _ _ ha, IRout _ _ (hnotS1 a ha), IRout _ _ (hnotS2 a ha)]; ring
  have hΩT : (∑ a, ∑ b, if a < b then ((om a b : ℚ) : ℝ) * T a b else 0)
      = (∑ a ∈ Nᶜ, tv a) + S1.card / 2 * Rp := by
    simp only [hg]
    rw [half_sum g (fun a b => by simp only [g]; ring)
      (fun a => by
        simp only [g]
        by_cases ha : a ∈ N
        · rw [IRout _ _ (hnc a ha)]
          rcases hcover a ha with h | h
          · rw [IRout _ _ (hS12 a h)]; ring
          · rw [IRout _ _ (fun h1 => hS12 a h1 h)]; ring
        · rw [IRout _ _ ha, IRout _ _ (hnotS1 a ha)]; ring)]
    simp only [g, Finset.sum_add_distrib, double_sum_mul]
    simp only [IR, sum_ind, sum_ind_mul, ← hjdef]
    have h4 : (S2.card : ℝ) / S2.card = 1 := div_self hS2pos.ne'
    have h5 : j / j = 1 := div_self hjne
    calc _ = (∑ a ∈ Nᶜ, tv a) * (j / j) + (S1.card / 2 * Rp) * ((S2.card : ℝ) / S2.card) := by ring
      _ = _ := by rw [h4, h5, mul_one, mul_one]
  rw [hΩ, hΩT] at key
  simp only [Rat.cast_zero, Finset.sum_const_zero, Rat.cast_one, Nat.cast_zero, mul_zero,
    zero_mul, add_zero, sub_zero, one_mul] at key
  have p1 : 0 ≤ S.Z * (oW - r + 1 / 1000 * j) := mul_nonneg S.Z_nonneg (by linarith)
  have p2 : 0 ≤ S.Z * (S1.card - 1 / 10 * j) := mul_nonneg S.Z_nonneg (by linarith)
  have p3 : 0 ≤ Xs * (S1.card - 1 / 10 * j) := mul_nonneg hXs.le (by linarith)
  have p4 : 0 < Xs * j := mul_pos hXs (by linarith)
  have p5 : 0 ≤ S.Z * j := mul_nonneg S.Z_nonneg (by linarith)
  have p6 : 0 ≤ S.Z * (r - j) := mul_nonneg S.Z_nonneg (by linarith)
  rw [hRp] at key
  nlinarith [key, haW', p1, p2, p3, p4, p5, p6]

theorem exists_cluster {F : Type*} [Field F] [Algebra A F]
    {r : ℕ} (Wt : AO[X]) (hWt : Wt.Monic) (hWdeg : Wt.natDegree = r)
    (th : Fin r → F)
    (hth : (S.redPoly Wt).map (algebraMap A F) = ∏ a, (X - C (th a)))
    (nuHat : RealValuation F) (hnuHat : S.IsNuExtension nuHat)
    (Xs : ℝ) (hXs : 0 < Xs) (ht1 : 0 < S.R - 100 * Xs)
    (aW oW : ℝ) (haW : (aW : WithTop ℝ) ≤ S.nuKO Wt)
    (hoW : (oW : WithTop ℝ) ≤ S.Ord (S.redPoly Wt))
    (tv : Fin r → ℝ)
    (htv : ∀ a, a ∉ nearRoots nuHat th (S.R - 100 * Xs) → nuHat (th a) ≤ ((tv a : ℝ) : WithTop ℝ))
    (hnear : 1 ≤ (nearRoots nuHat th (S.R - 100 * Xs)).card)
    (hfar : (r : ℝ) - (nearRoots nuHat th (S.R - 100 * Xs)).card
      ≤ 3 / 100 * (nearRoots nuHat th (S.R - 100 * Xs)).card)
    (haW' : (∑ a ∈ (nearRoots nuHat th (S.R - 100 * Xs))ᶜ, tv a)
      + (nearRoots nuHat th (S.R - 100 * Xs)).card * (S.R - 3 * Xs) ≤ aW)
    (hoW' : (r : ℝ) - oW ≤ 1 / 1000 * (nearRoots nuHat th (S.R - 100 * Xs)).card) :
    ∃ Kl ⊆ nearRoots nuHat th (S.R - 100 * Xs),
      9 / 10 * ((nearRoots nuHat th (S.R - 100 * Xs)).card : ℝ) < Kl.card ∧
      ∀ a ∈ Kl, ∀ b ∈ Kl, ((S.R + S.Z / 2 - 70 * Xs : ℝ) : WithTop ℝ) ≤ nuHat (th a - th b) := by
  classical
  set N := nearRoots nuHat th (S.R - 100 * Xs) with hN
  have hmem : ∀ a, a ∈ N ↔ ((S.R - 100 * Xs : ℝ) : WithTop ℝ) < nuHat (th a) := by
    intro a; rw [hN, nearRoots, Finset.mem_filter]; simp
  let rel : Fin r → Fin r → Prop := fun a b =>
    ((S.R + S.Z / 2 - 70 * Xs : ℝ) : WithTop ℝ) ≤ nuHat (th a - th b)
  have hrefl : ∀ a, rel a a := by intro a; simp [rel]
  have hsymm : ∀ a b, rel a b → rel b a := by
    intro a b h; simp only [rel] at h ⊢; rw [← neg_sub (th a) (th b), AddValuation.map_neg]; exact h
  have htrans : ∀ a b c, rel a b → rel b c → rel a c := by
    intro a b c h1 h2
    simp only [rel] at h1 h2 ⊢
    have e : th a - th c = (th a - th b) + (th b - th c) := by ring
    rw [e]
    exact le_trans (le_min h1 h2) (AddValuation.map_add _ _ _)
  by_cases hbig : ∃ a ∈ N, 9 / 10 * (N.card : ℝ) < (N.filter (rel a)).card
  · obtain ⟨a, _, hcard⟩ := hbig
    refine ⟨N.filter (rel a), Finset.filter_subset _ _, hcard, ?_⟩
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact htrans x a y (hsymm a x hx.2) hy.2
  · have hsmall : ∀ a ∈ N, ((N.filter (rel a)).card : ℝ) ≤ 9 / 10 * N.card :=
      fun a ha => not_lt.1 (fun h => hbig ⟨a, ha, h⟩)
    obtain ⟨V, hVN, hVc, hV1, hV9⟩ := exists_split N rel hrefl hsymm htrans hsmall
    exfalso
    have hcross1 : ∀ x ∈ V, ∀ y ∈ N \ V,
        nuHat (th x - th y) ≤ ((S.R + S.Z / 2 - 70 * Xs : ℝ) : WithTop ℝ) := by
      intro x hx y hy
      rw [Finset.mem_sdiff] at hy
      exact le_of_lt (not_le.1 (fun h => hy.2 (hVc x hx y hy.1 h)))
    have hcross2 : ∀ x ∈ N \ V, ∀ y ∈ V,
        nuHat (th x - th y) ≤ ((S.R + S.Z / 2 - 70 * Xs : ℝ) : WithTop ℝ) := by
      intro x hx y hy
      rw [← neg_sub (th y) (th x), AddValuation.map_neg]
      exact hcross1 y hy x hx
    have hcardsd : ((N \ V).card : ℝ) = N.card - V.card := by
      rw [Finset.card_sdiff_of_subset hVN, Nat.cast_sub (Finset.card_le_card hVN)]
    have hcov1 : ∀ a ∈ N, a ∈ V ∨ a ∈ N \ V := by
      intro a ha
      by_cases h : a ∈ V
      · exact Or.inl h
      · exact Or.inr (Finset.mem_sdiff.2 ⟨ha, h⟩)
    by_cases hhalf : (V.card : ℝ) ≤ (N \ V).card
    · exact S.cluster_false_of_split Wt hWt hWdeg th hth nuHat hnuHat Xs hXs aW oW haW hoW tv N
        hmem htv hnear hfar haW' hoW' V (N \ V) hVN Finset.sdiff_subset Finset.disjoint_sdiff
        hcov1 (by exact_mod_cast hhalf) hV1 hcross1
    · rw [not_le] at hhalf
      exact S.cluster_false_of_split Wt hWt hWdeg th hth nuHat hnuHat Xs hXs aW oW haW hoW tv N
        hmem htv hnear hfar haW' hoW' (N \ V) V Finset.sdiff_subset hVN Finset.sdiff_disjoint
        (fun a ha => (hcov1 a ha).symm) (by exact_mod_cast hhalf.le) (by rw [hcardsd]; linarith)
        hcross2

end RootSetting

end LargeCharacteristic
