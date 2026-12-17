import Mathlib
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization

noncomputable def profile (h : ℚ) (R K : ℕ) : ℚ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  let b := if R ≤ 1 then 0 else 1
  let c := if b = 0 then 0 else K
  toLex (h, toLex (b, toLex (c, if c = 0 then 0 else R)))

noncomputable def exchangeCoeff {α : Type*} (r : α → ℚ) (e : ℚ) (u j : α) : ℚ :=
  ((if r j < 0 then 1 else 0) - (if r u < 0 then 1 else 0) * r j / r u) / e

noncomputable def pieceWeight {α : Type*} (r : α → ℚ) (e : ℚ) (u : α) : Option α → ℚ
  | none => |r u|
  | some j => |r u| * |exchangeCoeff r e u j|

def HasGoodNegativePart {α : Type*} (s : Finset α) (r : α → ℚ) : Prop :=
  (∃ j ∈ s, r j = -1) ∧ ((∀ j ∈ s, r j ≠ 1) ∨ 2 ≤ (s.filter (fun j => 0 < r j)).card)

theorem profile_of_le_one {M : ℚ} {R K : ℕ} (hR : R ≤ 1) : profile M R K = toLex (M, toLex (0, toLex (0, 0))) := by
  simp [profile, hR]

theorem profile_of_one_lt {M : ℚ} {R K : ℕ} (hR : ¬ R ≤ 1) :
    profile M R K = toLex (M, toLex (1, toLex (K, if K = 0 then 0 else R))) := by
  simp [profile, hR]

theorem profile_lt {M : ℚ} {R K R0 K0 : ℕ} (hM : M ≤ 1)
    (h : M < 1 ∨ (2 ≤ R0 ∧ 0 < K0 ∧ (R ≤ 1 ∨ K < K0 ∨ (K ≤ K0 ∧ R < R0)))) :
    profile M R K < profile 1 R0 K0 := by
  rcases hM.lt_or_eq with hlt | rfl
  · simp [profile, Prod.Lex.toLex_lt_toLex, hlt]
  · rcases h with h | ⟨hR0, hK0, hrest⟩
    · exact absurd h (lt_irrefl 1)
    · rw [profile_of_one_lt (M := 1) (R := R0) (K := K0) (by omega)]
      by_cases hR : R ≤ 1
      · rw [profile_of_le_one (M := 1) (K := K) hR]
        simp [Prod.Lex.toLex_lt_toLex]
      · rw [profile_of_one_lt (M := 1) (K := K) hR]
        simp only [Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or, true_and]
        split_ifs <;> omega

theorem profile_le {M : ℚ} {R K R0 K0 : ℕ} (hM : M ≤ 1) (hR : R ≤ R0) (hK : K ≤ K0) :
    profile M R K ≤ profile 1 R0 K0 := by
  rcases hM.lt_or_eq with hlt | rfl
  · simp [profile, Prod.Lex.toLex_le_toLex, hlt]
  · by_cases hR1 : R ≤ 1
    · rw [profile_of_le_one (M := 1) (K := K) hR1]
      by_cases hR01 : R0 ≤ 1
      · rw [profile_of_le_one (M := 1) (K := K0) hR01]
      · rw [profile_of_one_lt (M := 1) (K := K0) hR01]
        simp [Prod.Lex.toLex_le_toLex]
    · rw [profile_of_one_lt (M := 1) (K := K) hR1, profile_of_one_lt (M := 1) (R := R0) (K := K0) (by omega)]
      simp only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, false_or, true_and]
      split_ifs <;> omega

theorem pieceWeight_some {α : Type*} (r : α → ℚ) {e : ℚ} (he : 0 < e) (u j : α) (hru : r u ≠ 0) :
    pieceWeight r e u (some j) = |(if r j < 0 then r u else 0) - (if r u < 0 then r j else 0)| / e := by
  simp only [pieceWeight, exchangeCoeff]
  rw [abs_div, abs_of_pos he, ← mul_div_assoc, ← abs_mul]
  congr 2
  split_ifs <;> (field_simp; try ring)

theorem abs_exchange_term_le_one {α : Type*} (r : α → ℚ) (u j : α) (hj : |r j| ≤ 1) (hu : |r u| ≤ 1) :
    |(if r j < 0 then r u else 0) - (if r u < 0 then r j else 0)| ≤ 1 := by
  rw [abs_le] at hj hu ⊢
  split_ifs <;> constructor <;> linarith

private theorem getD_injOn_insertNone {α : Type*} (s : Finset α) (u : α) (F : Finset (Option α))
    (hF : F ⊆ Finset.insertNone (s.erase u)) : Set.InjOn (fun o : Option α => o.getD u) F := by
  intro a ha b hb hab
  have ha' := hF ha
  have hb' := hF hb
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      simp at hab hb'
      exact absurd hab.symm hb'.1
  | some i =>
    cases b with
    | none =>
      simp at hab ha'
      exact absurd hab ha'.1
    | some j =>
      simp at hab
      rw [hab]

private theorem getD_mem_of_insertNone {α : Type*} (s : Finset α) (u : α) (hu : u ∈ s) (o : Option α)
    (ho : o ∈ Finset.insertNone (s.erase u)) : o.getD u ∈ s := by
  cases o with
  | none => exact hu
  | some j =>
    have h' : j ∈ s.erase u := by simpa using ho
    exact Finset.mem_of_mem_erase h'

theorem card_le_of_getD {α : Type*} (s : Finset α) (u : α) (hu : u ∈ s) (F : Finset (Option α))
    (hF : F ⊆ Finset.insertNone (s.erase u)) (P : α → Prop) [DecidablePred P] (h : ∀ o ∈ F, P (o.getD u)) :
    F.card ≤ (s.filter P).card := by
  have hsub : F.image (fun o => o.getD u) ⊆ s.filter P := by
    intro y hy
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨getD_mem_of_insertNone s u hu o (hF ho), h o ho⟩
  rw [← Finset.card_image_of_injOn (getD_injOn_insertNone s u F hF)]
  exact Finset.card_le_card hsub

theorem card_lt_of_getD {α : Type*} (s : Finset α) (u : α) (hu : u ∈ s) (F : Finset (Option α))
    (hF : F ⊆ Finset.insertNone (s.erase u)) (P : α → Prop) [DecidablePred P] (h : ∀ o ∈ F, P (o.getD u))
    (x : α) (hx : x ∈ s) (hPx : P x) (hne : ∀ o ∈ F, o.getD u ≠ x) :
    F.card < (s.filter P).card := by
  have hsub : F.image (fun o => o.getD u) ⊆ s.filter P := by
    intro y hy
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨getD_mem_of_insertNone s u hu o (hF ho), h o ho⟩
  rw [← Finset.card_image_of_injOn (getD_injOn_insertNone s u F hF)]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨x, Finset.mem_filter.mpr ⟨hx, hPx⟩, fun hxi => ?_⟩
  obtain ⟨o, ho, hox⟩ := Finset.mem_image.mp hxi
  exact hne o ho hox

theorem two_le_card_filter {α : Type*} {s : Finset α} {P : α → Prop} [DecidablePred P] {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hPa : P a) (hPb : P b) (hab : a ≠ b) : 2 ≤ (s.filter P).card := by
  have hsub : ({a, b} : Finset α) ⊆ s.filter P := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, hPa⟩
    · exact Finset.mem_filter.mpr ⟨hb, hPb⟩
  calc 2 = ({a, b} : Finset α).card := (Finset.card_pair hab).symm
    _ ≤ _ := Finset.card_le_card hsub

theorem hasGoodNegativePart_or_neg {α : Type*} (s : Finset α) (r : α → ℚ) (hr1 : ∀ j ∈ s, |r j| ≤ 1)
    (hmax : ∃ j ∈ s, |r j| = 1) (h3 : 3 ≤ (s.filter (fun j => r j ≠ 0)).card) :
    HasGoodNegativePart s r ∨ HasGoodNegativePart s (fun j => - r j) := by
  obtain ⟨j1, hj1s, hj1⟩ := hmax
  have hcount : (s.filter (fun j => r j ≠ 0)).card ≤
      (s.filter (fun j => 0 < r j)).card + (s.filter (fun j => 0 < -r j)).card := by
    calc (s.filter (fun j => r j ≠ 0)).card
        ≤ ((s.filter (fun j => 0 < r j)) ∪ (s.filter (fun j => 0 < -r j))).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases lt_or_gt_of_ne hx.2 with h | h
          · right; exact ⟨hx.1, by linarith⟩
          · left; exact ⟨hx.1, h⟩
      _ ≤ _ := Finset.card_union_le _ _
  unfold HasGoodNegativePart
  beta_reduce
  by_cases hA : ∃ j ∈ s, r j = -1
  · by_cases hB : ∃ j ∈ s, r j = 1
    · by_cases hp : 2 ≤ (s.filter (fun j => 0 < r j)).card
      · left; exact ⟨hA, Or.inr hp⟩
      · right
        obtain ⟨j, hj, hjb⟩ := hB
        exact ⟨⟨j, hj, by rw [hjb]⟩, Or.inr (by omega)⟩
    · left
      refine ⟨hA, Or.inl ?_⟩
      intro j hj hjb
      exact hB ⟨j, hj, hjb⟩
  · right
    have hj1' : r j1 = 1 := by
      rcases (abs_eq zero_le_one).mp hj1 with h | h
      · exact h
      · exact absurd ⟨j1, hj1s, h⟩ hA
    refine ⟨⟨j1, hj1s, by rw [hj1']⟩, Or.inl ?_⟩
    intro j hj hj'
    exact hA ⟨j, hj, by linarith⟩

theorem pieceWeight_profile_le {α : Type*} (s : Finset α) (r : α → ℚ) (e : ℚ)
    (hr1 : ∀ j ∈ s, |r j| ≤ 1) (h3 : 3 ≤ (s.filter (fun j => r j ≠ 0)).card) (hneg : HasGoodNegativePart s r)
    (he : 1 ≤ e) (u : α) (hu : u ∈ s) (hru : r u ≠ 0) :
    profile ((Finset.insertNone (s.erase u)).sup' ⟨none, by simp⟩ (pieceWeight r e u))
        ((Finset.insertNone (s.erase u)).filter
          (fun o => pieceWeight r e u o = (Finset.insertNone (s.erase u)).sup' ⟨none, by simp⟩ (pieceWeight r e u))).card
        ((Finset.insertNone (s.erase u)).filter (fun o => pieceWeight r e u o ≠ 0)).card
      ≤ profile 1 (s.filter (fun j => |r j| = 1)).card (s.filter (fun j => r j ≠ 0)).card ∧
    (profile ((Finset.insertNone (s.erase u)).sup' ⟨none, by simp⟩ (pieceWeight r e u))
        ((Finset.insertNone (s.erase u)).filter
          (fun o => pieceWeight r e u o = (Finset.insertNone (s.erase u)).sup' ⟨none, by simp⟩ (pieceWeight r e u))).card
        ((Finset.insertNone (s.erase u)).filter (fun o => pieceWeight r e u o ≠ 0)).card
      = profile 1 (s.filter (fun j => |r j| = 1)).card (s.filter (fun j => r j ≠ 0)).card →
      r u = -1 ∧ (∀ j ∈ s, r j = -1 → j = u) ∧ ∀ j ∈ s.erase u, 0 ≤ exchangeCoeff r e u j) := by
  have he0 : (0:ℚ) < e := by linarith
  have hru1 := hr1 u hu
  rw [abs_le] at hru1
  have hWn : pieceWeight r e u none = |r u| := rfl
  have hWs : ∀ j, pieceWeight r e u (some j) =
      |(if r j < 0 then r u else 0) - (if r u < 0 then r j else 0)| / e :=
    fun j => pieceWeight_some r he0 u j hru
  have hmemS : ∀ j, some j ∈ Finset.insertNone (s.erase u) → j ∈ s ∧ j ≠ u := by
    intro j hj
    have h' : j ∈ s.erase u := by simpa using hj
    exact ⟨Finset.mem_of_mem_erase h', Finset.ne_of_mem_erase h'⟩
  have hle1 : ∀ o ∈ Finset.insertNone (s.erase u), pieceWeight r e u o ≤ 1 := by
    intro o ho
    cases o with
    | none => rw [hWn, abs_le]; exact hru1
    | some j =>
      rw [hWs, div_le_one he0]
      have := abs_exchange_term_le_one r u j (hr1 j (hmemS j ho).1) (hr1 u hu)
      linarith
  have hnz : ∀ o ∈ Finset.insertNone (s.erase u), pieceWeight r e u o ≠ 0 → r (o.getD u) ≠ 0 := by
    intro o _ hW
    cases o with
    | none => exact hru
    | some j =>
      simp only [Option.getD_some]
      intro hj0
      apply hW
      rw [hWs]
      simp [hj0]
  have hone_none : pieceWeight r e u none = 1 → r u < 0 → r u = -1 := by
    intro hW hrn
    rw [hWn, abs_of_neg hrn] at hW
    linarith
  have hone_some : r u < 0 → ∀ j, some j ∈ Finset.insertNone (s.erase u) →
      pieceWeight r e u (some j) = 1 → r j = 1 := by
    intro hrn j hj hW
    have hrj := hr1 j (hmemS j hj).1
    rw [abs_le] at hrj
    rw [hWs, div_eq_one_iff_eq (ne_of_gt he0), if_pos hrn] at hW
    split_ifs at hW with h1
    · exfalso
      rcases (abs_eq (by linarith)).mp hW with h | h <;> linarith
    · rw [zero_sub, abs_neg, abs_of_nonneg (not_lt.mp h1)] at hW
      linarith
  have hpos_one : 0 < r u → ∀ o ∈ Finset.insertNone (s.erase u), pieceWeight r e u o = 1 → r u = 1 := by
    intro hrp o _ hW
    cases o with
    | none => rw [hWn, abs_of_pos hrp] at hW; exact hW
    | some j =>
      rw [hWs, div_eq_one_iff_eq (ne_of_gt he0), if_neg (not_lt.mpr hrp.le), sub_zero] at hW
      split_ifs at hW
      · rw [abs_of_pos hrp] at hW; linarith
      · rw [abs_zero] at hW; linarith
  have hzero : 0 < r u → ∀ j, 0 ≤ r j → pieceWeight r e u (some j) = 0 := by
    intro hrp j hj
    rw [hWs, if_neg (not_lt.mpr hj), if_neg (not_lt.mpr hrp.le)]
    simp
  obtain ⟨o0, ho0, hMo0⟩ := Finset.exists_mem_eq_sup'
    (⟨none, by simp⟩ : (Finset.insertNone (s.erase u)).Nonempty) (pieceWeight r e u)
  have hMle : (Finset.insertNone (s.erase u)).sup' ⟨none, by simp⟩ (pieceWeight r e u) ≤ 1 :=
    Finset.sup'_le _ _ hle1
  have hK : ((Finset.insertNone (s.erase u)).filter (fun o => pieceWeight r e u o ≠ 0)).card
      ≤ (s.filter (fun j => r j ≠ 0)).card :=
    card_le_of_getD s u hu _ (Finset.filter_subset _ _) (fun j => r j ≠ 0)
      (fun o ho => hnz o (Finset.mem_filter.mp ho).1 (Finset.mem_filter.mp ho).2)
  set M := (Finset.insertNone (s.erase u)).sup' ⟨none, by simp⟩ (pieceWeight r e u) with hM
  set R := ((Finset.insertNone (s.erase u)).filter (fun o => pieceWeight r e u o = M)).card with hRdef
  set K := ((Finset.insertNone (s.erase u)).filter (fun o => pieceWeight r e u o ≠ 0)).card with hKdef
  set R0 := (s.filter (fun j => |r j| = 1)).card with hR0def
  set K0 := (s.filter (fun j => r j ≠ 0)).card with hK0def
  obtain ⟨⟨j0, hj0s, hj0⟩, hgood⟩ := hneg
  rcases hMle.lt_or_eq with hMlt | hM1
  · have hlt : profile M R K < profile 1 R0 K0 := profile_lt hMle (Or.inl hMlt)
    exact ⟨hlt.le, fun h => absurd h hlt.ne⟩
  have hW0 : pieceWeight r e u o0 = 1 := hMo0.symm.trans hM1
  have hRle : ∀ o ∈ (Finset.insertNone (s.erase u)).filter (fun o => pieceWeight r e u o = M),
      r u < 0 → |r (o.getD u)| = 1 := by
    intro o ho hrn
    rw [Finset.mem_filter, hM1] at ho
    cases o with
    | none => show |r u| = 1; rw [hone_none ho.2 hrn]; norm_num
    | some j => show |r j| = 1; rw [hone_some hrn j ho.1 ho.2]; norm_num
  rcases lt_or_gt_of_ne hru with hrn | hrp
  · have hR : R ≤ R0 := card_le_of_getD s u hu _ (Finset.filter_subset _ _) (fun j => |r j| = 1)
      (fun o ho => hRle o ho hrn)
    refine ⟨profile_le hMle hR hK, fun heq => ?_⟩
    have key : r u = -1 ∧ ∀ j ∈ s, r j = -1 → j = u := by
      by_cases hR0 : R0 ≤ 1
      · have hru_m1 : r u = -1 := by
          cases o0 with
          | none => exact hone_none hW0 hrn
          | some j =>
            exfalso
            have hj1 := hone_some hrn j ho0 hW0
            have hjs := (hmemS j ho0).1
            have h2 : 2 ≤ R0 := two_le_card_filter hjs hj0s (by simp [hj1]) (by simp [hj0])
              (by intro h; rw [h] at hj1; linarith)
            omega
        refine ⟨hru_m1, fun j hj hjm => ?_⟩
        by_contra hne
        have h2 : 2 ≤ R0 := two_le_card_filter hj hu (by simp [hjm]) (by simp [hru_m1]) hne
        omega
      · have hRR : R = R0 := by
          rw [profile_of_one_lt hR0] at heq
          by_cases hR1 : R ≤ 1
          · rw [profile_of_le_one hR1] at heq
            simp at heq
          · rw [profile_of_one_lt hR1] at heq
            simp at heq
            obtain ⟨-, hKK, hif⟩ := heq
            rw [hKK] at hif
            split_ifs at hif <;> omega
        have hnot : ∀ x ∈ s, r x = -1 → x ≠ u → False := by
          intro x hx hxm hxu
          have hlt : R < R0 := card_lt_of_getD s u hu _ (Finset.filter_subset _ _) (fun j => |r j| = 1)
            (fun o ho => hRle o ho hrn) x hx (by simp [hxm])
            (by
              intro o ho hox
              rw [Finset.mem_filter, hM1] at ho
              cases o with
              | none => exact hxu hox.symm
              | some j =>
                have h1 := hone_some hrn j ho.1 ho.2
                simp only [Option.getD_some] at hox
                rw [hox] at h1
                linarith)
          omega
        have hru_m1 : r u = -1 := by
          by_contra hne
          exact hnot j0 hj0s hj0 (by intro h; rw [h] at hj0; exact hne hj0)
        refine ⟨hru_m1, fun j hj hjm => ?_⟩
        by_contra hne
        exact hnot j hj hjm hne
    obtain ⟨hm1, huniq⟩ := key
    refine ⟨hm1, huniq, fun j hj => ?_⟩
    have hrj := hr1 j (Finset.mem_of_mem_erase hj)
    rw [abs_le] at hrj
    unfold exchangeCoeff
    rw [hm1, if_pos (by norm_num : (-1:ℚ) < 0), show (1:ℚ) * r j / -1 = -r j by ring]
    apply div_nonneg ?_ he0.le
    split_ifs <;> linarith
  · have hru1' : r u = 1 := hpos_one hrp o0 ho0 hW0
    have hpos2 : 2 ≤ (s.filter (fun j => 0 < r j)).card := by
      rcases hgood with h | h
      · exact absurd hru1' (h u hu)
      · exact h
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (s.filter (fun j => 0 < r j)).card)
    rw [Finset.mem_filter] at ha hb
    obtain ⟨x, hx, hxpos, hxu⟩ : ∃ x ∈ s, 0 < r x ∧ x ≠ u := by
      by_cases hau : a = u
      · exact ⟨b, hb.1, hb.2, fun h => hab (hau.trans h.symm)⟩
      · exact ⟨a, ha.1, ha.2, hau⟩
    have hR0 : 2 ≤ R0 := two_le_card_filter hu hj0s (by simp [hru1']) (by simp [hj0])
      (by intro h; rw [← h] at hj0; linarith)
    have hKlt : K < K0 := card_lt_of_getD s u hu _ (Finset.filter_subset _ _) (fun j => r j ≠ 0)
      (fun o ho => hnz o (Finset.mem_filter.mp ho).1 (Finset.mem_filter.mp ho).2) x hx (ne_of_gt hxpos)
      (by
        intro o ho hox
        rw [Finset.mem_filter] at ho
        cases o with
        | none => exact hxu hox.symm
        | some j =>
          simp only [Option.getD_some] at hox
          subst hox
          exact ho.2 (hzero hrp j hxpos.le))
    have hlt : profile M R K < profile 1 R0 K0 :=
      profile_lt hMle (Or.inr ⟨hR0, by omega, Or.inr (Or.inl hKlt)⟩)
    exact ⟨hlt.le, fun h => absurd h hlt.ne⟩

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
