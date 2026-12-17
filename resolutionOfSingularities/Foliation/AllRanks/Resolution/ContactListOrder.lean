import Foliation.AllRanks.Resolution.InvariantChartStatementsAnyUniverse

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Resolution

namespace ContactLists

lemma append_cons_lt_append_cons {α : Type*} [LinearOrder α] (l : List α) {a b : α} (t1 t2 : List α) (h : a < b) :
    l ++ a :: t1 < l ++ b :: t2 := by
  induction l with
  | nil => exact List.Lex.rel h
  | cons c l ih => exact List.Lex.cons ih

variable {M : Type u} [CommRing M] (D : DerivationDatum M) (q : Ideal M)

lemma isContactSystem_drop : ∀ (Z : List M) (m : ℕ), D.IsContactSystem q Z → D.IsContactSystem q (Z.drop m)
  | [], _, _ => by simp [DerivationDatum.IsContactSystem]
  | _ :: _, 0, h => h
  | _ :: Z, m + 1, h => isContactSystem_drop Z m h.1

lemma exists_invariantList_eq_invariantList_drop_append : ∀ (Z : List M) (m : ℕ), ∃ L, D.invariantList q Z = D.invariantList q (Z.drop m) ++ L
  | [], _ => ⟨[], by simp⟩
  | _ :: _, 0 => ⟨[], by simp⟩
  | z :: Z, m + 1 => by
    obtain ⟨L, hL⟩ := exists_invariantList_eq_invariantList_drop_append Z m
    exact ⟨L ++ [untopOrZero (D.nextStageInvariant q Z)], by simp [DerivationDatum.invariantList, hL]⟩

lemma exists_invariantList_eq_invariantList_drop_succ_append : ∀ (Z : List M) (m : ℕ), m < Z.length →
    ∃ L, D.invariantList q Z = D.invariantList q (Z.drop (m + 1)) ++ untopOrZero (D.nextStageInvariant q (Z.drop (m + 1))) :: L
  | [], _, h => by simp at h
  | z :: Z, 0, _ => ⟨[], by simp [DerivationDatum.invariantList]⟩
  | z :: Z, m + 1, h => by
    obtain ⟨L, hL⟩ := exists_invariantList_eq_invariantList_drop_succ_append Z m (by simpa using h)
    exact ⟨L ++ [untopOrZero (D.nextStageInvariant q Z)], by simp [DerivationDatum.invariantList, hL]⟩

lemma coe_fin {a : WithTop ℚ} (h : a ≠ ⊤) : ((untopOrZero a : ℚ) : WithTop ℚ) = a := by
  cases a with
  | top => exact absurd rfl h
  | coe a => rfl

def nextEntry (v : List ℚ) (j : ℕ) : WithTop ℚ :=
  match v.drop j with
  | [] => ⊤
  | c :: _ => (c : WithTop ℚ)

lemma exists_map_append_top_eq (v : List ℚ) (j : ℕ) : ∃ t, v.map ((↑) : ℚ → WithTop ℚ) ++ [⊤] =
    (v.take j).map ((↑) : ℚ → WithTop ℚ) ++ nextEntry v j :: t := by
  unfold nextEntry
  rcases h : v.drop j with _ | ⟨c, t⟩
  · refine ⟨[], ?_⟩
    have : v.take j = v := by
      rw [List.take_eq_self_iff]; exact List.drop_eq_nil_iff.mp h
    simp [this]
  · refine ⟨t.map ((↑) : ℚ → WithTop ℚ) ++ [⊤], ?_⟩
    conv_lhs => rw [← List.take_append_drop j v, h]
    simp

theorem nextEntry_le_nextStageInvariant_of_not_invariantLexLt (hd1 : AnyUniverse.ContactsLeRankAndRunExists.{u}) (h2 : AnyUniverse.InvariantIndependentOfContacts.{u}) (hD : D.IsLieDatum) (hq : q.IsPrime) (hR : D.ideal ≤ q)
    (v : List ℚ) (hge : ¬ InvariantLexLt (D.invariantAt q) v) (Z : List M) (hZ : D.IsContactSystem q Z)
    (hZv : D.invariantList q Z = v.take Z.length) : nextEntry v Z.length ≤ D.nextStageInvariant q Z := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨Zr, hZr, -⟩ := (hd1 D q hD hq hR).2
  have hinv := ((h2 D q hD hq hR).2 Zr hZr).1
  apply hge
  rw [hinv]
  unfold InvariantLexLt
  rcases Nat.lt_or_ge Zr.length Z.length with hl | hl
  ·
    exfalso
    set m := Z.length - Zr.length
    have hm : Z.length - (m - 1) = Zr.length + 1 := by omega
    have hc1 := isContactSystem_drop D q Z (m - 1) hZ
    obtain ⟨z, e⟩ : ∃ z, Z.drop (m - 1) = z :: Z.drop m := by
      have hlen : (Z.drop (m - 1)).length = Zr.length + 1 := by rw [List.length_drop]; omega
      rcases hZd : Z.drop (m - 1) with _ | ⟨z, Z'⟩
      · rw [hZd] at hlen; simp at hlen
      · have : Z.drop m = Z' := by
          have : m = (m - 1) + 1 := by omega
          rw [this, ← List.drop_drop, hZd]; simp
        exact ⟨z, by rw [this]⟩
    rw [e] at hc1
    have hne := hc1.2.1
    have hlen' : (Z.drop m).length = Zr.length := by rw [List.length_drop]; omega
    have := ((h2 D q hD hq hR).1 Zr (Z.drop m) hZr.1 hc1.1 hlen'.symm).2.2.1
    rw [← this, hZr.2] at hne
    exact hne rfl
  · set m := Zr.length - Z.length
    have hc := isContactSystem_drop D q Zr m hZr.1
    have hlen : (Zr.drop m).length = Z.length := by rw [List.length_drop]; omega
    obtain ⟨hA, -, hN, -⟩ := (h2 D q hD hq hR).1 (Zr.drop m) Z hc hZ hlen
    obtain ⟨t, ht⟩ := exists_map_append_top_eq v Z.length
    rw [ht]
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · exfalso
      have : Zr.drop m = Zr := by rw [hm0]; simp
      rw [this, hZr.2] at hN
      rw [← hN] at hlt
      exact absurd hlt (not_lt.mpr le_top)
    · obtain ⟨L, hL⟩ := exists_invariantList_eq_invariantList_drop_succ_append D q Zr (m - 1) (by omega)
      have e : m - 1 + 1 = m := by omega
      rw [e] at hL
      rw [hL, hA, hZv, hN]
      have hne : D.nextStageInvariant q Z ≠ ⊤ := ne_top_of_lt hlt
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, coe_fin hne]
      exact append_cons_lt_append_cons _ _ _ hlt

end ContactLists

end Foliation.AllRanks.Resolution

end
