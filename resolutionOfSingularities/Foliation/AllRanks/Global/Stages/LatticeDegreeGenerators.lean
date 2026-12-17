import Foliation.AllRanks.Global.Stages.InvariantOrderAndLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace Foliation.AllRanks.Global.Stages

open Resolution

variable {M : Type v} [CommRing M]

def HasLatticeDegrees (w : ℕ) (S : Set (M × ℚ)) : Prop :=
  ∀ p ∈ S, (∃ z : ℤ, (w : ℚ) * p.2 = z) ∧ 0 < p.2 ∧ p.2 ≤ 1

lemma hasLatticeDegrees_coeffGens (Δ : DerivationDatum M) (w : ℕ) (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (ι : ℚ)
    (hι : 0 ≤ ι) (n : ℕ) (hn : (w : ℚ) * ι = n) (hS : HasLatticeDegrees w S) : HasLatticeDegrees w (Δ.coeffGens G S ι) := by
  rintro p ⟨g, b, m, hgb, -, hp, hpos⟩
  obtain ⟨⟨z, hz⟩, -, hb1⟩ := hS _ hgb
  refine ⟨⟨z - m * n, ?_⟩, hpos, ?_⟩
  · rw [hp]
    push_cast
    rw [← hn, ← hz]
    ring
  · rw [hp]
    have := mul_nonneg (Nat.cast_nonneg (α := ℚ) m) hι
    linarith

lemma hasLatticeDegrees_S (Δ : DerivationDatum M) (q : Ideal M) (w : ℕ) :
    ∀ ys : List M, Δ.IsContactSystem q ys → (∀ c ∈ Δ.invariantList q ys, 0 ≤ c ∧ ∃ n : ℕ, (w : ℚ) * (1 / c) = n) →
      HasLatticeDegrees w (Δ.stageGens q ys)
  | [] => fun _ _ p hp => by
      obtain ⟨-, h2⟩ := hp
      rw [h2]
      exact ⟨⟨w, by simp⟩, by norm_num, le_rfl⟩
  | x :: ys => fun hc ha => by
      obtain ⟨hcys, hne, -, -⟩ := hc
      have ha' : ∀ c ∈ Δ.invariantList q ys, 0 ≤ c ∧ ∃ n : ℕ, (w : ℚ) * (1 / c) = n := fun c h =>
        ha c (by simp only [DerivationDatum.invariantList]; exact List.mem_append_left _ h)
      have hlast := ha (untopOrZero (Δ.nextStageInvariant q ys)) (by simp [DerivationDatum.invariantList])
      obtain ⟨c, hcdef⟩ : ∃ c : ℚ, Δ.nextStageInvariant q ys = c := by
        revert hne
        cases Δ.nextStageInvariant q ys with
        | top => intro h; exact absurd rfl h
        | coe c => intro _; exact ⟨c, rfl⟩
      show HasLatticeDegrees w (Δ.coeffGens (Δ.fieldsVanishingOn ys) (Δ.stageGens q ys) (recipWithTop (Δ.nextInvariant (Δ.fieldsVanishingOn ys) (Δ.stageGens q ys) q)))
      have e1 : Δ.nextInvariant (Δ.fieldsVanishingOn ys) (Δ.stageGens q ys) q = Δ.nextStageInvariant q ys := rfl
      rw [e1, hcdef]
      rw [hcdef] at hlast
      obtain ⟨hc0, n, hn⟩ := hlast
      have hr : recipWithTop (c : WithTop ℚ) = 1 / c := rfl
      have hf : untopOrZero (c : WithTop ℚ) = c := rfl
      rw [hf] at hc0 hn
      rw [hr]
      exact hasLatticeDegrees_coeffGens Δ w _ _ _ (by positivity) n hn (hasLatticeDegrees_S Δ q w ys hcys ha')

lemma hasLatticeDegrees_J (Δ : DerivationDatum M) (q : Ideal M) (w : ℕ) (xs : List M) (hc : Δ.IsContactSystem q xs)
    (ha : ∀ c ∈ Δ.invariantList q xs, 0 ≤ c ∧ ∃ n : ℕ, (w : ℚ) * (1 / c) = n) :
    HasLatticeDegrees w (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop ⊤)) :=
  hasLatticeDegrees_coeffGens Δ w _ _ _ le_rfl 0 (by simp [recipWithTop]) (hasLatticeDegrees_S Δ q w xs hc ha)

lemma exists_finset_span_eq [IsNoetherianRing M] (s : Set M) :
    ∃ t : Finset M, (t : Set M) ⊆ s ∧ Ideal.span (t : Set M) = Ideal.span s := by
  classical
  obtain ⟨t0, ht0⟩ := (IsNoetherian.noetherian (Ideal.span s) : (Ideal.span s).FG)
  have hmem : ∀ x ∈ t0, ∃ T : Finset M, (T : Set M) ⊆ s ∧ x ∈ Submodule.span M (T : Set M) := by
    intro x hx
    have : x ∈ Submodule.span M s := by
      have := Submodule.subset_span (R := M) (s := (t0 : Set M)) hx
      rw [ht0] at this
      exact this
    exact Submodule.mem_span_finite_of_mem_span this
  choose! T hT hxT using hmem
  refine ⟨t0.biUnion T, ?_, ?_⟩
  · intro y hy
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    exact hT x hx hyx
  · apply le_antisymm
    · apply Ideal.span_mono
      intro y hy
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      exact hT x hx hyx
    · rw [← ht0, Submodule.span_le]
      intro x hx
      refine Submodule.span_mono ?_ (hxT x hx)
      intro y hy
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
      exact ⟨x, hx, hy⟩

theorem exists_finite_rees_generators [IsNoetherianRing M] (w : ℕ) (hw : 1 ≤ w) (S : Set (M × ℚ)) (hS : HasLatticeDegrees w S) :
    ∃ T : Finset (M × ℚ), (T : Set (M × ℚ)) ⊆ S ∧ ∀ e, reesOfGens (T : Set (M × ℚ)) e = reesOfGens S e := by
  have hw0 : (0 : ℚ) < w := by exact_mod_cast hw
  choose t ht hspan using fun k : ℕ => exists_finset_span_eq {g : M | (g, (k : ℚ) / w) ∈ S}
  classical
  let T : Finset (M × ℚ) := (Finset.range (w + 1)).biUnion (fun k => (t k).image (fun g => (g, (k : ℚ) / w)))
  have hTS : (T : Set (M × ℚ)) ⊆ S := by
    intro p hp
    simp only [T, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe] at hp
    obtain ⟨k, -, g, hg, rfl⟩ := hp
    exact ht k hg
  refine ⟨T, hTS, fun e => le_antisymm ?_ ?_⟩
  · apply Ideal.span_mono
    rintro y ⟨l, hl, hsum, rfl⟩
    exact ⟨l, fun p hp => hTS (hl p hp), hsum, rfl⟩
  ·
    have key : ∀ l : List (M × ℚ), (∀ p ∈ l, p ∈ S) → (l.map Prod.fst).prod ∈ Ideal.span
        {y | ∃ l' : List (M × ℚ), (∀ p ∈ l', p ∈ T) ∧ (l'.map Prod.snd).sum = (l.map Prod.snd).sum ∧
          y = (l'.map Prod.fst).prod} := by
      intro l
      induction l with
      | nil => intro _; exact Ideal.subset_span ⟨[], by simp, by simp, by simp⟩
      | cons p l ih =>
        intro hl
        obtain ⟨g, d⟩ := p
        have hp := hl (g, d) (List.mem_cons_self ..)
        obtain ⟨⟨z, hz⟩, hd0, hd1⟩ := hS _ hp
        have hz0 : 0 ≤ z := by
          have : (0 : ℚ) ≤ z := by rw [← hz]; exact mul_nonneg hw0.le hd0.le
          exact_mod_cast this
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
        have hdk : d = (k : ℚ) / w := by
          field_simp
          have : (w : ℚ) * d = k := by simpa using hz
          linarith
        have hkw : k ≤ w := by
          have : (k : ℚ) ≤ w := by
            have : (w : ℚ) * d ≤ w * 1 := mul_le_mul_of_nonneg_left hd1 hw0.le
            simp at hz; linarith
          exact_mod_cast this
        have hg : g ∈ Ideal.span (t k : Set M) := by
          rw [hspan k]
          apply Ideal.subset_span
          show (g, (k : ℚ) / w) ∈ S
          rw [← hdk]; exact hp
        have hrest := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        have hmul := Ideal.mul_mem_mul hg hrest
        rw [Ideal.span_mul_span'] at hmul
        refine Ideal.span_mono ?_ hmul
        rintro y ⟨a, ha, b, ⟨l', hl', hs', rfl⟩, rfl⟩
        refine ⟨(a, d) :: l', ?_, ?_, ?_⟩
        · intro p hp'
          rcases List.mem_cons.mp hp' with rfl | hp'
          · simp only [T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
            exact ⟨k, by omega, a, ha, by rw [hdk]⟩
          · exact hl' p hp'
        · simp [hs']
        · simp
    apply Ideal.span_le.mpr
    rintro y ⟨l, hl, hsum, rfl⟩
    refine Ideal.span_le.mpr ?_ (key l hl)
    rintro y ⟨l', hl', hs', rfl⟩
    exact Ideal.subset_span ⟨l', hl', by rw [hs']; exact hsum, rfl⟩

end Foliation.AllRanks.Global.Stages

end
