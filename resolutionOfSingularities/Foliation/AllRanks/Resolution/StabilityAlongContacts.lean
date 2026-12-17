import Foliation.AllRanks.Resolution.LeastRatioOfFiniteDegrees
import Foliation.AllRanks.Resolution.ContactFieldsBasis
namespace Foliation.AllRanks.Resolution end Foliation.AllRanks.Resolution

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ContactStages

open Resolution Finset

variable {M : Type*} [CommRing M]

lemma exists_get_eq_of_mem_drop {xs : List M} {n : ℕ} {x : M} (hx : x ∈ xs.drop n) :
    ∃ i : Fin xs.length, n ≤ i.val ∧ xs.get i = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi' : n + i < xs.length := by simp at hi; omega
  exact ⟨⟨n + i, hi'⟩, by simp, by simp [List.getElem_drop]⟩

lemma get_mem_drop_of_le {xs : List M} {n : ℕ} (i : Fin xs.length) (h : n ≤ i.val) :
    xs.get i ∈ xs.drop n := by
  have hi : i.val - n < (xs.drop n).length := by simp; omega
  rw [List.mem_iff_getElem]
  refine ⟨i.val - n, hi, ?_⟩
  rw [List.getElem_drop]
  simp only [List.get_eq_getElem]
  congr 1
  omega

lemma memNear_of_degree_eq {q : Ideal M} {C : ℚ → Ideal M} {e e' : ℚ} (h : e = e') {z : M} (hz : MemNear q (C e) z) :
    MemNear q (C e') z := h ▸ hz

section
variable (Δ : DerivationDatum M)

lemma G_subset_G_drop (xs : List M) (k : ℕ) : Δ.fieldsVanishingOn xs ⊆ Δ.fieldsVanishingOn (xs.drop k) :=
  fun _ hη x hx => hη x (List.mem_of_mem_drop hx)

lemma a_drop_eq_nextStageInvariant_drop_succ (q : Ideal M) (xs : List M) (k : ℕ) (hk : k < xs.length) :
    Δ.stageInvariant q (xs.drop k) = Δ.nextStageInvariant q (xs.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk]; rfl

lemma memNear_sub_mul_of_mem_words (q : Ideal M) [q.IsPrime] {C : ℚ → Ideal M} (hanti : Antitone C)
    {G G' : Set (Fin Δ.rank → M)} (hGG : G ⊆ G') {d : ℚ} (hd : 0 ≤ d)
    (hst : ∀ η ∈ G', Δ.HasDegreeAt q C η d) {g : M} {e : ℚ} (hg : MemNear q (C e) g) :
    ∀ (m : ℕ) (y : M), y ∈ Δ.iteratedActions G g m → MemNear q (C (e - m * d)) y
  | 0, y, hy => by
    rw [Set.mem_singleton_iff.mp hy]; simpa using hg
  | m + 1, y, hy => by
    obtain ⟨θ, hθ, z, hz, rfl⟩ := hy
    have := memNear_act_of_hasDegreeAt Δ q (hanti (by linarith)) (hst θ (hGG hθ)) (memNear_sub_mul_of_mem_words q hanti hGG hd hst hg m z hz)
    exact memNear_of_degree_eq (by push_cast; ring) this

lemma mem_rees_coeffGens_of_mem_words {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)} {ι : ℚ} {g : M} {b : ℚ}
    (hgb : (g, b) ∈ S) {m : ℕ} {y : M} (hy : y ∈ Δ.iteratedActions G g m) :
    y ∈ reesOfGens (Δ.coeffGens G S ι) (b - m * ι) := by
  by_cases hpos : 0 < b - m * ι
  · exact fst_mem_rees_of_mem_gens (Δ.coeffGens G S ι) (p := (y, b - m * ι)) ⟨g, b, m, hgb, hy, rfl, hpos⟩ le_rfl
  · exact mem_rees_of_nonpos _ (le_of_not_gt hpos) y

lemma hasDegree_rees_coeffGens {G : Set (Fin Δ.rank → M)} (S : Set (M × ℚ)) {ι : ℚ} (hι : 0 ≤ ι)
    {θ : Fin Δ.rank → M} (hθ : θ ∈ G) : Δ.HasDegree (reesOfGens (Δ.coeffGens G S ι)) θ ι := by
  refine hasDegree_rees_of_gens Δ _ θ hι ?_
  rintro p ⟨g, b, m, hgb, hy, hp2, -⟩
  rw [hp2]
  have := mem_rees_coeffGens_of_mem_words Δ hgb (ι := ι) (m := m + 1) ⟨θ, hθ, p.1, hy, rfl⟩
  exact (show b - ((m + 1 : ℕ) : ℚ) * ι = b - m * ι - ι by push_cast; ring) ▸ this

lemma subset_coeffGens_of_positiveDegreeGens (G : Set (Fin Δ.rank → M)) {S : Set (M × ℚ)} (hS : PositiveDegreeGens S) (ι : ℚ) :
    S ⊆ Δ.coeffGens G S ι := by
  rintro ⟨g, b⟩ hgb
  exact ⟨g, b, 0, hgb, rfl, by simp, by simpa using hS _ hgb⟩

lemma C_le_Cof (q : Ideal M) (xs : List M) (a : WithTop ℚ) (e : ℚ) :
    Δ.stageRees q xs e ≤ Δ.stageCoeffRees q xs a e :=
  rees_mono (subset_coeffGens_of_positiveDegreeGens Δ _ (positiveDegreeGens_and_finite_degrees_S Δ q xs).1 _) e

lemma a_le_nextStageInvariant_of_nontrivialStableAt (q : Ideal M) [q.IsPrime] (xs : List M) (hA : Δ.NontrivialStableAt q xs (Δ.stageRees q xs))
    (hlen : 0 < xs.length) (ha : 0 < Δ.stageInvariant q xs) : Δ.stageInvariant q xs ≤ Δ.nextStageInvariant q xs := by
  rcases nextStageInvariant_eq_top_or_eq_least_ratio Δ q xs with ⟨h, -⟩ | ⟨ρ, h1, h2⟩
  · rw [h]; exact le_top
  by_contra hlt
  rw [not_le, h1] at hlt
  obtain ⟨g, b, m, hgb, ⟨y, hy, hyq⟩, hρ⟩ := h2.1
  have hb : 0 < b := (positiveDegreeGens_and_finite_degrees_S Δ q xs).1 _ hgb
  have hst := hA.2 0 hlen
  simp only [List.drop_zero] at hst
  have hNM := memNear_sub_mul_of_mem_words Δ q (rees_antitone _) (G_subset_G_drop Δ xs 1) (recipWithTop_nonneg ha.le) hst
    (memNear_of_mem (fst_mem_rees_of_mem_gens _ hgb le_rfl)) m y hy
  have hpos : 0 < b - m * recipWithTop (Δ.stageInvariant q xs) := by
    rw [sub_mul_recipWithTop_pos_iff ha hb m, ← hρ]; exact hlt
  exact hyq (mem_of_memNear_of_le (hA.1 _ hpos) hNM)

lemma one_le_nextStageInvariant_nil (q : Ideal M) [q.IsPrime] (hR : Δ.ideal ≤ q) : 1 ≤ Δ.nextStageInvariant q [] := by
  rcases nextStageInvariant_eq_top_or_eq_least_ratio Δ q [] with ⟨h, -⟩ | ⟨ρ, h1, h2⟩
  · rw [h]; exact le_top
  obtain ⟨g, b, m, hgb, ⟨y, hy, hyq⟩, hρ⟩ := h2.1
  obtain ⟨hgR, hb⟩ := hgb
  simp only at hgR hb
  rw [h1, hρ, hb]
  cases m with
  | zero => exact absurd (hR ((Set.mem_singleton_iff.mp hy) ▸ hgR)) hyq
  | succ m =>
    have : (1 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) / 1 := by rw [div_one]; push_cast; linarith
    exact_mod_cast this

lemma exists_isContactSystem_cons_of_nextStageInvariant_ne_top (q : Ideal M) (xs : List M) (hc : Δ.IsContactSystem q xs)
    (h1 : 1 ≤ Δ.nextStageInvariant q xs) (hne : Δ.nextStageInvariant q xs ≠ ⊤) : ∃ x, Δ.IsContactSystem q (x :: xs) := by
  rcases nextStageInvariant_eq_top_or_eq_least_ratio Δ q xs with ⟨h, -⟩ | ⟨ρ, hρN, h2⟩
  · exact absurd h hne
  obtain ⟨g, b, m, hgb, ⟨y, hy, hyq⟩, hρ⟩ := h2.1
  have hb : 0 < b := (positiveDegreeGens_and_finite_degrees_S Δ q xs).1 _ hgb
  cases m with
  | zero =>
    rw [hρN, hρ] at h1
    have : (1 : ℚ) ≤ ((0 : ℕ) : ℚ) / b := by exact_mod_cast h1
    simp at this; linarith
  | succ m =>
    obtain ⟨θ, hθ, z, hz, rfl⟩ := hy
    refine ⟨z, hc, hne, ?_, θ, hθ, hyq⟩
    have hm : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
    have hrec : recipWithTop (Δ.nextStageInvariant q xs) = b / ((m + 1 : ℕ) : ℚ) := by
      rw [hρN, recipWithTop_coe, hρ]; field_simp
    have heq : b - (m : ℚ) * recipWithTop (Δ.nextStageInvariant q xs) = recipWithTop (Δ.nextStageInvariant q xs) := by
      rw [hrec]; field_simp; push_cast; ring
    have hpos : 0 < b - (m : ℚ) * recipWithTop (Δ.nextStageInvariant q xs) := by
      rw [heq, hrec]; positivity
    exact fst_mem_rees_of_mem_gens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)))
      (p := (z, b - m * recipWithTop (Δ.nextStageInvariant q xs))) ⟨g, b, m, hgb, hz, rfl, hpos⟩
      heq.symm.le

lemma hasDegreeAt_cof_of_dual_to_contacts (q : Ideal M) [hq : q.IsPrime] (hD : Δ.IsLieDatum) (xs : List M)
    (hA : Δ.NontrivialStableAt q xs (Δ.stageRees q xs)) {u : M} (hu : u ∉ q) {Y : Fin xs.length → Fin Δ.rank → M}
    (hY : ∀ l i, Δ.action (Y l) (xs.get i) = if l = i then u else 0)
    {a : WithTop ℚ} (ha : 0 < a) (l : Fin xs.length) (hal : 0 ≤ recipWithTop (Δ.stageInvariant q (xs.drop l))) :
    Δ.HasDegreeAt q (Δ.stageCoeffRees q xs a) (Y l) (recipWithTop (Δ.stageInvariant q (xs.drop l))) := by
  set ι := recipWithTop a with hιdef
  set ιl := recipWithTop (Δ.stageInvariant q (xs.drop l)) with hιl
  have hι : 0 ≤ ι := recipWithTop_nonneg ha.le
  have hYG : Y l ∈ Δ.fieldsVanishingOn (xs.drop (l + 1)) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := exists_get_eq_of_mem_drop hx
    rw [hY, if_neg]
    intro h; rw [h] at hi; omega
  have hgl : ∀ θ ∈ Δ.fieldsVanishingOn xs, Δ.HasDegree (Δ.stageCoeffRees q xs a) θ ι := fun θ hθ => hasDegree_rees_coeffGens Δ _ hι hθ
  have hanti : Antitone (Δ.stageCoeffRees q xs a) := rees_antitone _

  have claim : ∀ (g : M) (b : ℚ), (g, b) ∈ Δ.stageGens q xs → ∀ (m : ℕ) (y : M),
      y ∈ Δ.iteratedActions (Δ.fieldsVanishingOn xs) g m → MemNear q (Δ.stageCoeffRees q xs a (b - m * ι - ιl)) (Δ.action (Y l) y) := by
    intro g b hgb m
    induction m with
    | zero =>
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      have h0 := hA.2 l l.isLt (Y l) hYG b g (fst_mem_rees_of_mem_gens _ hgb le_rfl)
      exact memNear_of_degree_eq (by simp [hιl]) (memNear_mono (C_le_Cof Δ q xs a _) h0)
    | succ m ih =>
      rintro _ ⟨θ, hθ, z, hz, rfl⟩
      have hIH := ih z hz
      let ζ : Fin Δ.rank → M := u • Δ.bracket (Y l) θ + Δ.action θ u • Y l
      have hζ : ζ ∈ Δ.fieldsVanishingOn xs := by
        intro x hx
        obtain ⟨i, rfl⟩ := List.get_of_mem hx
        simp only [ζ, act_add_left, act_smul_left, hD.2.2, hY, hθ _ hx, act_zero_right]
        split_ifs <;> simp [act_zero_right]; ring
      have hid : u * Δ.action (Y l) (Δ.action θ z) =
          u * Δ.action θ (Δ.action (Y l) z) + Δ.action ζ z - Δ.action θ u * Δ.action (Y l) z := by
        simp only [ζ, act_add_left, act_smul_left, hD.2.2]; ring
      have e1 : MemNear q (Δ.stageCoeffRees q xs a (b - ((m + 1 : ℕ) : ℚ) * ι - ιl))
          (u * Δ.action θ (Δ.action (Y l) z)) :=
        memNear_mul_left u (memNear_of_degree_eq (by push_cast; ring)
          (memNear_act_of_hasDegreeAt Δ q (hanti (by linarith)) (hasDegreeAt_of_hasDegree Δ q (hgl θ hθ)) hIH))
      have e2 : MemNear q (Δ.stageCoeffRees q xs a (b - ((m + 1 : ℕ) : ℚ) * ι - ιl)) (Δ.action ζ z) := by
        refine memNear_of_mem (hanti ?_ (hgl ζ hζ _ z (mem_rees_coeffGens_of_mem_words Δ hgb hz)))
        push_cast; linarith
      have e3 : MemNear q (Δ.stageCoeffRees q xs a (b - ((m + 1 : ℕ) : ℚ) * ι - ιl))
          (Δ.action θ u * Δ.action (Y l) z) :=
        memNear_mul_left _ (memNear_mono (hanti (by push_cast; linarith)) hIH)
      exact memNear_of_mul_of_not_mem hu (hid ▸ memNear_sub (memNear_add e1 e2) e3)
  refine hasDegreeAt_rees_of_gens Δ q _ (Y l) hal ?_
  rintro p ⟨g, b, m, hgb, hy, hp2, -⟩
  rw [hp2]
  exact claim g b hgb m p.1 hy

theorem stableAt_cof_of_a_le (q : Ideal M) [hq : q.IsPrime] (hD : Δ.IsLieDatum) (xs : List M)
    (hc : Δ.IsContactSystem q xs) (hA : Δ.NontrivialStableAt q xs (Δ.stageRees q xs))
    (hpos : ∀ k < xs.length, 0 < Δ.stageInvariant q (xs.drop k))
    (hmono : ∀ k l, l ≤ k → k < xs.length → Δ.stageInvariant q (xs.drop k) ≤ Δ.stageInvariant q (xs.drop l))
    {a : WithTop ℚ} (ha : 0 < a) (haj : 0 < xs.length → Δ.stageInvariant q xs ≤ a) :
    ∀ k < xs.length, Δ.StableAt q (Δ.stageCoeffRees q xs a) (Δ.fieldsVanishingOn (xs.drop (k + 1)))
      (recipWithTop (Δ.stageInvariant q (xs.drop k))) := by
  obtain ⟨-, u, hu, Y, -, -, -, hY, -⟩ := hasAdaptedBasis_of_isContactSystem Δ q xs hc
  intro k hk η hη e y hy
  show MemNear q _ _
  have hak : Δ.stageInvariant q (xs.drop k) ≤ a := by
    have := hmono k 0 (Nat.zero_le _) hk
    rw [List.drop_zero] at this
    exact le_trans this (haj (by omega))
  let θ : Fin Δ.rank → M := u • η -
    ∑ l ∈ univ.filter (fun l : Fin xs.length => l.val ≤ k), Δ.action η (xs.get l) • Y l
  have hθ : θ ∈ Δ.fieldsVanishingOn xs := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    simp only [θ, act_sub_left, act_smul_left, act_sum_left, hY, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hik
    · ring
    · rw [hη _ (get_mem_drop_of_le i (by omega))]; ring
  have hid : u * Δ.action η y = Δ.action θ y +
      ∑ l ∈ univ.filter (fun l : Fin xs.length => l.val ≤ k),
        Δ.action η (xs.get l) * Δ.action (Y l) y := by
    simp only [θ, act_sub_left, act_smul_left, act_sum_left]; ring
  have hιk : recipWithTop a ≤ recipWithTop (Δ.stageInvariant q (xs.drop k)) := recipWithTop_anti (hpos k hk) hak
  refine memNear_of_mul_of_not_mem hu (hid ▸ memNear_add (memNear_of_mem ?_) (memNear_sum _ _ fun l hl => memNear_mul_left _ ?_))
  · exact rees_le_rees_of_le _ (by linarith) (hasDegree_rees_coeffGens Δ _ (recipWithTop_nonneg ha.le) hθ e y hy)
  · have hlk : l.val ≤ k := (Finset.mem_filter.mp hl).2
    have hal := hpos l l.isLt
    have h1 := hasDegreeAt_cof_of_dual_to_contacts Δ q hD xs hA hu hY ha l (recipWithTop_nonneg hal.le) e y hy
    have hιl : recipWithTop (Δ.stageInvariant q (xs.drop l)) ≤ recipWithTop (Δ.stageInvariant q (xs.drop k)) :=
      recipWithTop_anti (hpos k hk) (hmono k l hlk hk)
    exact memNear_mono (rees_le_rees_of_le _ (by linarith)) h1

def _root_.Foliation.AllRanks.Resolution.CondIIAndOrderGrowth (q : Ideal M) (xs : List M) : Prop :=
  Δ.NontrivialStableAt q xs (Δ.stageRees q xs) ∧ Max.max (Δ.stageInvariant q xs) 1 ≤ Δ.nextStageInvariant q xs

lemma a_drop_pos_and_antitone_of_condIIAndOrderGrowth (q : Ideal M) (xs : List M) (hg : ∀ n, CondIIAndOrderGrowth Δ q (xs.drop n)) :
    (∀ k < xs.length, 0 < Δ.stageInvariant q (xs.drop k)) ∧
    (∀ k l, l ≤ k → k < xs.length → Δ.stageInvariant q (xs.drop k) ≤ Δ.stageInvariant q (xs.drop l)) := by
  have h1 : ∀ k < xs.length, 1 ≤ Δ.stageInvariant q (xs.drop k) := by
    intro k hk
    rw [a_drop_eq_nextStageInvariant_drop_succ Δ q xs k hk]
    exact le_trans (le_max_right _ _) (hg (k + 1)).2
  have h2 : ∀ k, k + 1 < xs.length → Δ.stageInvariant q (xs.drop (k + 1)) ≤ Δ.stageInvariant q (xs.drop k) := by
    intro k hk
    rw [a_drop_eq_nextStageInvariant_drop_succ Δ q xs k (by omega)]
    exact le_trans (le_max_left _ _) (hg (k + 1)).2
  refine ⟨fun k hk => lt_of_lt_of_le (by norm_num) (h1 k hk), ?_⟩
  intro k l hlk hk
  induction k, hlk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hlk ih => exact le_trans (h2 k hk) (ih (by omega))

theorem nontrivialStableAt_and_stableAt_cof_nextStageInvariant (q : Ideal M) [q.IsPrime] (hD : Δ.IsLieDatum) (xs : List M)
    (hc : Δ.IsContactSystem q xs) (hg : ∀ n, CondIIAndOrderGrowth Δ q (xs.drop n)) :
    Δ.NontrivialStableAt q xs (Δ.stageCoeffRees q xs (Δ.nextStageInvariant q xs)) ∧
      Δ.StableAt q (Δ.stageCoeffRees q xs (Δ.nextStageInvariant q xs)) (Δ.fieldsVanishingOn xs) (recipWithTop (Δ.nextStageInvariant q xs)) := by
  have hgx := hg 0
  rw [List.drop_zero] at hgx
  have haN : 0 < Δ.nextStageInvariant q xs := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hgx.2)
  obtain ⟨hpos, hmono⟩ := a_drop_pos_and_antitone_of_condIIAndOrderGrowth Δ q xs hg
  refine ⟨⟨(filtrationNontrivialAt_cof_iff_le_nextStageInvariant Δ q xs haN).mpr le_rfl, stableAt_cof_of_a_le Δ q hD xs hc hgx.1 hpos hmono haN
    (fun _ => le_trans (le_max_left _ _) hgx.2)⟩, ?_⟩
  intro θ hθ
  exact hasDegreeAt_of_hasDegree Δ q (hasDegree_rees_coeffGens Δ _ (recipWithTop_nonneg haN.le) hθ)

theorem condIIAndOrderGrowth_drop_of_isContactSystem (q : Ideal M) [q.IsPrime] (hD : Δ.IsLieDatum) (hR : Δ.ideal ≤ q) :
    ∀ xs : List M, Δ.IsContactSystem q xs → ∀ n, CondIIAndOrderGrowth Δ q (xs.drop n)
  | [], _ => by
    intro n
    simp only [List.drop_nil]
    refine ⟨⟨fun e he => rees_le_of_forall_gen_mem _ q (by intro p hp; exact hR hp.1) he, fun k hk => by
      simp at hk⟩, ?_⟩
    exact _root_.max_le (one_le_nextStageInvariant_nil Δ q hR) (one_le_nextStageInvariant_nil Δ q hR)
  | x :: xs, hc => by
    have ih := condIIAndOrderGrowth_drop_of_isContactSystem q hD hR xs hc.1
    have hgood : CondIIAndOrderGrowth Δ q (x :: xs) := by
      obtain ⟨hN, hS⟩ := nontrivialStableAt_and_stableAt_cof_nextStageInvariant Δ q hD xs hc.1 ih
      have hA : Δ.NontrivialStableAt q (x :: xs) (Δ.stageRees q (x :: xs)) := by
        refine ⟨hN.1, fun k hk => ?_⟩
        cases k with
        | zero => exact hS
        | succ k => exact hN.2 k (by simpa using hk)
      have hxs := ih 0
      rw [List.drop_zero] at hxs
      have h1 : 1 ≤ Δ.stageInvariant q (x :: xs) := le_trans (le_max_right _ _) hxs.2
      have h2 := a_le_nextStageInvariant_of_nontrivialStableAt Δ q (x :: xs) hA (by simp) (lt_of_lt_of_le (by norm_num) h1)
      exact ⟨hA, _root_.max_le h2 (le_trans h1 h2)⟩
    intro n
    cases n with
    | zero => simpa using hgood
    | succ n => simpa using ih n

end

end Foliation.AllRanks.Resolution.ContactStages
