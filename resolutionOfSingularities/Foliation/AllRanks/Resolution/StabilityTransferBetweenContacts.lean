import Foliation.AllRanks.Resolution.GradedMatrixStep

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ContactIndependence

open Resolution

section lists
variable {M : Type*} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M)

lemma recipWithTop_coe (r : ℚ) : recipWithTop (r : WithTop ℚ) = 1 / r := rfl

lemma recipWithTop_nonneg : ∀ a : WithTop ℚ, 0 ≤ a → 0 ≤ recipWithTop a
  | ⊤, _ => le_rfl
  | (r : ℚ), h => by
    rw [recipWithTop_coe]; have : (0 : ℚ) ≤ r := by exact_mod_cast h
    positivity

lemma isContactSystem_drop : ∀ (k : ℕ) (xs : List M), Δ.IsContactSystem q xs → Δ.IsContactSystem q (xs.drop k)
  | 0, xs, h => by simpa using h
  | k + 1, [], _ => by simp [DerivationDatum.IsContactSystem]
  | k + 1, _ :: xs, h => by simpa using isContactSystem_drop k xs h.1

lemma positiveDegreeGens_s : ∀ xs : List M, PositiveDegreeGens (Δ.stageGens q xs)
  | [] => by
    intro p hp
    have h2 : p.2 = 1 := hp.2
    rw [h2]; norm_num
  | _ :: _ => by
    intro p hp
    obtain ⟨_g, _b, _m, _, _, _, h⟩ := hp
    exact h

lemma rees_le_rees_coeffGens {S : Set (M × ℚ)} (hS : PositiveDegreeGens S) (G : Set (Fin Δ.rank → M)) (ι : ℚ) (e : ℚ) :
    reesOfGens S e ≤ reesOfGens (Δ.coeffGens G S ι) e := by
  apply rees_le_of_gens_mem (isReesFiltration_rees _)
  intro p hp
  apply mem_rees_of_mem
  exact ⟨p.1, p.2, 0, hp, Set.mem_singleton _, by simp, hS p hp⟩

lemma c_le_c_cons (x : M) (xs : List M) (e : ℚ) : Δ.stageRees q xs e ≤ Δ.stageRees q (x :: xs) e :=
  rees_le_rees_coeffGens Δ (positiveDegreeGens_s Δ q xs) _ _ e

lemma c_drop_le : ∀ (k : ℕ) (xs : List M) (e : ℚ), Δ.stageRees q (xs.drop k) e ≤ Δ.stageRees q xs e
  | 0, xs, e => by simp
  | k + 1, [], e => by simp
  | k + 1, x :: xs, e => by simpa using (c_drop_le k xs e).trans (c_le_c_cons Δ q x xs e)

lemma c_le_cof (xs : List M) (a : WithTop ℚ) (e : ℚ) : Δ.stageRees q xs e ≤ Δ.stageCoeffRees q xs a e :=
  rees_le_rees_coeffGens Δ (positiveDegreeGens_s Δ q xs) _ _ e

lemma c_cons_eq_cof (x : M) (xs : List M) : Δ.stageRees q (x :: xs) = Δ.stageCoeffRees q xs (Δ.nextStageInvariant q xs) := rfl

lemma a_cons_eq_nextStageInvariant (x : M) (xs : List M) : Δ.stageInvariant q (x :: xs) = Δ.nextStageInvariant q xs := rfl

lemma mem_g_drop {xs : List M} (k : ℕ) {η : Fin Δ.rank → M} (h : η ∈ Δ.fieldsVanishingOn xs) : η ∈ Δ.fieldsVanishingOn (xs.drop k) :=
  fun y hy => h y (List.mem_of_mem_drop hy)

lemma getElem_mem_drop_of_le {L : List M} {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    L[j] ∈ L.drop i := by
  have h : (L.drop i)[j - i]'(by simp; omega) = L[j] := by
    simp only [List.getElem_drop]; congr 1; omega
  rw [← h]; exact List.getElem_mem _

lemma isContactSystem_getElem {L : List M} (h : Δ.IsContactSystem q L) {i : ℕ} (hi : i < L.length) :
    Δ.nextStageInvariant q (L.drop (i+1)) ≠ ⊤ ∧ L[i] ∈ Δ.stageRees q (L.drop i) (recipWithTop (Δ.stageInvariant q (L.drop i))) ∧
    ∃ θ ∈ Δ.fieldsVanishingOn (L.drop (i+1)), Δ.action θ L[i] ∉ q := by
  have hd := isContactSystem_drop Δ q i L h
  rw [List.drop_eq_getElem_cons hi] at hd ⊢
  exact ⟨hd.2.1, hd.2.2.1, hd.2.2.2⟩

end lists

def NonTrivStagesAndOrderGrowth : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.IsLieDatum → q.IsPrime → Δ.ideal ≤ q →
    ∀ xs, Δ.IsContactSystem q xs →
      (∀ a : WithTop ℚ, 0 < a → (FiltrationNontrivialAt q (Δ.stageCoeffRees q xs a) ↔ a ≤ Δ.nextStageInvariant q xs)) ∧
      max (Δ.stageInvariant q xs) 1 ≤ Δ.nextStageInvariant q xs

lemma nonTrivStagesAndOrderGrowth_of_nextOrderAndContactExist (h : NextOrderAndContactExist'.{u}) : NonTrivStagesAndOrderGrowth.{u} := by
  intro M _ Δ q hD hq hR xs hxs
  exact ⟨(h Δ q hD hq hR xs hxs).2.2.1, (h Δ q hD hq hR xs hxs).2.2.2.1⟩

section main
variable {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M) [hq : q.IsPrime]

lemma exists_rat_one_le_eq_a (h1b : NonTrivStagesAndOrderGrowth.{u}) (hD : Δ.IsLieDatum) (hR : Δ.ideal ≤ q) {xs : List M}
    (h : Δ.IsContactSystem q xs) : ∃ r : ℚ, 1 ≤ r ∧ Δ.stageInvariant q xs = r := by
  cases xs with
  | nil => exact ⟨1, le_rfl, by simp [DerivationDatum.stageInvariant]⟩
  | cons x ys =>
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h.2.1
    refine ⟨r, ?_, hr.symm⟩
    have h4 := (h1b Δ q hD hq hR ys h.1).2
    rw [← hr] at h4
    exact_mod_cast (le_max_right _ _).trans h4

lemma a_drop_le (h1b : NonTrivStagesAndOrderGrowth.{u}) (hD : Δ.IsLieDatum) (hR : Δ.ideal ≤ q) {xs : List M}
    (h : Δ.IsContactSystem q xs) (k : ℕ) : Δ.stageInvariant q (xs.drop k) ≤ Δ.stageInvariant q xs := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ?_ ih
    by_cases hk : k < xs.length
    · rw [List.drop_eq_getElem_cons hk, a_cons_eq_nextStageInvariant]
      have hc := isContactSystem_drop Δ q (k+1) xs h
      exact (le_max_left _ _).trans (h1b Δ q hD hq hR _ hc).2
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

lemma recipWithTop_le_recipWithTop_of_le {r s : ℚ} (hs : 1 ≤ s) (h : (s : WithTop ℚ) ≤ r) :
    recipWithTop (r : WithTop ℚ) ≤ recipWithTop (s : WithTop ℚ) := by
  rw [recipWithTop_coe, recipWithTop_coe]
  exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast h)

theorem hasDegree_of_stable_under_other_contacts (h1b : NonTrivStagesAndOrderGrowth.{u}) (hD : Δ.IsLieDatum) (hR : Δ.ideal ≤ q) {K : ℚ → Ideal M}
    (hK : IsReesFiltration K) (hsat : ∀ e (u y : M), u ∉ q → u * y ∈ K e → y ∈ K e) :
    ∀ (n : ℕ) (xs xs' : List M), Δ.IsContactSystem q xs → Δ.IsContactSystem q xs' → xs.length = n →
    xs'.length = n → (∀ k, Δ.stageInvariant q (xs.drop k) = Δ.stageInvariant q (xs'.drop k)) →
    (∀ i (hi : i < xs'.length), xs'[i] ∈ K (recipWithTop (Δ.stageInvariant q (xs.drop i)))) →
    (∀ i, i < xs.length → ∀ θ ∈ Δ.fieldsVanishingOn (xs.drop (i+1)), Δ.HasDegree K θ (recipWithTop (Δ.stageInvariant q (xs.drop i)))) →
    ∀ β : ℚ, β ≤ recipWithTop (Δ.stageInvariant q xs) → (∀ θ ∈ Δ.fieldsVanishingOn xs, Δ.HasDegree K θ β) →
    ∀ η ∈ Δ.fieldsVanishingOn xs', Δ.HasDegree K η β := by
  intro n
  induction n with
  | zero =>
    intro xs xs' _ _ hl _ _ _ _ β _ hG η _
    have : xs = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    exact hG η (fun y hy => by simp at hy)
  | succ n ih =>
    intro xs xs' hc hc' hl hl' hA hx' hθ β hβ hG
    by_cases hnt : FiltrationNontrivialAt q K
    swap
    · intro η _; exact hasDegree_of_not_filtrationNontrivialAt Δ q hK hsat hnt η β
    obtain ⟨r0, hr0, ha0⟩ := exists_rat_one_le_eq_a Δ q h1b hD hR hc
    rcases hβ.lt_or_eq with hlt | heq
    · have hw : ∀ i : Fin (n+1), ∃ θ ∈ Δ.fieldsVanishingOn (xs.drop (i.1+1)),
          Δ.action θ (xs[i.1]'(by omega)) ∉ q :=
        fun i => (isContactSystem_getElem Δ q hc (by omega)).2.2
      have hw' : ∀ i : Fin (n+1), ∃ θ ∈ Δ.fieldsVanishingOn (xs'.drop (i.1+1)),
          Δ.action θ (xs'[i.1]'(by omega)) ∉ q :=
        fun i => (isContactSystem_getElem Δ q hc' (by omega)).2.2
      choose θ hθG hθq using hw
      choose θ' hθG' hθq' using hw'
      intro η hη
      refine hasDegree_of_annihilates_triangular_contacts Δ q hK hsat hnt (fun i : Fin (n+1) => recipWithTop (Δ.stageInvariant q (xs.drop i.1))) β
        (fun i => xs[i.1]'(by omega)) (fun i => xs'[i.1]'(by omega)) θ θ' ?_ hθq ?_ hθq' ?_ ?_ ?_
        ?_ η ?_
      · intro i i' hii'
        exact hθG i _ (getElem_mem_drop_of_le (by omega) _)
      · intro i i' hii'
        exact hθG' i _ (getElem_mem_drop_of_le (by omega) _)
      · intro i; exact hθ i.1 (by omega) (θ i) (hθG i)
      · intro i; exact hx' i.1 (by omega)
      · intro i
        obtain ⟨ri, hri, hai⟩ := exists_rat_one_le_eq_a Δ q h1b hD hR (isContactSystem_drop Δ q i.1 xs hc)
        have hle := a_drop_le Δ q h1b hD hR hc i.1
        rw [hai, ha0] at hle
        rw [ha0] at hlt
        show β < recipWithTop (Δ.stageInvariant q (xs.drop i.1))
        rw [hai]
        exact lt_of_lt_of_le hlt (recipWithTop_le_recipWithTop_of_le hri hle)
      · intro ζ hζ
        apply hG ζ
        intro y hy
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
        exact hζ ⟨k, by omega⟩
      · intro i; exact hη _ (List.getElem_mem _)
    · obtain _ | ⟨x, ys⟩ := xs
      · simp at hl
      obtain _ | ⟨x', ys'⟩ := xs'
      · simp at hl'
      intro η hη
      have hys : ys.length = n := by simpa using hl
      have hys' : ys'.length = n := by simpa using hl'
      refine ih ys ys' hc.1 hc'.1 hys hys' (fun k => by simpa using hA (k+1)) ?_ ?_ β ?_ ?_ η
        (by simpa using mem_g_drop Δ 1 hη)
      · intro i hi
        have h1 := hx' (i+1) (by simp; omega)
        simp only [List.drop_succ_cons] at h1
        rwa [List.getElem_cons_succ] at h1
      · intro i hi θ₀ hθ₀
        have := hθ (i+1) (by simp; omega) θ₀ (by simpa using hθ₀)
        simpa using this
      · obtain ⟨r1, hr1, ha1⟩ := exists_rat_one_le_eq_a Δ q h1b hD hR hc.1
        have hle := a_drop_le Δ q h1b hD hR hc 1
        simp only [List.drop_succ_cons, List.drop_zero] at hle
        rw [heq, ha0, ha1]
        rw [ha0, ha1] at hle
        exact recipWithTop_le_recipWithTop_of_le hr1 hle
      · intro θ₀ hθ₀
        rw [heq]
        have := hθ 0 (by simp) θ₀ (by simpa using hθ₀)
        simpa using this

end main

end Foliation.AllRanks.Resolution.ContactIndependence
