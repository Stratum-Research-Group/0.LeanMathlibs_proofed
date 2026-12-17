import Foliation.AllRanks.Resolution.ReesFamiliesAndDerivationDegree

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.StageStability

open Resolution

variable {M : Type*} [CommRing M]

def saturation (q : Ideal M) (hq : q.IsPrime) (I : Ideal M) : Ideal M where
  carrier := {z | ∃ u ∉ q, u * z ∈ I}
  add_mem' := by
    rintro a b ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
    refine ⟨u * v, fun h => (hq.mem_or_mem h).elim hu hv, ?_⟩
    have : u * v * (a + b) = v * (u * a) + u * (v * b) := by ring
    rw [this]; exact add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)
  zero_mem' := ⟨1, fun h => hq.1 ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  smul_mem' := by
    rintro c z ⟨u, hu, hz⟩
    refine ⟨u, hu, ?_⟩
    have : u * (c • z) = c * (u * z) := by rw [smul_eq_mul]; ring
    rw [this]; exact I.mul_mem_left _ hz

section sat

variable {q : Ideal M} (hq : q.IsPrime)

lemma mem_saturation {I : Ideal M} {z : M} : z ∈ saturation q hq I ↔ ∃ u ∉ q, u * z ∈ I := Iff.rfl

lemma one_not_mem_of_isPrime (hq : q.IsPrime) : (1 : M) ∉ q := fun h => hq.1 ((Ideal.eq_top_iff_one _).mpr h)

lemma le_saturation (I : Ideal M) : I ≤ saturation q hq I := fun z hz => ⟨1, one_not_mem_of_isPrime hq, by simpa using hz⟩

lemma saturation_mono {I J : Ideal M} (h : I ≤ J) : saturation q hq I ≤ saturation q hq J :=
  fun _ ⟨u, hu, hz⟩ => ⟨u, hu, h hz⟩

lemma mem_saturation_of_mul {I : Ideal M} {u z : M} (hu : u ∉ q) (h : u * z ∈ saturation q hq I) :
    z ∈ saturation q hq I := by
  obtain ⟨v, hv, hvz⟩ := h
  exact ⟨v * u, fun h => (hq.mem_or_mem h).elim hv hu, by rw [mul_assoc]; exact hvz⟩

lemma act_mem_saturation (Δ : DerivationDatum M) (C : ℚ → Ideal M) (hC : Antitone C) (θ : Fin Δ.rank → M) (d : ℚ)
    (hd : 0 ≤ d) (hθ : Δ.HasDegree C θ d) (e : ℚ) (z : M) (hz : z ∈ saturation q hq (C e)) :
    Δ.action θ z ∈ saturation q hq (C (e - d)) := by
  obtain ⟨u, hu, huz⟩ := hz
  refine ⟨u * u, fun h => (hq.mem_or_mem h).elim hu hu, ?_⟩
  have key : u * u * Δ.action θ z = u * Δ.action θ (u * z) - Δ.action θ u * (u * z) := by
    rw [act_mul]; ring
  rw [key]
  exact sub_mem (Ideal.mul_mem_left _ _ (hθ e _ huz))
    (Ideal.mul_mem_left _ _ (hC (by linarith) huz))

end sat

lemma get_mem_drop_succ (xs : List M) (t s : Fin xs.length) (h : t < s) :
    xs.get s ∈ xs.drop (t.1 + 1) := by
  rw [List.mem_iff_getElem]
  refine ⟨s.1 - (t.1 + 1), by simp; omega, ?_⟩
  rw [List.getElem_drop, List.get_eq_getElem]
  congr 1
  have : t.1 < s.1 := h
  omega

lemma exists_get_of_mem_drop_succ (xs : List M) (t : ℕ) (x : M) (hx : x ∈ xs.drop (t + 1)) :
    ∃ s : Fin xs.length, t < s.1 ∧ xs.get s = x := by
  rw [List.mem_iff_getElem] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  simp only [List.length_drop] at hj
  refine ⟨⟨t + 1 + j, by omega⟩, by show t < t + 1 + j; omega, ?_⟩
  rw [List.getElem_drop, List.get_eq_getElem]

lemma drop_eq_drop_drop_sub (xs : List M) {l k : ℕ} (h : l ≤ k) : xs.drop k = (xs.drop l).drop (k - l) := by
  rw [List.drop_drop]; congr 1; omega

section stages

variable (Δ : DerivationDatum M) (q : Ideal M)

lemma exists_isLeast_orderRatios_of_nextInvariant_ne_top (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (h : Δ.nextInvariant G S q ≠ ⊤) :
    ∃ ρ, IsLeast (Δ.orderRatios G S q) ρ ∧ Δ.nextInvariant G S q = ρ := by
  unfold DerivationDatum.nextInvariant at h ⊢
  split_ifs at h ⊢ with h'
  · exact ⟨_, Classical.choose_spec h', rfl⟩
  · exact absurd rfl h

lemma orderRatios_pos_of_gens_mem_prime (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (hS : PositiveDegreeGens S)
    (hq : ∀ p ∈ S, p.1 ∈ q) : ∀ ρ ∈ Δ.orderRatios G S q, 0 < ρ := by
  rintro ρ ⟨g, b, m, hgb, ⟨y, hy, hyq⟩, rfl⟩
  have hb := hS _ hgb
  cases m with
  | zero =>
    have : y = g := hy
    exact absurd (this ▸ hq _ hgb) hyq
  | succ m => positivity

lemma mem_words_add_of_mem_words {G G' : Set (Fin Δ.rank → M)} (hG : G' ⊆ G) {g z : M} {m' : ℕ}
    (hz : z ∈ Δ.iteratedActions G g m') : ∀ m : ℕ, ∀ y ∈ Δ.iteratedActions G' z m, y ∈ Δ.iteratedActions G g (m' + m)
  | 0, y, hy => by
    have : y = z := hy
    rw [this]; exact hz
  | m + 1, _, ⟨θ, hθ, y0, hy0, rfl⟩ => ⟨θ, hG hθ, y0, mem_words_add_of_mem_words hG hz m y0 hy0, rfl⟩

lemma g_cons_subset (x : M) (xs : List M) : Δ.fieldsVanishingOn (x :: xs) ⊆ Δ.fieldsVanishingOn xs :=
  fun _ hη y hy => hη y (List.mem_cons_of_mem _ hy)

variable {Δ q}

lemma isContactSystem_cons {x : M} {xs : List M} (hc : Δ.IsContactSystem q (x :: xs)) :
    Δ.IsContactSystem q xs ∧ Δ.nextStageInvariant q xs ≠ ⊤ ∧ x ∈ Δ.stageCoeffRees q xs (Δ.nextStageInvariant q xs) (recipWithTop (Δ.nextStageInvariant q xs)) ∧
      ∃ θ ∈ Δ.fieldsVanishingOn xs, Δ.action θ x ∉ q := hc

lemma gens_mem_and_a_le_orderRatios (hR : Δ.ideal ≤ q) : ∀ xs : List M, Δ.IsContactSystem q xs →
    (∀ p ∈ Δ.stageGens q xs, p.1 ∈ q) ∧
    ∀ ρ ∈ Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q, Δ.stageInvariant q xs ≤ (ρ : WithTop ℚ)
  | [], _ => by
    have hg : ∀ p ∈ Δ.stageGens q [], p.1 ∈ q := fun p hp => hR hp.1
    refine ⟨hg, ?_⟩
    rintro ρ ⟨g, b, m, hgb, ⟨y, hy, hyq⟩, rfl⟩
    have hb : b = 1 := hgb.2
    cases m with
    | zero =>
      have : y = g := hy
      exact absurd (this ▸ hg _ hgb) hyq
    | succ m =>
      show ((1 : ℚ) : WithTop ℚ) ≤ _
      rw [WithTop.coe_le_coe, hb]
      push_cast
      have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      rw [div_one]; linarith
  | x :: xs, hc => by
    obtain ⟨hc', hne, _, _⟩ := isContactSystem_cons hc
    obtain ⟨hg', hr'⟩ := gens_mem_and_a_le_orderRatios hR xs hc'
    obtain ⟨ρ0, hleast, heq⟩ := exists_isLeast_orderRatios_of_nextInvariant_ne_top Δ q _ _ hne
    have hρ0 : 0 < ρ0 := orderRatios_pos_of_gens_mem_prime Δ q _ _ (positiveDegreeGens_s Δ q xs) hg' ρ0 hleast.1
    have hrec : recipWithTop (Δ.nextInvariant (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q) = 1 / ρ0 := by rw [heq, recipWithTop_coe]
    have hS : Δ.stageGens q (x :: xs) = Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (1 / ρ0) := by
      show Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextInvariant (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q)) = _
      rw [hrec]
    have ha : Δ.stageInvariant q (x :: xs) = ρ0 := heq
    rw [hS, ha]
    constructor
    · rintro p ⟨g, b, m, hgb, hz, hp2, hpos⟩
      by_contra hzq
      have hb := positiveDegreeGens_s Δ q xs _ hgb
      have hmem : (m : ℚ) / b ∈ Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q := ⟨g, b, m, hgb, ⟨p.1, hz, hzq⟩, rfl⟩
      have h1 := hleast.2 hmem
      rw [le_div_iff₀ hb] at h1
      have h2 : (m : ℚ) * (1 / ρ0) = m / ρ0 := by ring
      have h3 : b ≤ m / ρ0 := by rw [le_div_iff₀ hρ0]; linarith
      linarith
    · rintro ρ ⟨z', b', m, ⟨g, b, m', hgb, hz', hb', hpos⟩, ⟨y, hy, hyq⟩, rfl⟩
      simp only at hb' hpos hz'
      have hb := positiveDegreeGens_s Δ q xs _ hgb
      have hy' := mem_words_add_of_mem_words Δ (g_cons_subset Δ x xs) hz' m y hy
      have hmem : ((m' + m : ℕ) : ℚ) / b ∈ Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q :=
        ⟨g, b, m' + m, hgb, ⟨y, hy', hyq⟩, rfl⟩
      have h1 := hleast.2 hmem
      rw [le_div_iff₀ hb] at h1
      push_cast at h1
      rw [WithTop.coe_le_coe]
      have hb'pos : 0 < b' := hpos
      rw [le_div_iff₀ hb'pos, hb']
      have h4 : ρ0 * (m' * (1 / ρ0)) = m' := by field_simp
      nlinarith

lemma a_le_nextStageInvariant (hR : Δ.ideal ≤ q) {xs : List M} (hc : Δ.IsContactSystem q xs) : Δ.stageInvariant q xs ≤ Δ.nextStageInvariant q xs := by
  by_cases h : Δ.nextStageInvariant q xs = ⊤
  · rw [h]; exact le_top
  · obtain ⟨ρ, hl, heq⟩ := exists_isLeast_orderRatios_of_nextInvariant_ne_top Δ q _ _ h
    show Δ.stageInvariant q xs ≤ Δ.nextInvariant (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q
    rw [heq]
    exact (gens_mem_and_a_le_orderRatios hR xs hc).2 ρ hl.1

lemma one_le_a (hR : Δ.ideal ≤ q) : ∀ xs : List M, Δ.IsContactSystem q xs → 1 ≤ Δ.stageInvariant q xs
  | [], _ => le_rfl
  | x :: xs, hc => by
    have hc' := (isContactSystem_cons hc).1
    exact le_trans (one_le_a hR xs hc') (a_le_nextStageInvariant hR hc')

lemma a_pos (hR : Δ.ideal ≤ q) {xs : List M} (hc : Δ.IsContactSystem q xs) : 0 < Δ.stageInvariant q xs :=
  lt_of_lt_of_le (by exact_mod_cast one_pos) (one_le_a hR xs hc)

lemma isContactSystem_drop : ∀ xs : List M, Δ.IsContactSystem q xs → ∀ n, Δ.IsContactSystem q (xs.drop n)
  | [], _, n => by simp; trivial
  | x :: xs, hc, 0 => hc
  | x :: xs, hc, n + 1 => isContactSystem_drop xs (isContactSystem_cons hc).1 n

lemma a_drop_le (hR : Δ.ideal ≤ q) : ∀ xs : List M, Δ.IsContactSystem q xs → ∀ n, Δ.stageInvariant q (xs.drop n) ≤ Δ.stageInvariant q xs
  | [], _, n => by simp
  | x :: xs, hc, 0 => le_rfl
  | x :: xs, hc, n + 1 => by
    have hc' := (isContactSystem_cons hc).1
    exact le_trans (a_drop_le hR xs hc' n) (a_le_nextStageInvariant hR hc')

lemma a_drop_antitone (hR : Δ.ideal ≤ q) {xs : List M} (hc : Δ.IsContactSystem q xs) {l k : ℕ} (h : l ≤ k) :
    Δ.stageInvariant q (xs.drop k) ≤ Δ.stageInvariant q (xs.drop l) := by
  rw [drop_eq_drop_drop_sub xs h]
  exact a_drop_le hR _ (isContactSystem_drop xs hc l) _

lemma exists_g_act_not_mem_of_isContactSystem : ∀ xs : List M, Δ.IsContactSystem q xs → ∀ t (ht : t < xs.length),
    ∃ θ ∈ Δ.fieldsVanishingOn (xs.drop (t + 1)), Δ.action θ xs[t] ∉ q
  | [], _, t, ht => absurd ht (by simp)
  | x :: xs, hc, 0, _ => by
    obtain ⟨_, _, _, θ, hθ, hθx⟩ := isContactSystem_cons hc
    exact ⟨θ, hθ, hθx⟩
  | x :: xs, hc, t + 1, ht => by
    have := exists_g_act_not_mem_of_isContactSystem xs (isContactSystem_cons hc).1 t (by simpa using ht)
    simpa using this

lemma exists_dual_derivations_of_isContactSystem (hq : q.IsPrime) {xs : List M} (hc : Δ.IsContactSystem q xs) :
    ∃ u ∉ q, ∃ Y : Fin xs.length → Fin Δ.rank → M,
      ∀ l i, Δ.action (Y l) (xs.get i) = if l = i then u else 0 := by
  have h := fun t : Fin xs.length => exists_g_act_not_mem_of_isContactSystem xs hc t.1 t.2
  choose θ hθG hθu using h
  let A : Matrix (Fin xs.length) (Fin xs.length) M := fun t s => Δ.action (θ t) (xs.get s)
  have hA : A.IsLowerTriangular := by
    intro t s hts
    have hts' : t < s := by simpa using hts
    exact hθG t _ (get_mem_drop_succ xs t s hts')
  have hdet : A.det ∉ q := by
    rw [Matrix.det_of_isLowerTriangular A hA]
    haveI := hq
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨t, _, ht⟩
    exact hθu t (by simpa [A] using ht)
  refine ⟨A.det, hdet, fun l => ∑ t, A.adjugate l t • θ t, fun l i => ?_⟩
  rw [act_sum_vec]
  simp only [act_smul_vec]
  have : ∑ t, A.adjugate l t * Δ.action (θ t) (xs.get i) = (A.adjugate * A) l i := by
    rw [Matrix.mul_apply]
  rw [this, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end stages

end Foliation.AllRanks.Resolution.StageStability

end
