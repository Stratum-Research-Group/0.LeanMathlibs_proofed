import Foliation.AllRanks.Resolution.InvariantChartStatementsAnyUniverse

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ContactIndependence

open Resolution

variable {M : Type*} [CommRing M]

section act
variable (Δ : DerivationDatum M)

lemma act_add (η : Fin Δ.rank → M) (f g : M) : Δ.action η (f + g) = Δ.action η f + Δ.action η g := by
  simp only [DerivationDatum.action, map_add, mul_add, Finset.sum_add_distrib]

lemma act_sub (η : Fin Δ.rank → M) (f g : M) : Δ.action η (f - g) = Δ.action η f - Δ.action η g := by
  simp only [DerivationDatum.action, map_sub, mul_sub, Finset.sum_sub_distrib]

lemma act_mul (η : Fin Δ.rank → M) (f g : M) :
    Δ.action η (f * g) = f * Δ.action η g + g * Δ.action η f := by
  simp only [DerivationDatum.action, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_); ring

lemma act_one (η : Fin Δ.rank → M) : Δ.action η 1 = 0 := by
  simp [DerivationDatum.action]

lemma act_add_vec (η ζ : Fin Δ.rank → M) (f : M) : Δ.action (η + ζ) f = Δ.action η f + Δ.action ζ f := by
  simp only [DerivationDatum.action, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma act_sub_vec (η ζ : Fin Δ.rank → M) (f : M) : Δ.action (η - ζ) f = Δ.action η f - Δ.action ζ f := by
  simp only [DerivationDatum.action, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma act_smul_vec (c : M) (η : Fin Δ.rank → M) (f : M) : Δ.action (c • η) f = c * Δ.action η f := by
  simp only [DerivationDatum.action, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma act_sum_vec {ι : Type*} (s : Finset ι) (η : ι → Fin Δ.rank → M) (f : M) :
    Δ.action (∑ k ∈ s, η k) f = ∑ k ∈ s, Δ.action (η k) f := by
  simp only [DerivationDatum.action, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

end act

section sat
variable (q : Ideal M) [hq : q.IsPrime]

def saturation (I : Ideal M) : Ideal M where
  carrier := {y | ∃ u ∉ q, u * y ∈ I}
  zero_mem' := ⟨1, (Ideal.ne_top_iff_one q).mp hq.ne_top, by simp⟩
  add_mem' := by
    rintro a b ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
    refine ⟨u * v, fun h => (hq.mem_or_mem h).elim hu hv, ?_⟩
    have e : u * v * (a + b) = v * (u * a) + u * (v * b) := by ring
    rw [e]; exact I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)
  smul_mem' := by
    rintro c a ⟨u, hu, ha⟩
    refine ⟨u, hu, ?_⟩
    rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left _ ha

lemma mem_saturation {I : Ideal M} {y : M} : y ∈ saturation q I ↔ ∃ u ∉ q, u * y ∈ I := Iff.rfl

lemma one_not_mem_of_isPrime : (1 : M) ∉ q := (Ideal.ne_top_iff_one q).mp hq.ne_top

lemma mul_not_mem_of_isPrime {u v : M} (hu : u ∉ q) (hv : v ∉ q) : u * v ∉ q :=
  fun h => (hq.mem_or_mem h).elim hu hv

lemma le_saturation (I : Ideal M) : I ≤ saturation q I := fun y hy => ⟨1, one_not_mem_of_isPrime q, by simpa using hy⟩

lemma saturation_mono {I J : Ideal M} (h : I ≤ J) : saturation q I ≤ saturation q J :=
  fun _ ⟨u, hu, hy⟩ => ⟨u, hu, h hy⟩

lemma mem_saturation_of_mul {I : Ideal M} {u y : M} (hu : u ∉ q) (h : u * y ∈ saturation q I) : y ∈ saturation q I := by
  obtain ⟨v, hv, hy⟩ := h
  exact ⟨v * u, mul_not_mem_of_isPrime q hv hu, by rw [mul_assoc]; exact hy⟩

lemma saturation_mul_le (I J : Ideal M) : saturation q I * saturation q J ≤ saturation q (I * J) := by
  rw [Ideal.mul_le]
  rintro a ⟨u, hu, ha⟩ b ⟨v, hv, hb⟩
  refine ⟨u * v, mul_not_mem_of_isPrime q hu hv, ?_⟩
  have e : u * v * (a * b) = (u * a) * (v * b) := by ring
  rw [e]; exact Ideal.mul_mem_mul ha hb

lemma saturation_le_of_le {I : Ideal M} (h : I ≤ q) : saturation q I ≤ q := by
  rintro y ⟨u, hu, hy⟩
  exact (hq.mem_or_mem (h hy)).resolve_left hu

def saturationFamily (C : ℚ → Ideal M) : ℚ → Ideal M := fun e => saturation q (C e)

lemma isReesFiltration_saturationFamily {C : ℚ → Ideal M} (hC : IsReesFiltration C) : IsReesFiltration (saturationFamily q C) := by
  refine ⟨fun e he => ?_, fun e f hef => saturation_mono q (hC.2.1 hef), fun e f => ?_⟩
  · show saturation q (C e) = ⊤
    rw [hC.1 e he]; exact eq_top_iff.mpr (le_saturation q ⊤)
  · exact (saturation_mul_le q _ _).trans (saturation_mono q (hC.2.2 e f))

lemma mem_saturationFamily_of_mul (C : ℚ → Ideal M) {e : ℚ} {u y : M} (hu : u ∉ q) (h : u * y ∈ saturationFamily q C e) :
    y ∈ saturationFamily q C e := mem_saturation_of_mul q hu h

lemma le_saturationFamily (C : ℚ → Ideal M) (e : ℚ) : C e ≤ saturationFamily q C e := le_saturation q _

lemma filtrationLeAt_iff_saturationFamily_le {C C' : ℚ → Ideal M} : FiltrationLeAt q C C' ↔ ∀ e, saturationFamily q C e ≤ saturationFamily q C' e := by
  constructor
  · intro h e y ⟨u, hu, hy⟩
    obtain ⟨v, hv, hv'⟩ := h e _ hy
    exact ⟨v * u, mul_not_mem_of_isPrime q hv hu, by rw [mul_assoc]; exact hv'⟩
  · intro h e y hy
    exact h e (le_saturation q _ hy)

lemma filtrationEqAt_iff_saturationFamily_eq {C C' : ℚ → Ideal M} : FiltrationEqAt q C C' ↔ saturationFamily q C = saturationFamily q C' := by
  rw [FiltrationEqAt, filtrationLeAt_iff_saturationFamily_le, filtrationLeAt_iff_saturationFamily_le]; constructor
  · rintro ⟨h1, h2⟩; funext e; exact le_antisymm (h1 e) (h2 e)
  · intro h; exact ⟨fun e => by rw [h], fun e => by rw [h]⟩

lemma filtrationNontrivialAt_saturationFamily_iff {C : ℚ → Ideal M} : FiltrationNontrivialAt q (saturationFamily q C) ↔ FiltrationNontrivialAt q C :=
  ⟨fun h e he => (le_saturation q _).trans (h e he), fun h e he => saturation_le_of_le q (h e he)⟩

lemma hasDegree_saturationFamily_of_hasDegreeAt (Δ : DerivationDatum M) {C : ℚ → Ideal M} (hC : Antitone C) {η : Fin Δ.rank → M}
    {d : ℚ} (hd : 0 ≤ d) (h : Δ.HasDegreeAt q C η d) : Δ.HasDegree (saturationFamily q C) η d := by
  rintro e y ⟨u, hu, hy⟩
  obtain ⟨v, hv, hv'⟩ := h e _ hy
  have h1 : Δ.action η (u * y) ∈ saturationFamily q C (e - d) := ⟨v, hv, hv'⟩
  have h2 : y * Δ.action η u ∈ saturationFamily q C (e - d) :=
    Ideal.mul_mem_right _ _ (saturation_mono q (hC (by linarith)) ⟨u, hu, hy⟩)
  rw [act_mul] at h1
  have h3 := Ideal.sub_mem _ h1 h2
  have h4 : u * Δ.action η y ∈ saturationFamily q C (e - d) := by simpa using h3
  exact mem_saturation_of_mul q hu h4

lemma hasDegreeAt_of_hasDegree_saturationFamily (Δ : DerivationDatum M) {C : ℚ → Ideal M} {η : Fin Δ.rank → M} {d : ℚ}
    (h : Δ.HasDegree (saturationFamily q C) η d) : Δ.HasDegreeAt q C η d :=
  fun e y hy => h e y (le_saturation q _ hy)

lemma hasDegree_saturationFamily_of_hasDegree (Δ : DerivationDatum M) {C : ℚ → Ideal M} (hC : Antitone C) {η : Fin Δ.rank → M}
    {d : ℚ} (hd : 0 ≤ d) (h : Δ.HasDegree C η d) : Δ.HasDegree (saturationFamily q C) η d :=
  hasDegree_saturationFamily_of_hasDegreeAt q Δ hC hd (fun e y hy => ⟨1, one_not_mem_of_isPrime q, by simpa using h e y hy⟩)

end sat

section rees

lemma isReesFiltration_rees (S : Set (M × ℚ)) : IsReesFiltration (reesOfGens S) := by
  refine ⟨fun e he => ?_, fun e f hef => ?_, fun e f => ?_⟩
  · rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨[], by simp, by simpa using he, by simp⟩
  · apply Ideal.span_mono
    rintro y ⟨l, hl, hs, rfl⟩
    exact ⟨l, hl, hef.trans hs, rfl⟩
  · unfold reesOfGens
    rw [Ideal.span_mul_span']
    apply Ideal.span_mono
    rintro _ ⟨a, ⟨l1, h1, s1, rfl⟩, b, ⟨l2, h2, s2, rfl⟩, rfl⟩
    refine ⟨l1 ++ l2, fun p hp => ?_, ?_, by simp [List.prod_append]⟩
    · rcases List.mem_append.mp hp with hp | hp
      exacts [h1 p hp, h2 p hp]
    · simp only [List.map_append, List.sum_append]; linarith

lemma mem_rees_of_mem {S : Set (M × ℚ)} {p : M × ℚ} (hp : p ∈ S) : p.1 ∈ reesOfGens S p.2 :=
  Ideal.subset_span ⟨[p], by simpa using hp, by simp, by simp⟩

lemma mul_mem_of_isReesFiltration {K : ℚ → Ideal M} (hK : IsReesFiltration K) {a b : M} {e f g : ℚ}
    (ha : a ∈ K e) (hb : b ∈ K f) (hg : g ≤ e + f) : a * b ∈ K g :=
  hK.2.1 hg (hK.2.2 e f (Ideal.mul_mem_mul ha hb))

lemma mem_of_isReesFiltration_of_nonpos {K : ℚ → Ideal M} (hK : IsReesFiltration K) {e : ℚ} (he : e ≤ 0) (a : M) : a ∈ K e := by
  rw [hK.1 e he]; trivial

lemma list_prod_mem_of_isReesFiltration {K : ℚ → Ideal M} (hK : IsReesFiltration K) (l : List (M × ℚ))
    (hl : ∀ p ∈ l, p.1 ∈ K p.2) : (l.map Prod.fst).prod ∈ K (l.map Prod.snd).sum := by
  induction l with
  | nil => simpa using mem_of_isReesFiltration_of_nonpos hK (le_refl (0:ℚ)) 1
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul_mem_of_isReesFiltration hK (hl p (by simp)) (ih (fun p' hp' => hl p' (by simp [hp']))) le_rfl

lemma rees_le_of_gens_mem {K : ℚ → Ideal M} (hK : IsReesFiltration K) {S : Set (M × ℚ)} (hS : ∀ p ∈ S, p.1 ∈ K p.2)
    (e : ℚ) : reesOfGens S e ≤ K e := by
  apply Ideal.span_le.mpr
  rintro y ⟨l, hl, hs, rfl⟩
  exact hK.2.1 hs (list_prod_mem_of_isReesFiltration hK l (fun p hp => hS p (hl p hp)))

variable (Δ : DerivationDatum M)

lemma mem_of_mem_words {K : ℚ → Ideal M} {G : Set (Fin Δ.rank → M)} {ι : ℚ}
    (hG : ∀ η ∈ G, Δ.HasDegree K η ι) {g : M} {b : ℚ} (hg : g ∈ K b) :
    ∀ (m : ℕ), ∀ w ∈ Δ.iteratedActions G g m, w ∈ K (b - m * ι)
  | 0, w, hw => by
    simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hw; subst hw; simpa using hg
  | m + 1, w, hw => by
    obtain ⟨θ, hθ, z, hz, rfl⟩ := hw
    have := hG θ hθ _ z (mem_of_mem_words hG hg m z hz)
    convert this using 2; push_cast; ring

lemma rees_coeffGens_le_of_gens_mem {K : ℚ → Ideal M} (hK : IsReesFiltration K) {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)}
    {ι : ℚ} (hS : ∀ p ∈ S, p.1 ∈ K p.2) (hG : ∀ η ∈ G, Δ.HasDegree K η ι) (e : ℚ) :
    reesOfGens (Δ.coeffGens G S ι) e ≤ K e := by
  apply rees_le_of_gens_mem hK
  rintro p ⟨g, b, m, hgb, hw, hp, -⟩
  rw [hp]; exact mem_of_mem_words Δ hG (hS _ hgb) m _ hw

lemma hasDegree_rees_coeffGens {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)} {ι : ℚ} (hι : 0 ≤ ι) :
    ∀ η ∈ G, Δ.HasDegree (reesOfGens (Δ.coeffGens G S ι)) η ι := by
  intro η hη
  set T := Δ.coeffGens G S ι
  have hT := isReesFiltration_rees T

  have hgen : ∀ p ∈ T, Δ.action η p.1 ∈ reesOfGens T (p.2 - ι) := by
    rintro p ⟨g, b, m, hgb, hw, hp, hpos⟩
    by_cases h : 0 < b - (m + 1 : ℕ) * ι
    · have hmem : (Δ.action η p.1, b - (m + 1 : ℕ) * ι) ∈ T :=
        ⟨g, b, m + 1, hgb, ⟨η, hη, p.1, hw, rfl⟩, rfl, h⟩
      have := mem_rees_of_mem hmem
      convert this using 2; rw [hp]; push_cast; ring
    · apply mem_of_isReesFiltration_of_nonpos hT
      push_cast at h; rw [hp]; linarith
  have hlist : ∀ l : List (M × ℚ), (∀ p ∈ l, p ∈ T) →
      Δ.action η (l.map Prod.fst).prod ∈ reesOfGens T ((l.map Prod.snd).sum - ι) := by
    intro l
    induction l with
    | nil => intro _; simp [act_one]
    | cons p l ih =>
      intro hl
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [act_mul]
      refine Ideal.add_mem _ ?_ ?_
      · exact mul_mem_of_isReesFiltration hT (mem_rees_of_mem (hl p (by simp)))
          (ih (fun p' hp' => hl p' (by simp [hp']))) (by linarith)
      · exact mul_mem_of_isReesFiltration hT (list_prod_mem_of_isReesFiltration hT l (fun p' hp' => mem_rees_of_mem
          (hl p' (by simp [hp'])))) (hgen p (hl p (by simp))) (by linarith)
  intro e y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, hs, rfl⟩ := hx
    exact hT.2.1 (by linarith) (hlist l hl)
  | zero => simp [DerivationDatum.action]
  | add x z _ _ hx hz => rw [act_add]; exact Ideal.add_mem _ hx hz
  | smul c x hx ihx =>
    rw [smul_eq_mul, act_mul]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ihx) (Ideal.mul_mem_right _ _ ?_)
    exact hT.2.1 (by linarith) hx

end rees

end Foliation.AllRanks.Resolution.ContactIndependence
