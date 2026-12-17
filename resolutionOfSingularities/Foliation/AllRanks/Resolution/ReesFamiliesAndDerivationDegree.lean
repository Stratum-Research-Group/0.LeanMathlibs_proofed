import Foliation.AllRanks.Resolution.InvariantChartStatementsAnyUniverse

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.StageStability

open Resolution

variable {M : Type*} [CommRing M]

lemma rees_eq_top_of_nonpos (S : Set (M × ℚ)) {e : ℚ} (he : e ≤ 0) : reesOfGens S e = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨[], by simp, by simpa using he, by simp⟩

lemma rees_antitone (S : Set (M × ℚ)) {e e' : ℚ} (h : e ≤ e') : reesOfGens S e' ≤ reesOfGens S e := by
  apply Ideal.span_mono
  rintro _ ⟨l, hl, he, rfl⟩
  exact ⟨l, hl, le_trans h he, rfl⟩

lemma rees_mul_le_rees_add (S : Set (M × ℚ)) (e f : ℚ) : reesOfGens S e * reesOfGens S f ≤ reesOfGens S (e + f) := by
  unfold reesOfGens
  rw [Ideal.span_mul_span]
  apply Ideal.span_mono
  rintro _ ⟨y, ⟨l, hl, he, rfl⟩, z, ⟨l', hl', hf, rfl⟩, rfl⟩
  refine ⟨l ++ l', ?_, ?_, ?_⟩
  · intro p hp; rcases List.mem_append.mp hp with h | h; exacts [hl p h, hl' p h]
  · simp only [List.map_append, List.sum_append]; linarith
  · simp [List.map_append, List.prod_append]

lemma isReesFiltration_rees (S : Set (M × ℚ)) : IsReesFiltration (reesOfGens S) :=
  ⟨fun _ he => StageStability.rees_eq_top_of_nonpos S he, fun _ _ h => StageStability.rees_antitone S h, StageStability.rees_mul_le_rees_add S⟩

lemma mem_rees_of_mem_gens {S : Set (M × ℚ)} {p : M × ℚ} (hp : p ∈ S) : p.1 ∈ reesOfGens S p.2 :=
  Ideal.subset_span ⟨[p], by simpa using hp, by simp, by simp⟩

lemma list_prod_mem_rees {S : Set (M × ℚ)} (l : List (M × ℚ)) (hl : ∀ p ∈ l, p ∈ S) :
    (l.map Prod.fst).prod ∈ reesOfGens S (l.map Prod.snd).sum :=
  Ideal.subset_span ⟨l, hl, le_rfl, rfl⟩

lemma rees_mono_gens {S S' : Set (M × ℚ)} (h : S ⊆ S') (e : ℚ) : reesOfGens S e ≤ reesOfGens S' e := by
  apply Ideal.span_mono
  rintro _ ⟨l, hl, he, rfl⟩
  exact ⟨l, fun p hp => h (hl p hp), he, rfl⟩

lemma rees_le_of_isReesFiltration {S : Set (M × ℚ)} {C' : ℚ → Ideal M} (hC : IsReesFiltration C')
    (h : ∀ p ∈ S, p.1 ∈ C' p.2) (e : ℚ) : reesOfGens S e ≤ C' e := by
  rw [reesOfGens, Ideal.span_le]
  rintro _ ⟨l, hl, he, rfl⟩
  have key : ∀ l : List (M × ℚ), (∀ p ∈ l, p ∈ S) →
      (l.map Prod.fst).prod ∈ C' (l.map Prod.snd).sum := by
    intro l
    induction l with
    | nil => intro _; simp [hC.1 0 le_rfl]
    | cons p l ih =>
      intro hl
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact hC.2.2 _ _ (Ideal.mul_mem_mul (h p (hl p (by simp)))
        (ih (fun q hq => hl q (by simp [hq]))))
  exact hC.2.1 he (key l hl)

lemma recipWithTop_top : recipWithTop (⊤ : WithTop ℚ) = 0 := rfl

lemma recipWithTop_coe (a : ℚ) : recipWithTop (a : WithTop ℚ) = 1 / a := rfl

lemma recipWithTop_nonneg_of_pos {a : WithTop ℚ} (ha : 0 < a) : 0 ≤ recipWithTop a := by
  cases a with
  | top => simp [recipWithTop_top]
  | coe a =>
    rw [recipWithTop_coe]
    have : (0 : ℚ) < a := by exact_mod_cast ha
    positivity

lemma recipWithTop_antitone {a a' : WithTop ℚ} (ha : 0 < a) (h : a ≤ a') : recipWithTop a' ≤ recipWithTop a := by
  cases a' with
  | top => rw [recipWithTop_top]; exact recipWithTop_nonneg_of_pos ha
  | coe a' =>
    cases a with
    | top => exact absurd h (by simp)
    | coe a =>
      rw [recipWithTop_coe, recipWithTop_coe]
      have h0 : (0 : ℚ) < a := by exact_mod_cast ha
      have h1 : a ≤ a' := by exact_mod_cast h
      exact one_div_le_one_div_of_le h0 h1

section act

variable (Δ : DerivationDatum M)

lemma act_add (η : Fin Δ.rank → M) (f g : M) : Δ.action η (f + g) = Δ.action η f + Δ.action η g := by
  simp [DerivationDatum.action, mul_add, Finset.sum_add_distrib]

lemma act_zero (η : Fin Δ.rank → M) : Δ.action η 0 = 0 := by simp [DerivationDatum.action]

lemma act_one (η : Fin Δ.rank → M) : Δ.action η 1 = 0 := by simp [DerivationDatum.action]

lemma act_mul (η : Fin Δ.rank → M) (f g : M) :
    Δ.action η (f * g) = f * Δ.action η g + g * Δ.action η f := by
  simp only [DerivationDatum.action, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma act_neg (η : Fin Δ.rank → M) (f : M) : Δ.action η (-f) = - Δ.action η f := by
  simp [DerivationDatum.action]

lemma act_sub (η : Fin Δ.rank → M) (f g : M) : Δ.action η (f - g) = Δ.action η f - Δ.action η g := by
  simp [DerivationDatum.action, mul_sub, Finset.sum_sub_distrib]

lemma act_smul_vec (c : M) (η : Fin Δ.rank → M) (f : M) : Δ.action (c • η) f = c * Δ.action η f := by
  simp [DerivationDatum.action, Finset.mul_sum, mul_assoc]

lemma act_add_vec (η ζ : Fin Δ.rank → M) (f : M) : Δ.action (η + ζ) f = Δ.action η f + Δ.action ζ f := by
  simp [DerivationDatum.action, add_mul, Finset.sum_add_distrib]

lemma act_sub_vec (η ζ : Fin Δ.rank → M) (f : M) : Δ.action (η - ζ) f = Δ.action η f - Δ.action ζ f := by
  simp [DerivationDatum.action, sub_mul, Finset.sum_sub_distrib]

lemma act_sum_vec {ι : Type*} (s : Finset ι) (η : ι → Fin Δ.rank → M) (f : M) :
    Δ.action (∑ l ∈ s, η l) f = ∑ l ∈ s, Δ.action (η l) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [DerivationDatum.action]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, act_add_vec, ih]

lemma act_rees_mem_of_act_gens_mem (S : Set (M × ℚ)) (T : ℚ → Ideal M) (hT : Antitone T)
    (hCT : ∀ e, reesOfGens S e ≤ T e)
    (hmul : ∀ e f, ∀ y ∈ reesOfGens S e, ∀ z ∈ T f, y * z ∈ T (e + f))
    (η : Fin Δ.rank → M) (d : ℚ) (hd : 0 ≤ d) (hgen : ∀ p ∈ S, Δ.action η p.1 ∈ T (p.2 - d)) :
    ∀ e, ∀ y ∈ reesOfGens S e, Δ.action η y ∈ T (e - d) := by
  intro e y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, he, rfl⟩ := hx
    have key : ∀ l : List (M × ℚ), (∀ p ∈ l, p ∈ S) →
        Δ.action η (l.map Prod.fst).prod ∈ T ((l.map Prod.snd).sum - d) := by
      intro l
      induction l with
      | nil => intro _; simp [act_one]
      | cons p l ih =>
        intro hl
        have hp : p ∈ S := hl p (by simp)
        have hl' : ∀ q ∈ l, q ∈ S := fun q hq => hl q (by simp [hq])
        simp only [List.map_cons, List.prod_cons, List.sum_cons, act_mul]
        refine add_mem ?_ ?_
        · exact hT (le_of_eq (by ring)) (hmul _ _ _ (mem_rees_of_mem_gens hp) _ (ih hl'))
        · exact hT (le_of_eq (by ring)) (hmul _ _ _ (list_prod_mem_rees l hl') _ (hgen p hp))
    exact hT (by linarith) (key l hl)
  | zero => simp [act_zero]
  | add x z _ _ hx hz => rw [act_add]; exact add_mem hx hz
  | smul a x hxm hx =>
    rw [smul_eq_mul, act_mul]
    refine add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ ?_)
    exact hT (by linarith) (hCT e hxm)

lemma hasDegree_rees_of_gens (S : Set (M × ℚ)) (η : Fin Δ.rank → M) (d : ℚ) (hd : 0 ≤ d)
    (hgen : ∀ p ∈ S, Δ.action η p.1 ∈ reesOfGens S (p.2 - d)) : Δ.HasDegree (reesOfGens S) η d :=
  act_rees_mem_of_act_gens_mem Δ S (reesOfGens S) (fun _ _ h => StageStability.rees_antitone S h) (fun _ => le_rfl)
    (fun e f y hy z hz => StageStability.rees_mul_le_rees_add S e f (Ideal.mul_mem_mul hy hz)) η d hd hgen

lemma act_mem_words_succ {G : Set (Fin Δ.rank → M)} {g z : M} {m : ℕ} (hz : z ∈ Δ.iteratedActions G g m)
    {θ : Fin Δ.rank → M} (hθ : θ ∈ G) : Δ.action θ z ∈ Δ.iteratedActions G g (m + 1) :=
  ⟨θ, hθ, z, hz, rfl⟩

lemma mem_rees_coeffGens_of_mem_words (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (ι : ℚ) {g : M} {b : ℚ}
    (hgb : (g, b) ∈ S) {m : ℕ} {z : M} (hz : z ∈ Δ.iteratedActions G g m) :
    z ∈ reesOfGens (Δ.coeffGens G S ι) (b - m * ι) := by
  by_cases hpos : 0 < b - m * ι
  · exact mem_rees_of_mem_gens (p := (z, b - m * ι)) ⟨g, b, m, hgb, hz, rfl, hpos⟩
  · rw [StageStability.rees_eq_top_of_nonpos _ (not_lt.mp hpos)]; trivial

lemma hasDegree_rees_coeffGens (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (ι : ℚ) (hι : 0 ≤ ι)
    (θ : Fin Δ.rank → M) (hθ : θ ∈ G) : Δ.HasDegree (reesOfGens (Δ.coeffGens G S ι)) θ ι := by
  apply StageStability.hasDegree_rees_of_gens Δ _ θ ι hι
  rintro p ⟨g, b, m, hgb, hz, hp2, _⟩
  rw [hp2]
  have := mem_rees_coeffGens_of_mem_words Δ G S ι hgb (act_mem_words_succ Δ hz hθ)
  convert this using 2
  push_cast; ring

lemma rees_coeffGens_le_of_stable (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (ι : ℚ) (C' : ℚ → Ideal M)
    (hC : IsReesFiltration C') (hS : ∀ e, reesOfGens S e ≤ C' e) (hst : ∀ θ ∈ G, Δ.HasDegree C' θ ι) (e : ℚ) :
    reesOfGens (Δ.coeffGens G S ι) e ≤ C' e := by
  apply rees_le_of_isReesFiltration hC
  rintro p ⟨g, b, m, hgb, hz, hp2, _⟩
  rw [hp2]
  have key : ∀ m : ℕ, ∀ z ∈ Δ.iteratedActions G g m, z ∈ C' (b - m * ι) := by
    intro m
    induction m with
    | zero =>
      intro z hz
      have hzg : z = g := hz
      rw [hzg]
      have := hS b (mem_rees_of_mem_gens (p := (g, b)) hgb)
      simpa using this
    | succ m ih =>
      rintro _ ⟨θ, hθ, z, hz', rfl⟩
      have := hst θ hθ _ z (ih z hz')
      convert this using 2
      push_cast; ring
  exact key m p.1 hz

lemma rees_coeffGens_mono_of_le (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) {ι ι' : ℚ} (h : ι' ≤ ι) (e : ℚ) :
    reesOfGens (Δ.coeffGens G S ι) e ≤ reesOfGens (Δ.coeffGens G S ι') e := by
  apply rees_le_of_isReesFiltration (isReesFiltration_rees _)
  rintro p ⟨g, b, m, hgb, hz, hp2, hpos⟩
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have h2 : b - m * ι ≤ b - m * ι' := by nlinarith
  exact StageStability.rees_antitone _ (by rw [hp2]; exact h2) (mem_rees_coeffGens_of_mem_words Δ G S ι' hgb hz)

lemma rees_le_rees_coeffGens (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (hS : PositiveDegreeGens S) (ι : ℚ) (e : ℚ) :
    reesOfGens S e ≤ reesOfGens (Δ.coeffGens G S ι) e := by
  apply rees_mono_gens
  intro p hp
  exact ⟨p.1, p.2, 0, hp, rfl, by simp, hS p hp⟩

end act

section stages

variable (Δ : DerivationDatum M) (q : Ideal M)

lemma positiveDegreeGens_s : ∀ xs : List M, PositiveDegreeGens (Δ.stageGens q xs)
  | [] => by rintro p ⟨_, h⟩; rw [h]; norm_num
  | x :: xs => by rintro p ⟨g, b, m, _, _, _, h⟩; exact h

lemma orderRatios_nonneg (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (hS : PositiveDegreeGens S) :
    ∀ ρ ∈ Δ.orderRatios G S q, 0 ≤ ρ := by
  rintro ρ ⟨g, b, m, hgb, _, rfl⟩
  have := hS _ hgb
  positivity

lemma recipWithTop_nextInvariant_nonneg (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (hS : PositiveDegreeGens S) :
    0 ≤ recipWithTop (Δ.nextInvariant G S q) := by
  unfold DerivationDatum.nextInvariant
  split_ifs with h
  · rw [recipWithTop_coe]
    have := orderRatios_nonneg Δ q G S hS _ (Classical.choose_spec h).1
    positivity
  · rfl

lemma coeffGens_degrees_finite (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (ι : ℚ) (hι : 0 ≤ ι)
    (hS : (Prod.snd '' S).Finite) : (Prod.snd '' Δ.coeffGens G S ι).Finite := by
  rcases hι.lt_or_eq with hι | hι
  · have hfin : (⋃ b ∈ Prod.snd '' S,
        (fun m : ℕ => b - m * ι) '' (Finset.range ⌈b / ι⌉₊ : Set ℕ)).Finite :=
      hS.biUnion (fun b _ => (Finset.finite_toSet _).image _)
    refine hfin.subset ?_
    rintro _ ⟨p, ⟨g, b, m, hgb, _, hp2, hpos⟩, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    refine ⟨b, ⟨(g, b), hgb, rfl⟩, m, ?_, hp2.symm⟩
    rw [Nat.lt_ceil, lt_div_iff₀ hι]
    linarith
  · refine hS.subset ?_
    rintro _ ⟨p, ⟨g, b, m, hgb, _, hp2, _⟩, rfl⟩
    exact ⟨(g, b), hgb, by simp [hp2, ← hι]⟩

lemma s_degrees_finite : ∀ xs : List M, (Prod.snd '' Δ.stageGens q xs).Finite
  | [] => (Set.finite_singleton (1 : ℚ)).subset (by rintro _ ⟨p, ⟨_, h⟩, rfl⟩; exact h)
  | x :: xs => coeffGens_degrees_finite Δ _ _ _
      (recipWithTop_nextInvariant_nonneg Δ q _ _ (positiveDegreeGens_s Δ q xs)) (s_degrees_finite xs)

end stages

theorem reesClosureFG : AnyUniverse.ReesClosureFG.{u} := by
  intro M _ Δ q hD _ _ xs _ a ha
  haveI : IsNoetherianRing M := hD.1
  set Sa := Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop a) with hSa
  have hD' : (Prod.snd '' Sa).Finite :=
    coeffGens_degrees_finite Δ _ _ _ (recipWithTop_nonneg_of_pos ha) (s_degrees_finite Δ q xs)
  have hfg : ∀ d : ℚ, ∃ s : Finset M, ↑s ⊆ {y | (y, d) ∈ Sa} ∧
      Ideal.span {y | (y, d) ∈ Sa} = Ideal.span (s : Set M) := fun d =>
    (Submodule.fg_span_iff_fg_span_finset_subset _).mp (IsNoetherian.noetherian _)
  choose s hs1 hs2 using hfg
  set T : Set (M × ℚ) := {p | p.2 ∈ Prod.snd '' Sa ∧ p.1 ∈ s p.2} with hT
  have hTfin : T.Finite := by
    refine (hD'.biUnion (fun d _ => ((s d).finite_toSet.prod (Set.finite_singleton d)))).subset ?_
    rintro p ⟨hp, hps⟩
    simp only [Set.mem_iUnion]
    exact ⟨p.2, hp, Set.mk_mem_prod hps rfl⟩
  refine ⟨hTfin.toFinset, ?_, ?_⟩
  · intro p hp
    rw [Set.Finite.coe_toFinset] at hp
    obtain ⟨p', hp', he⟩ := hp.1
    obtain ⟨g, b, m, _, _, _, hpos⟩ := hp'
    rw [← he]; exact hpos
  · intro e
    rw [Set.Finite.coe_toFinset]
    show reesOfGens T e = reesOfGens Sa e
    apply le_antisymm
    · apply rees_le_of_isReesFiltration (isReesFiltration_rees _)
      rintro p ⟨_, hps⟩
      exact mem_rees_of_mem_gens (p := (p.1, p.2)) (hs1 p.2 hps)
    · apply rees_le_of_isReesFiltration (isReesFiltration_rees _)
      intro p hp
      have h1 : p.1 ∈ Ideal.span {y | (y, p.2) ∈ Sa} := Ideal.subset_span hp
      rw [hs2] at h1
      refine (Ideal.span_le.mpr ?_) h1
      intro y hy
      exact mem_rees_of_mem_gens (p := (y, p.2)) ⟨⟨p, hp, rfl⟩, hy⟩

lemma recipWithTop_eq_one_of_fin_eq_one {a : WithTop ℚ} (h : untopOrZero a = 1) : recipWithTop a = 1 := by
  cases a with
  | top => exact absurd h (by simp [untopOrZero])
  | coe a =>
    have : a = 1 := h
    rw [recipWithTop_coe, this]; norm_num

lemma s_eq_s_nil_of_invariantList_eq_one (Δ : DerivationDatum M) (q : Ideal M) :
    ∀ xs : List M, (∀ b ∈ Δ.invariantList q xs, b = 1) → Δ.stageGens q xs = Δ.stageGens q []
  | [], _ => rfl
  | x :: xs, h => by
    have h1 : ∀ b ∈ Δ.invariantList q xs, b = 1 := fun b hb => h b (by simp [DerivationDatum.invariantList, hb])
    have h2 : untopOrZero (Δ.nextStageInvariant q xs) = 1 := h _ (by simp [DerivationDatum.invariantList])
    have ih := s_eq_s_nil_of_invariantList_eq_one Δ q xs h1
    have ha : recipWithTop (Δ.nextStageInvariant q xs) = 1 := recipWithTop_eq_one_of_fin_eq_one h2
    show Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)) = Δ.stageGens q []
    rw [ha, ih]
    ext p
    constructor
    · rintro ⟨g, b, m, ⟨hg, hb⟩, hz, hp2, hpos⟩
      simp only at hb
      subst hb
      have hm : m = 0 := by
        by_contra hm
        have : (1 : ℚ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
        linarith
      subst hm
      have hz' : p.1 = g := hz
      refine ⟨by rw [hz']; exact hg, by rw [hp2]; norm_num⟩
    · rintro ⟨hg, hb⟩
      exact ⟨p.1, 1, 0, ⟨hg, rfl⟩, rfl, by rw [hb]; norm_num, by rw [hb]; norm_num⟩

theorem stageAlgebraEqInitialOfOrdersEqOne : AnyUniverse.StageAlgebraEqInitialOfOrdersEqOne.{u} := by
  intro M _ Δ q _ _ _ xs _ h e
  show reesOfGens (Δ.stageGens q xs) e = reesOfGens (Δ.stageGens q []) e
  rw [s_eq_s_nil_of_invariantList_eq_one Δ q xs h]

end Foliation.AllRanks.Resolution.StageStability

end
