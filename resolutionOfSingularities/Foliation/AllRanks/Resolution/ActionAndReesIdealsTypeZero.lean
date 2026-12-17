import Foliation.AllRanks.Resolution.InvariantChartStatements

noncomputable section

namespace Foliation.AllRanks.Resolution.TypeZero

open Resolution

variable {M : Type*} [CommRing M]

section act
variable (Δ : DerivationDatum M)

lemma act_add_left (η ζ : Fin Δ.rank → M) (f : M) : Δ.action (η + ζ) f = Δ.action η f + Δ.action ζ f := by
  simp [DerivationDatum.action, add_mul, Finset.sum_add_distrib]

lemma act_sub_left (η ζ : Fin Δ.rank → M) (f : M) : Δ.action (η - ζ) f = Δ.action η f - Δ.action ζ f := by
  simp [DerivationDatum.action, sub_mul, Finset.sum_sub_distrib]

lemma act_smul_left (c : M) (η : Fin Δ.rank → M) (f : M) : Δ.action (c • η) f = c * Δ.action η f := by
  simp [DerivationDatum.action, Finset.mul_sum, mul_assoc]

lemma act_zero_left (f : M) : Δ.action 0 f = 0 := by
  simp [DerivationDatum.action]

lemma act_sum_left {ι : Type*} (s : Finset ι) (η : ι → Fin Δ.rank → M) (f : M) :
    Δ.action (∑ i ∈ s, η i) f = ∑ i ∈ s, Δ.action (η i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TypeZero.act_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, TypeZero.act_add_left, ih]

lemma act_add_right (η : Fin Δ.rank → M) (f g : M) : Δ.action η (f + g) = Δ.action η f + Δ.action η g := by
  simp [DerivationDatum.action, mul_add, Finset.sum_add_distrib]

lemma act_sub_right (η : Fin Δ.rank → M) (f g : M) : Δ.action η (f - g) = Δ.action η f - Δ.action η g := by
  simp [DerivationDatum.action, mul_sub, Finset.sum_sub_distrib]

lemma act_zero_right (η : Fin Δ.rank → M) : Δ.action η 0 = 0 := by
  simp [DerivationDatum.action]

lemma act_one_right (η : Fin Δ.rank → M) : Δ.action η 1 = 0 := by
  simp [DerivationDatum.action]

lemma act_mul_right (η : Fin Δ.rank → M) (f g : M) :
    Δ.action η (f * g) = f * Δ.action η g + g * Δ.action η f := by
  unfold DerivationDatum.action
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma act_sum_right {ι : Type*} (s : Finset ι) (η : Fin Δ.rank → M) (f : ι → M) :
    Δ.action η (∑ i ∈ s, f i) = ∑ i ∈ s, Δ.action η (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TypeZero.act_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, TypeZero.act_add_right, ih]

end act

def MemNear (q I : Ideal M) (z : M) : Prop := ∃ u ∉ q, u * z ∈ I

section NM
variable {q : Ideal M} [hq : q.IsPrime]

lemma memNear_of_mem {I : Ideal M} {z : M} (h : z ∈ I) : TypeZero.MemNear q I z :=
  ⟨1, fun h1 => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1), by simpa using h⟩

lemma memNear_zero {I : Ideal M} : TypeZero.MemNear q I 0 := TypeZero.memNear_of_mem I.zero_mem

lemma memNear_add {I : Ideal M} {z w : M} (hz : TypeZero.MemNear q I z) (hw : TypeZero.MemNear q I w) : TypeZero.MemNear q I (z + w) := by
  obtain ⟨u, hu, huz⟩ := hz
  obtain ⟨v, hv, hvw⟩ := hw
  refine ⟨u * v, fun h => (hq.mem_or_mem h).elim hu hv, ?_⟩
  have : u * v * (z + w) = v * (u * z) + u * (v * w) := by ring
  rw [this]
  exact I.add_mem (I.mul_mem_left _ huz) (I.mul_mem_left _ hvw)

lemma memNear_neg {I : Ideal M} {z : M} (hz : TypeZero.MemNear q I z) : TypeZero.MemNear q I (-z) := by
  obtain ⟨u, hu, huz⟩ := hz
  exact ⟨u, hu, by rw [mul_neg]; exact I.neg_mem huz⟩

lemma memNear_sub {I : Ideal M} {z w : M} (hz : TypeZero.MemNear q I z) (hw : TypeZero.MemNear q I w) : TypeZero.MemNear q I (z - w) := by
  rw [sub_eq_add_neg]; exact TypeZero.memNear_add hz (TypeZero.memNear_neg hw)

lemma memNear_mul_left {I : Ideal M} (c : M) {z : M} (hz : TypeZero.MemNear q I z) : TypeZero.MemNear q I (c * z) := by
  obtain ⟨u, hu, huz⟩ := hz
  exact ⟨u, hu, by rw [mul_left_comm]; exact I.mul_mem_left _ huz⟩

lemma memNear_mono {I I' : Ideal M} (h : I ≤ I') {z : M} (hz : TypeZero.MemNear q I z) : TypeZero.MemNear q I' z := by
  obtain ⟨u, hu, huz⟩ := hz
  exact ⟨u, hu, h huz⟩

lemma memNear_of_mul_of_not_mem {I : Ideal M} {u z : M} (hu : u ∉ q) (h : TypeZero.MemNear q I (u * z)) : TypeZero.MemNear q I z := by
  obtain ⟨v, hv, hvz⟩ := h
  exact ⟨v * u, fun h => (hq.mem_or_mem h).elim hv hu, by rw [mul_assoc]; exact hvz⟩

lemma memNear_sum {ι : Type*} (s : Finset ι) {I : Ideal M} (f : ι → M) (h : ∀ i ∈ s, TypeZero.MemNear q I (f i)) :
    TypeZero.MemNear q I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (TypeZero.memNear_zero : TypeZero.MemNear q I 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact TypeZero.memNear_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma mem_of_memNear_of_le {I : Ideal M} {z : M} (hI : I ≤ q) (h : TypeZero.MemNear q I z) : z ∈ q := by
  obtain ⟨u, hu, huz⟩ := h
  exact (hq.mem_or_mem (hI huz)).resolve_left hu

end NM

section rees
variable (S : Set (M × ℚ))

lemma rees_le_rees_of_le {e e' : ℚ} (h : e ≤ e') : reesOfGens S e' ≤ reesOfGens S e := by
  apply Ideal.span_mono
  rintro _ ⟨l, hl, he, rfl⟩
  exact ⟨l, hl, le_trans h he, rfl⟩

lemma rees_antitone : Antitone (reesOfGens S) := fun _ _ h => TypeZero.rees_le_rees_of_le S h

lemma one_mem_rees {e : ℚ} (h : e ≤ 0) : (1 : M) ∈ reesOfGens S e :=
  Ideal.subset_span ⟨[], by simp, by simpa using h, by simp⟩

lemma rees_eq_top_of_nonpos {e : ℚ} (h : e ≤ 0) : reesOfGens S e = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (TypeZero.one_mem_rees S h)

lemma mem_rees_of_nonpos {e : ℚ} (h : e ≤ 0) (y : M) : y ∈ reesOfGens S e := by
  rw [TypeZero.rees_eq_top_of_nonpos S h]; trivial

lemma fst_mem_rees_of_mem_gens {p : M × ℚ} (hp : p ∈ S) {e : ℚ} (he : e ≤ p.2) : p.1 ∈ reesOfGens S e :=
  Ideal.subset_span ⟨[p], by simpa using hp, by simpa using he, by simp⟩

lemma prod_mem_rees (l : List (M × ℚ)) (hl : ∀ p ∈ l, p ∈ S) :
    (l.map Prod.fst).prod ∈ reesOfGens S (l.map Prod.snd).sum :=
  Ideal.subset_span ⟨l, hl, le_rfl, rfl⟩

lemma rees_mul_le (e f : ℚ) : reesOfGens S e * reesOfGens S f ≤ reesOfGens S (e + f) := by
  unfold reesOfGens
  rw [Ideal.span_mul_span]
  apply Ideal.span_mono
  rintro _ ⟨y, ⟨l, hl, he, rfl⟩, z, ⟨l', hl', hf, rfl⟩, rfl⟩
  refine ⟨l ++ l', ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hl p h
    · exact hl' p h
  · simp only [List.map_append, List.sum_append]; linarith
  · simp

lemma mul_mem_rees {e f : ℚ} {y z : M} (hy : y ∈ reesOfGens S e) (hz : z ∈ reesOfGens S f) :
    y * z ∈ reesOfGens S (e + f) :=
  TypeZero.rees_mul_le S e f (Ideal.mul_mem_mul hy hz)

lemma rees_mono {S S' : Set (M × ℚ)} (h : S ⊆ S') (e : ℚ) : reesOfGens S e ≤ reesOfGens S' e := by
  apply Ideal.span_mono
  rintro _ ⟨l, hl, he, rfl⟩
  exact ⟨l, fun p hp => h (hl p hp), he, rfl⟩

lemma rees_le_rees_of_gens_mem {S S' : Set (M × ℚ)} (h : ∀ p ∈ S', p.1 ∈ reesOfGens S p.2) (e : ℚ) :
    reesOfGens S' e ≤ reesOfGens S e := by
  rw [reesOfGens, Ideal.span_le]
  rintro _ ⟨l, hl, he, rfl⟩
  have key : ∀ l : List (M × ℚ), (∀ p ∈ l, p ∈ S') →
      (l.map Prod.fst).prod ∈ reesOfGens S (l.map Prod.snd).sum := by
    intro l
    induction l with
    | nil => intro _; simpa using TypeZero.one_mem_rees S (le_refl (0 : ℚ))
    | cons p l ih =>
      intro hl
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact TypeZero.mul_mem_rees S (h p (hl p (by simp))) (ih fun p' hp' => hl p' (by simp [hp']))
  exact TypeZero.rees_le_rees_of_le S he (key l hl)

lemma rees_le_of_forall_gen_mem (q : Ideal M) (h : ∀ p ∈ S, p.1 ∈ q) {e : ℚ} (he : 0 < e) :
    reesOfGens S e ≤ q := by
  rw [reesOfGens, Ideal.span_le]
  rintro _ ⟨l, hl, hle, rfl⟩
  cases l with
  | nil => simp at hle; linarith
  | cons p l =>
    simp only [List.map_cons, List.prod_cons, SetLike.mem_coe]
    exact q.mul_mem_right _ (h p (hl p (by simp)))

end rees

section deg
variable (Δ : DerivationDatum M)

theorem hasDegree_rees_of_gens (S : Set (M × ℚ)) (η : Fin Δ.rank → M) {d : ℚ} (hd : 0 ≤ d)
    (h : ∀ p ∈ S, Δ.action η p.1 ∈ reesOfGens S (p.2 - d)) : Δ.HasDegree (reesOfGens S) η d := by
  have key : ∀ l : List (M × ℚ), (∀ p ∈ l, p ∈ S) →
      Δ.action η (l.map Prod.fst).prod ∈ reesOfGens S ((l.map Prod.snd).sum - d) := by
    intro l
    induction l with
    | nil => intro _; simp [TypeZero.act_one_right]
    | cons p l ih =>
      intro hl
      have hp : p ∈ S := hl p (by simp)
      have ih' := ih fun p' hp' => hl p' (by simp [hp'])
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [TypeZero.act_mul_right]
      refine Ideal.add_mem _ ?_ ?_
      · have := TypeZero.mul_mem_rees S (TypeZero.fst_mem_rees_of_mem_gens S hp le_rfl) ih'
        rwa [show p.2 + ((l.map Prod.snd).sum - d) = p.2 + (l.map Prod.snd).sum - d by ring] at this
      · have := TypeZero.mul_mem_rees S (TypeZero.prod_mem_rees S l fun p' hp' => hl p' (by simp [hp'])) (h p hp)
        rwa [show (l.map Prod.snd).sum + (p.2 - d) = p.2 + (l.map Prod.snd).sum - d by ring] at this
  intro e y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, he, rfl⟩ := hx
    exact TypeZero.rees_le_rees_of_le S (by linarith) (key l hl)
  | zero => rw [TypeZero.act_zero_right]; exact Ideal.zero_mem _
  | add x z _ _ hx hz => rw [TypeZero.act_add_right]; exact Ideal.add_mem _ hx hz
  | smul c x hxm hx =>
    rw [smul_eq_mul, TypeZero.act_mul_right]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) ?_
    exact Ideal.mul_mem_right _ _ (TypeZero.rees_le_rees_of_le S (by linarith) hxm)

theorem hasDegreeAt_rees_of_gens (q : Ideal M) [q.IsPrime] (S : Set (M × ℚ)) (η : Fin Δ.rank → M) {d : ℚ}
    (hd : 0 ≤ d) (h : ∀ p ∈ S, TypeZero.MemNear q (reesOfGens S (p.2 - d)) (Δ.action η p.1)) :
    Δ.HasDegreeAt q (reesOfGens S) η d := by
  have key : ∀ l : List (M × ℚ), (∀ p ∈ l, p ∈ S) →
      TypeZero.MemNear q (reesOfGens S ((l.map Prod.snd).sum - d)) (Δ.action η (l.map Prod.fst).prod) := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.prod_nil, TypeZero.act_one_right]; exact TypeZero.memNear_zero
    | cons p l ih =>
      intro hl
      have hp : p ∈ S := hl p (by simp)
      obtain ⟨u, hu, hu'⟩ := ih fun p' hp' => hl p' (by simp [hp'])
      obtain ⟨v, hv, hv'⟩ := h p hp
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [TypeZero.act_mul_right]
      refine TypeZero.memNear_add ⟨u, hu, ?_⟩ ⟨v, hv, ?_⟩
      · have := TypeZero.mul_mem_rees S (TypeZero.fst_mem_rees_of_mem_gens S hp le_rfl) hu'
        rw [show p.2 + ((l.map Prod.snd).sum - d) = p.2 + (l.map Prod.snd).sum - d by ring] at this
        rwa [mul_left_comm]
      · have := TypeZero.mul_mem_rees S (TypeZero.prod_mem_rees S l fun p' hp' => hl p' (by simp [hp'])) hv'
        rw [show (l.map Prod.snd).sum + (p.2 - d) = p.2 + (l.map Prod.snd).sum - d by ring] at this
        rwa [mul_left_comm]
  intro e y hy
  change TypeZero.MemNear q (reesOfGens S (e - d)) (Δ.action η y)
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, he, rfl⟩ := hx
    exact TypeZero.memNear_mono (TypeZero.rees_le_rees_of_le S (by linarith)) (key l hl)
  | zero => rw [TypeZero.act_zero_right]; exact TypeZero.memNear_zero
  | add x z _ _ hx hz => rw [TypeZero.act_add_right]; exact TypeZero.memNear_add hx hz
  | smul c x hxm hx =>
    rw [smul_eq_mul, TypeZero.act_mul_right]
    refine TypeZero.memNear_add (TypeZero.memNear_mul_left c hx) (TypeZero.memNear_of_mem ?_)
    exact Ideal.mul_mem_right _ _ (TypeZero.rees_le_rees_of_le S (by linarith) hxm)

lemma hasDegreeAt_of_hasDegree (q : Ideal M) [q.IsPrime] {C : ℚ → Ideal M} {η : Fin Δ.rank → M} {d : ℚ}
    (h : Δ.HasDegree C η d) : Δ.HasDegreeAt q C η d :=
  fun e y hy => TypeZero.memNear_of_mem (h e y hy)

lemma memNear_act_of_hasDegreeAt (q : Ideal M) [hq : q.IsPrime] {C : ℚ → Ideal M} {θ : Fin Δ.rank → M} {d e : ℚ}
    (hanti : C e ≤ C (e - d)) (hdeg : Δ.HasDegreeAt q C θ d) {z : M} (hz : TypeZero.MemNear q (C e) z) :
    TypeZero.MemNear q (C (e - d)) (Δ.action θ z) := by
  obtain ⟨u, hu, huz⟩ := hz
  obtain ⟨v, hv, hvz⟩ := hdeg e (u * z) huz
  refine ⟨v * u * u, fun h => ?_, ?_⟩
  · rcases hq.mem_or_mem h with h | h
    · exact (hq.mem_or_mem h).elim hv hu
    · exact hu h
  · have e1 : v * u * u * Δ.action θ z = u * (v * Δ.action θ (u * z)) - v * Δ.action θ u * (u * z) := by
      rw [TypeZero.act_mul_right]; ring
    rw [e1]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hvz) (Ideal.mul_mem_left _ _ (hanti huz))

end deg

end Foliation.AllRanks.Resolution.TypeZero
