import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditivePolynomialEvaluation

open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

section
variable {κ : Type*} [Field κ] {T : Type*} [SetLike T κ] [SubfieldClass T κ] {E : T}
  {a b : κ[X]}

lemma CoeffsMem.mono {A B : Set κ} (h : CoeffsMem A a) (hAB : A ⊆ B) : CoeffsMem B a := fun i => hAB (h i)

lemma coeffsMem_zero : CoeffsMem (E : Set κ) 0 := fun _ => by simp

lemma coeffsMem_monomial (i : ℕ) {c : κ} (h : c ∈ E) : CoeffsMem (E : Set κ) (monomial i c) :=
  fun j => by rw [Polynomial.coeff_monomial_apply]; split_ifs <;> simp [h]

lemma coeffsMem_C {c : κ} (h : c ∈ E) : CoeffsMem (E : Set κ) (C c) := coeffsMem_monomial 0 h

lemma coeffsMem_one : CoeffsMem (E : Set κ) 1 := coeffsMem_C (one_mem E)

lemma CoeffsMem.add (ha : CoeffsMem (E : Set κ) a) (hb : CoeffsMem (E : Set κ) b) :
    CoeffsMem (E : Set κ) (a + b) := fun i => by rw [coeff_add]; exact add_mem (ha i) (hb i)

lemma CoeffsMem.neg (ha : CoeffsMem (E : Set κ) a) : CoeffsMem (E : Set κ) (-a) :=
  fun i => by rw [coeff_neg]; exact neg_mem (ha i)

lemma CoeffsMem.sub (ha : CoeffsMem (E : Set κ) a) (hb : CoeffsMem (E : Set κ) b) :
    CoeffsMem (E : Set κ) (a - b) := fun i => by rw [coeff_sub]; exact sub_mem (ha i) (hb i)

lemma CoeffsMem.sum {ι : Type*} {s : Finset ι} {f : ι → κ[X]}
    (h : ∀ i ∈ s, CoeffsMem (E : Set κ) (f i)) : CoeffsMem (E : Set κ) (∑ i ∈ s, f i) :=
  fun j => by rw [finsetSum_coeff]; exact sum_mem fun i hi => h i hi j

lemma CoeffsMem.mul (ha : CoeffsMem (E : Set κ) a) (hb : CoeffsMem (E : Set κ) b) :
    CoeffsMem (E : Set κ) (a * b) :=
  fun i => by rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (ha _) (hb _)

lemma CoeffsMem.leadingCoeff_mem {B : Set κ} (ha : CoeffsMem B a) : a.leadingCoeff ∈ B := ha _

lemma CoeffsMem.evalAdditive_mem (p : ℕ) (ha : CoeffsMem (E : Set κ) a) {x : κ} (hx : x ∈ E) : evalAdditive p a x ∈ E :=
  sum_mem fun i _ => mul_mem (ha i) (pow_mem hx _)

lemma CoeffsMem.map_eq {B : Set κ} (ha : CoeffsMem B a) {f : κ →+* κ} (hf : ∀ x ∈ B, f x = x) :
    a.map f = a := by
  ext i; rw [coeff_map, hf _ (ha i)]

lemma CoeffsMem.apply_evalAdditive (p : ℕ) {B : Set κ} (ha : CoeffsMem B a) {f : κ →+* κ}
    (hf : ∀ x ∈ B, f x = x) (x : κ) : f (evalAdditive p a x) = evalAdditive p a (f x) := by
  rw [← evalAdditive_map, ha.map_eq hf]

lemma CoeffsMem.additivePolyComp (p : ℕ) [Fact p.Prime] [CharP κ p] (ha : CoeffsMem (E : Set κ) a)
    (hb : CoeffsMem (E : Set κ) b) : CoeffsMem (E : Set κ) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.additivePolyComp p a b) :=
  CoeffsMem.sum fun i _ => by
    simp only [C_mul_X_pow_eq_monomial]
    exact (coeffsMem_monomial i (ha i)).mul fun j => by
      rw [coeff_map, iterateFrobenius_def]; exact pow_mem (hb j) _

end

namespace EuclideanComposition
variable {κ : Type*} [Field κ] {T : Type*} [SetLike T κ] [SubfieldClass T κ]

structure IsEuclideanComposition (E : T) (m : κ[X] → κ[X] → κ[X]) : Prop where
  assoc : ∀ a b c, m (m a b) c = m a (m b c)
  addl : ∀ a b c, m (a + b) c = m a c + m b c
  addr : ∀ a b c, m a (b + c) = m a b + m a c
  one : ∀ a, m 1 a = a
  one' : ∀ a, m a 1 = a
  zero : ∀ a, m 0 a = 0
  ne : ∀ a b, a ≠ 0 → b ≠ 0 → m a b ≠ 0
  mem : ∀ a b, CoeffsMem (E : Set κ) a → CoeffsMem (E : Set κ) b → CoeffsMem (E : Set κ) (m a b)
  step : ∀ f b, CoeffsMem (E : Set κ) f → CoeffsMem (E : Set κ) b → f ≠ 0 → b ≠ 0 →
    b.natDegree ≤ f.natDegree → ∃ q, CoeffsMem (E : Set κ) q ∧ (m q b).natDegree = f.natDegree ∧
      (m q b).leadingCoeff = f.leadingCoeff

variable {E : T} {m : κ[X] → κ[X] → κ[X]}

lemma IsEuclideanComposition.exists_quotient_remainder (h : IsEuclideanComposition E m) {b : κ[X]} (hb : CoeffsMem (E : Set κ) b) (b0 : b ≠ 0) (f : κ[X])
    (hf : CoeffsMem (E : Set κ) f) : ∃ q r, CoeffsMem (E : Set κ) q ∧ CoeffsMem (E : Set κ) r ∧
      f = m q b + r ∧ r.degree < b.degree := by
  induction f using (degree_lt_wf (R := κ)).induction with
  | _ f ih =>
  by_cases hlt : f.degree < b.degree
  · exact ⟨0, f, coeffsMem_zero, hf, by rw [h.zero, zero_add], hlt⟩
  have f0 : f ≠ 0 := by
    rintro rfl
    exact hlt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 b0))
  obtain ⟨q, hq, e1, e2⟩ := h.step f b hf hb f0 b0 (natDegree_le_natDegree (not_lt.1 hlt))
  have n0 : m q b ≠ 0 := by rwa [← leadingCoeff_ne_zero, e2, leadingCoeff_ne_zero]
  obtain ⟨q', r, hq', hr, e, hd⟩ := ih (f - m q b)
    (degree_sub_lt_left (by rw [degree_eq_natDegree f0, degree_eq_natDegree n0, e1]) f0 e2.symm)
    (hf.sub (h.mem _ _ hq hb))
  exact ⟨q + q', r, hq.add hq', hr, by rw [h.addl, add_assoc, ← e, add_sub_cancel], hd⟩

lemma IsEuclideanComposition.ore_condition (h : IsEuclideanComposition E m) (b : κ[X]) (hb : CoeffsMem (E : Set κ) b) (b0 : b ≠ 0) (a : κ[X])
    (ha : CoeffsMem (E : Set κ) a) : ∃ u u', CoeffsMem (E : Set κ) u ∧ CoeffsMem (E : Set κ) u' ∧
      u ≠ 0 ∧ m u a = m u' b := by
  induction b using (degree_lt_wf (R := κ)).induction generalizing a with
  | _ b ih =>
  obtain ⟨q, r, hq, hr, e, hd⟩ := h.exists_quotient_remainder hb b0 a ha
  by_cases r0 : r = 0
  · exact ⟨1, q, coeffsMem_one, hq, one_ne_zero, by rw [h.one, e, r0, add_zero]⟩
  obtain ⟨w, w', hw, hw', w0, e'⟩ := ih r hd hr r0 b hb
  refine ⟨w', m w' q + w, hw', (h.mem _ _ hw' hq).add hw, ?_, ?_⟩
  · rintro rfl
    exact h.ne _ _ w0 b0 (by rw [e', h.zero])
  · rw [e, h.addr, h.addl, h.assoc, e']

lemma IsEuclideanComposition.ore_condition_finite (h : IsEuclideanComposition E m) {ι : Type*} [Finite ι] (a b : ι → κ[X])
    (ha : ∀ l, CoeffsMem (E : Set κ) (a l)) (hb : ∀ l, CoeffsMem (E : Set κ) (b l)) (b0 : ∀ l, b l ≠ 0) :
    ∃ (u : κ[X]) (Q : ι → κ[X]), CoeffsMem (E : Set κ) u ∧ (∀ l, CoeffsMem (E : Set κ) (Q l)) ∧ u ≠ 0 ∧
      ∀ l, m u (a l) = m (Q l) (b l) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ u, CoeffsMem (E : Set κ) u ∧ u ≠ 0 ∧
      ∀ l ∈ s, ∃ Q, CoeffsMem (E : Set κ) Q ∧ m u (a l) = m Q (b l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, coeffsMem_one, one_ne_zero, by simp⟩
    | insert l s _ ih =>
      obtain ⟨u, hu, u0, H⟩ := ih
      obtain ⟨w, w', hw, hw', w0, e⟩ := h.ore_condition (b l) (hb l) (b0 l) _ (h.mem _ _ hu (ha l))
      refine ⟨m w u, h.mem _ _ hw hu, h.ne _ _ w0 u0, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact ⟨w', hw', by rw [h.assoc, e]⟩
      · obtain ⟨Q, hQ, e⟩ := H k hk
        exact ⟨m w Q, h.mem _ _ hw hQ, by rw [h.assoc, h.assoc, e]⟩
  obtain ⟨u, hu, u0, H⟩ := key Finset.univ
  choose Q hQ e using fun l => H l (Finset.mem_univ l)
  exact ⟨u, Q, hu, hQ, u0, e⟩

variable (p : ℕ) [hp : Fact p.Prime] [CharP κ p] [Infinite κ]

lemma isEuclideanComposition_additivePolyComp_flip [PerfectRing κ p] (E : T) (hE : ∀ x : κ, x ^ p ∈ E → x ∈ E) :
    IsEuclideanComposition E (fun a b : κ[X] => additivePolyComp p b a) := by
  refine ⟨fun _ _ _ => (additivePolyComp_assoc p _ _ _).symm, fun _ _ _ => additivePolyComp_add_right p _ _ _,
    fun _ _ _ => additivePolyComp_add_left p _ _ _, additivePolyComp_one_right p, additivePolyComp_one_left p,
    additivePolyComp_zero_right p, fun _ _ h h' => additivePolyComp_ne_zero p h' h, fun _ _ h h' => CoeffsMem.additivePolyComp p h' h,
    fun f b hf hb f0 b0 hd => ?_⟩
  have hE' : ∀ (k : ℕ) (x : κ), x ^ p ^ k ∈ E → x ∈ E := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact fun x hx => ih x (hE _ (by rwa [← pow_mul, ← pow_succ]))
  have hl := leadingCoeff_ne_zero.2 b0
  obtain ⟨c, hc⟩ := (bijective_iterateFrobenius κ p b.natDegree).2
    (f.leadingCoeff / b.leadingCoeff)
  rw [iterateFrobenius_def] at hc
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)] at hc
    exact div_ne_zero (leadingCoeff_ne_zero.2 f0) hl hc.symm
  refine ⟨monomial (f.natDegree - b.natDegree) c, coeffsMem_monomial _ (hE' b.natDegree c
    (hc ▸ div_mem hf.leadingCoeff_mem hb.leadingCoeff_mem)), ?_, ?_⟩
  · rw [natDegree_additivePolyComp p b0 (by simpa using c0), natDegree_monomial_eq _ c0]; omega
  · rw [leadingCoeff_additivePolyComp, leadingCoeff_monomial, hc, mul_div_cancel₀ _ hl]

end EuclideanComposition

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EuclideanComposition
variable {κ : Type*} [Field κ] {T : Type*} [SetLike T κ] [SubfieldClass T κ]
  (p : ℕ) [hp : Fact p.Prime] [CharP κ p] [Infinite κ] (E : T)

variable [PerfectRing κ p] (hE : ∀ x : κ, x ^ p ∈ E → x ∈ E)
include hE

theorem exists_additivePolyComp_divisor_left {f b : κ[X]} (hf : CoeffsMem (E : Set κ) f) (hb : CoeffsMem (E : Set κ) b)
    (b0 : b ≠ 0) : ∃ q r, CoeffsMem (E : Set κ) q ∧ CoeffsMem (E : Set κ) r ∧
      f = additivePolyComp p b q + r ∧ r.degree < b.degree := (isEuclideanComposition_additivePolyComp_flip p E hE).exists_quotient_remainder hb b0 f hf

theorem right_ore_condition_finite {ι : Type*} [Finite ι] (a b : ι → κ[X])
    (ha : ∀ l, CoeffsMem (E : Set κ) (a l)) (hb : ∀ l, CoeffsMem (E : Set κ) (b l)) (b0 : ∀ l, b l ≠ 0) :
    ∃ (u : κ[X]) (Q : ι → κ[X]), CoeffsMem (E : Set κ) u ∧ (∀ l, CoeffsMem (E : Set κ) (Q l)) ∧ u ≠ 0 ∧
      ∀ l, additivePolyComp p (a l) u = additivePolyComp p (b l) (Q l) := (isEuclideanComposition_additivePolyComp_flip p E hE).ore_condition_finite a b ha hb b0

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
