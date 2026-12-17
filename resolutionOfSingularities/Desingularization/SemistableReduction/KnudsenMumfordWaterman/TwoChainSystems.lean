import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision

namespace Desingularization.SemistableReduction.RationalConeComplexes.IntegralCombinations

def intSubring : Subring ℚ := (Int.castRingHom ℚ).range

theorem isIntegerRat_iff_mem_intSubring {q : ℚ} : IsIntegerRat q ↔ q ∈ intSubring := by
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk]; simp⟩

theorem eq_zero_or_one_of_mem_intSubring {q : ℚ} (hq : q ∈ intSubring) (h0 : 0 ≤ q) (h1 : q ≤ 1) : q = 0 ∨ q = 1 := by
  obtain ⟨k, rfl⟩ := isIntegerRat_iff_mem_intSubring.2 hq
  have a0 : (0 : ℤ) ≤ k := by exact_mod_cast h0
  have a1 : k ≤ 1 := by exact_mod_cast h1
  interval_cases k <;> simp

variable {β ι : Type*} [DecidableEq β]

def PointwiseLe (f : β → ι → ℚ) (q q' : β) : Prop := ∀ s, f q s ≤ f q' s

def StepAtMostOne (f : β → ι → ℚ) (q q' : β) : Prop := ∀ s, f q s ≤ f q' s ∧ f q' s ≤ f q s + 1

def ConstantOn (P : Finset β) (f : β → ι → ℚ) (t : ι) : Prop := ∀ q ∈ P, ∀ q' ∈ P, f q t = f q' t

structure TwoChainSystem (P0 P1 : Finset β) (f : β → ι → ℚ) : Prop where
  disj : Disjoint P0 P1
  ch0 : ∀ q ∈ P0, ∀ q' ∈ P0, StepAtMostOne f q q' ∨ StepAtMostOne f q' q
  ch1 : ∀ q ∈ P1, ∀ q' ∈ P1, StepAtMostOne f q q' ∨ StepAtMostOne f q' q
  fint : ∀ q ∈ P0 ∪ P1, ∀ s, f q s ∈ intSubring
  inj : ∀ d : β → ℚ, ∑ q ∈ P0, d q = 0 → ∑ q ∈ P1, d q = 0 →
    (∀ s, ∑ q ∈ P0, d q * f q s + ∑ q ∈ P1, d q * f q s = 0) → ∀ q ∈ P0 ∪ P1, d q = 0

variable {P0 P1 : Finset β} {f : β → ι → ℚ}

theorem TwoChainSystem.symm (h : TwoChainSystem P0 P1 f) : TwoChainSystem P1 P0 f :=
  ⟨h.disj.symm, h.ch1, h.ch0, fun q hq s => h.fint q (by rw [Finset.union_comm]; exact hq) s,
   fun d h0 h1 hs q hq => h.inj d h1 h0 (fun s => by rw [add_comm]; exact hs s) q
     (by rw [Finset.union_comm]; exact hq)⟩

theorem exists_rel_all_of_trans_of_total (Rl : β → β → Prop) (htr : ∀ a b c, Rl a b → Rl b c → Rl a c) :
    ∀ P : Finset β, P.Nonempty → (∀ q ∈ P, ∀ q' ∈ P, Rl q q' ∨ Rl q' q) → ∃ m ∈ P, ∀ q ∈ P, Rl m q := by
  intro P
  induction P using Finset.induction_on with
  | empty => intro h; simp at h
  | insert a s ha ih =>
    intro _ htot
    have hrefl : Rl a a := by
      rcases htot a (Finset.mem_insert_self a s) a (Finset.mem_insert_self a s) with h | h <;> exact h
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      exact ⟨a, Finset.mem_insert_self a ∅, fun q hq => by
        rw [Finset.mem_insert] at hq
        rcases hq with rfl | hq
        · exact hrefl
        · simp at hq⟩
    · obtain ⟨m, hm, hmq⟩ := ih hs (fun q hq q' hq' =>
        htot q (Finset.mem_insert_of_mem hq) q' (Finset.mem_insert_of_mem hq'))
      rcases htot a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm) with h | h
      · refine ⟨a, Finset.mem_insert_self a s, fun q hq => ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact hrefl
        · exact htr _ _ _ h (hmq q hq)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun q hq => ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact h
        · exact hmq q hq

theorem StepAtMostOne.pointwiseLe {q q' : β} (h : StepAtMostOne f q q') : PointwiseLe f q q' := fun s => (h s).1

theorem exists_pointwiseLe_least (hch : ∀ q ∈ P0, ∀ q' ∈ P0, StepAtMostOne f q q' ∨ StepAtMostOne f q' q) (hne : P0.Nonempty) :
    ∃ m ∈ P0, ∀ q ∈ P0, PointwiseLe f m q :=
  exists_rel_all_of_trans_of_total (PointwiseLe f) (fun _ _ _ h1 h2 s => (h1 s).trans (h2 s)) P0 hne
    (fun q hq q' hq' => (hch q hq q' hq').imp StepAtMostOne.pointwiseLe StepAtMostOne.pointwiseLe)

theorem exists_pointwiseLe_greatest (hch : ∀ q ∈ P0, ∀ q' ∈ P0, StepAtMostOne f q q' ∨ StepAtMostOne f q' q) (hne : P0.Nonempty) :
    ∃ m ∈ P0, ∀ q ∈ P0, PointwiseLe f q m :=
  exists_rel_all_of_trans_of_total (fun a b => PointwiseLe f b a) (fun _ _ _ h1 h2 s => (h2 s).trans (h1 s)) P0 hne
    (fun q hq q' hq' => (hch q hq q' hq').symm.imp StepAtMostOne.pointwiseLe StepAtMostOne.pointwiseLe)

theorem stepAtMostOne_of_pointwiseLe (hch : ∀ q ∈ P0, ∀ q' ∈ P0, StepAtMostOne f q q' ∨ StepAtMostOne f q' q) {q q' : β} (hq : q ∈ P0)
    (hq' : q' ∈ P0) (hle : PointwiseLe f q q') : StepAtMostOne f q q' := by
  rcases hch q hq q' hq' with h | h
  · exact h
  · intro s
    have := (h s).1
    have := hle s
    constructor <;> linarith

theorem TwoChainSystem.false_of_ne_of_values_eq (h : TwoChainSystem P0 P1 f) {q q' : β} (hq : q ∈ P0) (hq' : q' ∈ P0) (hne : q ≠ q')
    (heq : ∀ s, f q s = f q' s) : False := by
  have h1 : q ∉ P1 := Finset.disjoint_left.1 h.disj hq
  have h1' : q' ∉ P1 := Finset.disjoint_left.1 h.disj hq'
  have := h.inj (fun x => (if x = q then 1 else 0) - (if x = q' then 1 else 0))
    (by simp [Finset.sum_sub_distrib, hq, hq'])
    (by simp [Finset.sum_sub_distrib, h1, h1'])
    (fun s => by simp [sub_mul, Finset.sum_sub_distrib, ite_mul, hq, hq', h1, h1', heq s])
    q (Finset.mem_union_left _ hq)
  simp [hne] at this

theorem sum_mul_mem_intSubring_of_constantOn {P : Finset β} {c : β → ℚ} {t : ι} (hP : ConstantOn P f t) (hc : ∑ q ∈ P, c q ∈ intSubring)
    (hf : ∀ q ∈ P, f q t ∈ intSubring) : ∑ q ∈ P, c q * f q t ∈ intSubring := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨q0, hq0⟩
  · simp only [Finset.sum_empty]; exact zero_mem _
  · rw [Finset.sum_congr rfl (fun q hq => by rw [hP q hq q0 hq0]), ← Finset.sum_mul]
    exact mul_mem hc (hf q0 hq0)

end Desingularization.SemistableReduction.RationalConeComplexes.IntegralCombinations
