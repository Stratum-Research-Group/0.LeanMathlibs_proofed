import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.QuasiRegularSequence
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → A)

def monomialIdeal (E : Set (ι → ℕ)) : Ideal A := Ideal.span (monomial x '' E)
def IsUpperSet (E : Set (ι → ℕ)) : Prop := ∀ a ∈ E, ∀ b, a ≤ b → b ∈ E

theorem supportedIn_univ (a : ι → ℕ) : SupportedIn Finset.univ a := fun i hi => absurd (Finset.mem_univ i) hi

theorem monomialIdeal_mono {E F : Set (ι → ℕ)} (h : E ⊆ F) : monomialIdeal x E ≤ monomialIdeal x F :=
  Ideal.span_mono (Set.image_mono h)

theorem monomial_mem_monomialIdeal {E : Set (ι → ℕ)} {a : ι → ℕ} (ha : a ∈ E) : monomial x a ∈ monomialIdeal x E :=
  Ideal.subset_span ⟨a, ha, rfl⟩

theorem monomialIdeal_le_monomialDegreeIdeal (E : Set (ι → ℕ)) (n : ℕ) : monomialIdeal x (E ∩ {a | n ≤ totalDegree a}) ≤ monomialDegreeIdeal x Finset.univ n := by
  unfold monomialIdeal monomialDegreeIdeal
  apply Ideal.span_mono
  rintro _ ⟨a, ⟨_, h⟩, rfl⟩
  exact ⟨a, ⟨supportedIn_univ a, h⟩, rfl⟩

theorem monomial_mul_mem_monomialIdeal_inter_totalDegree {E : Set (ι → ℕ)} (hE : IsUpperSet E) {a : ι → ℕ} (ha : a ∈ E) {m : ℕ} {g : A}
    (hg : g ∈ monomialDegreeIdeal x Finset.univ m) : monomial x a * g ∈ monomialIdeal x (E ∩ {b | m + totalDegree a ≤ totalDegree b}) := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, ⟨_, hbm⟩, rfl⟩ := hy
    rw [← monomial_add]
    refine monomial_mem_monomialIdeal x ⟨hE a ha _ (by intro i; simp), ?_⟩
    show m + totalDegree a ≤ totalDegree (a + b)
    rw [totalDegree_add]
    omega
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hy

theorem monomial_mul_mem_monomialIdeal_of_mem_preimage_add {E : Set (ι → ℕ)} (b : ι → ℕ) {g : A} (hg : g ∈ monomialIdeal x {a | a + b ∈ E}) : monomial x b * g ∈ monomialIdeal x E := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    rw [← monomial_add, add_comm]
    exact monomial_mem_monomialIdeal x ha
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hy

theorem exists_sum_monomial_add_of_mem_monomialIdeal {E : Set (ι → ℕ)} {n : ℕ} {g : A} (hg : g ∈ monomialIdeal x (E ∩ {a | n ≤ totalDegree a})) :
    ∃ T : Finset (ι → ℕ), (∀ a ∈ T, a ∈ E ∧ totalDegree a = n) ∧ ∃ c : (ι → ℕ) → A,
      ∃ v ∈ monomialIdeal x (E ∩ {a | n + 1 ≤ totalDegree a}), g = ∑ a ∈ T, monomial x a * c a + v := by
  have hle : monomialIdeal x (E ∩ {a | n ≤ totalDegree a}) ≤
      Ideal.span (monomial x '' (E ∩ {a | totalDegree a = n})) ⊔ monomialIdeal x (E ∩ {a | n + 1 ≤ totalDegree a}) := by
    unfold monomialIdeal
    rw [Ideal.span_le]
    rintro _ ⟨a, ⟨ha, hn⟩, rfl⟩
    rcases Nat.eq_or_lt_of_le (show n ≤ totalDegree a from hn) with h | h
    · exact Submodule.mem_sup_left (Ideal.subset_span ⟨a, ⟨ha, h.symm⟩, rfl⟩)
    · exact Submodule.mem_sup_right (Ideal.subset_span ⟨a, ⟨ha, h⟩, rfl⟩)
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hle hg)
  obtain ⟨T, hT, c, rfl⟩ := exists_finset_sum_of_mem_span_monomial x hu
  exact ⟨T, fun a ha => hT ha, c, v, hv, rfl⟩

variable (hQ : IsQuasiRegular x ⊥ Finset.univ)
include hQ

theorem coeff_mem_monomialDegreeIdeal_one_of_sum_mem_succ {n : ℕ} {T : Finset (ι → ℕ)} {c : (ι → ℕ) → A} (hT : ∀ a ∈ T, totalDegree a = n)
    (hs : ∑ a ∈ T, monomial x a * c a ∈ monomialDegreeIdeal x Finset.univ (n + 1)) : ∀ a ∈ T, c a ∈ monomialDegreeIdeal x Finset.univ 1 := by
  intro a ha
  have := hQ n T c (fun a ha => ⟨supportedIn_univ a, hT a ha⟩) (by rw [bot_sup_eq]; exact hs) a ha
  rwa [bot_sup_eq] at this

theorem mem_monomialIdeal_inter_of_mem_monomialDegreeIdeal {E : Set (ι → ℕ)} (hE : IsUpperSet E) : ∀ (n : ℕ) {g : A}, g ∈ monomialIdeal x E → g ∈ monomialDegreeIdeal x Finset.univ n →
    g ∈ monomialIdeal x (E ∩ {a | n ≤ totalDegree a}) := by
  intro n
  induction n with
  | zero =>
    intro g hg _
    exact monomialIdeal_mono x (show E ⊆ E ∩ {a | 0 ≤ totalDegree a} from fun a ha => ⟨ha, Nat.zero_le _⟩) hg
  | succ n ih =>
    intro g hg hgn
    obtain ⟨T, hT, c, v, hv, rfl⟩ := exists_sum_monomial_add_of_mem_monomialIdeal x (ih hg (monomialDegreeIdeal_le_of_subset_of_le x le_rfl (Nat.le_succ n) hgn))
    have hs : ∑ a ∈ T, monomial x a * c a ∈ monomialDegreeIdeal x Finset.univ (n + 1) := by
      have : ∑ a ∈ T, monomial x a * c a = (∑ a ∈ T, monomial x a * c a + v) - v := by ring
      rw [this]
      exact sub_mem hgn (monomialIdeal_le_monomialDegreeIdeal x E _ hv)
    have hc := coeff_mem_monomialDegreeIdeal_one_of_sum_mem_succ x hQ (fun a ha => (hT a ha).2) hs
    refine add_mem (Submodule.sum_mem _ fun a ha => ?_) hv
    have := monomial_mul_mem_monomialIdeal_inter_totalDegree x hE (hT a ha).1 (hc a ha)
    rwa [(hT a ha).2, add_comm] at this

theorem coeff_mem_monomialDegreeIdeal_one_of_notMem_of_sum_mem {E : Set (ι → ℕ)} (hE : IsUpperSet E) {n : ℕ} {T : Finset (ι → ℕ)} {c : (ι → ℕ) → A}
    (hT : ∀ a ∈ T, totalDegree a = n) (hs : ∑ a ∈ T, monomial x a * c a ∈ monomialIdeal x E ⊔ monomialDegreeIdeal x Finset.univ (n + 1)) :
    ∀ a ∈ T, a ∉ E → c a ∈ monomialDegreeIdeal x Finset.univ 1 := by
  classical
  obtain ⟨m, hm, d, hd, hmd⟩ := Submodule.mem_sup.mp hs
  have hsn : ∑ a ∈ T, monomial x a * c a ∈ monomialDegreeIdeal x Finset.univ n :=
    sum_monomial_mul_mem_monomialDegreeIdeal x T c fun a ha => ⟨supportedIn_univ a, hT a ha⟩
  have hmn : m ∈ monomialDegreeIdeal x Finset.univ n := by
    have : m = ∑ a ∈ T, monomial x a * c a - d := by rw [← hmd]; ring
    rw [this]
    exact sub_mem hsn (monomialDegreeIdeal_le_of_subset_of_le x le_rfl (Nat.le_succ n) hd)
  obtain ⟨T', hT', c', v, hv, rfl⟩ := exists_sum_monomial_add_of_mem_monomialIdeal x (mem_monomialIdeal_inter_of_mem_monomialDegreeIdeal x hQ hE n hm hmn)
  set e : (ι → ℕ) → A := fun a => (if a ∈ T then c a else 0) - (if a ∈ T' then c' a else 0) with he
  have hsum : ∑ a ∈ T ∪ T', monomial x a * e a = ∑ a ∈ T, monomial x a * c a - ∑ a ∈ T', monomial x a * c' a := by
    simp only [he, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
  have hz : ∑ a ∈ T ∪ T', monomial x a * e a ∈ monomialDegreeIdeal x Finset.univ (n + 1) := by
    rw [hsum]
    have : ∑ a ∈ T, monomial x a * c a - ∑ a ∈ T', monomial x a * c' a = d + v := by rw [← hmd]; ring
    rw [this]
    exact add_mem hd (monomialIdeal_le_monomialDegreeIdeal x E _ hv)
  have hc := coeff_mem_monomialDegreeIdeal_one_of_sum_mem_succ x hQ (n := n) (T := T ∪ T') (c := e) (fun a ha => by
    rcases Finset.mem_union.mp ha with h | h
    · exact hT a h
    · exact (hT' a h).2) hz
  intro a ha haE
  have haT' : a ∉ T' := fun h => haE (hT' a h).1
  have := hc a (Finset.mem_union_left _ ha)
  simpa [he, ha, haT'] using this

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal
