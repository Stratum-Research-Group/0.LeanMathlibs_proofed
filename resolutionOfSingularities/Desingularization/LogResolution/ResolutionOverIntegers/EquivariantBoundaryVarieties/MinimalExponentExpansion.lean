import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHull
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_mem_minimalElements_le {r : ℕ} {E : Set (Fin r → ℕ)} {a : Fin r → ℕ} (ha : a ∈ E) :
    ∃ m ∈ minimalElements E, m ≤ a := by
  obtain ⟨m, ⟨hmE, hma⟩, hmin⟩ := WellFounded.has_min wellFounded_lt {b | b ∈ E ∧ b ≤ a} ⟨a, ha, le_rfl⟩
  refine ⟨m, ⟨hmE, fun b hb hbm => ?_⟩, hma⟩
  by_contra hne
  exact hmin b ⟨hb, hbm.trans hma⟩ (lt_of_le_of_ne hbm hne)

theorem monomial_mem_of_forall_mem {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R) (a : Fin r → ℕ) :
    monomial x a ∈ R := prod_mem fun i _ => R.pow_mem (hx i) _

theorem spanIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') (T : Set K) : spanIn R T ⊆ spanIn R' T :=
  spanIn_subset_of_closed (subset_spanIn R' T) (zero_mem_spanIn _ _) (fun _ hx _ hy => add_mem_spanIn hx hy)
    (fun _ hr _ hx => mul_mem_spanIn (h hr) hx)

theorem exists_expansion_minimalElements {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R) {E : Set (Fin r → ℕ)}
    (s : Finset (Fin r → ℕ)) (hs : (s : Set (Fin r → ℕ)) = minimalElements E) {f : K} (hf : f ∈ monomialIdeal R x E) :
    ∃ c : (Fin r → ℕ) → K, (∀ a, c a ∈ R) ∧ f = ∑ a ∈ s, monomial x a * c a := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨m, hm, hma⟩ := exists_mem_minimalElements_le ha
    have hms : m ∈ s := by rw [← Finset.mem_coe, hs]; exact hm
    refine ⟨fun b => if b = m then monomial x (a - m) else 0, fun b => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact monomial_mem_of_forall_mem hx _
      · exact R.zero_mem
    · rw [Finset.sum_eq_single m]
      · simp only [if_true]; rw [← monomial_add, add_tsub_cancel_of_le hma]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hms h
  | zero => exact ⟨0, fun _ => R.zero_mem, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, hc, rfl⟩ := hy
    obtain ⟨d, hd, rfl⟩ := hz
    exact ⟨c + d, fun a => R.add_mem (hc a) (hd a), by simp [mul_add, Finset.sum_add_distrib]⟩
  | smul t y _ hy =>
    obtain ⟨c, hc, rfl⟩ := hy
    refine ⟨fun a => t * c a, fun a => R.mul_mem t.2 (hc a), ?_⟩
    simp only [Subalgebra.smul_def, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

section
variable {R : Subalgebra k K} {P : Set K}

theorem mem_of_pow_mem_of_isPrime (h1 : (1 : K) ∉ P) (hP : ∀ f ∈ R, ∀ g ∈ R, f * g ∈ P → f ∈ P ∨ g ∈ P) {y : K} (hy : y ∈ R) :
    ∀ n : ℕ, y ^ n ∈ P → y ∈ P
  | 0, h => absurd (by simpa using h) h1
  | n + 1, h => by
    rw [pow_succ] at h
    rcases hP _ (R.pow_mem hy n) _ hy h with h | h
    · exact mem_of_pow_mem_of_isPrime h1 hP hy n h
    · exact h

theorem exists_mem_of_prod_pow_mem (h1 : (1 : K) ∉ P) (hP : ∀ f ∈ R, ∀ g ∈ R, f * g ∈ P → f ∈ P ∨ g ∈ P) {r : ℕ}
    {y : Fin r → K} (hy : ∀ i, y i ∈ R) (n : Fin r → ℕ) (h : ∏ i, y i ^ n i ∈ P) : ∃ i, y i ∈ P := by
  suffices H : ∀ s : Finset (Fin r), ∏ i ∈ s, y i ^ n i ∈ P → ∃ i, y i ∈ P from H _ h
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro h; simp only [Finset.prod_empty] at h; exact absurd h h1
  · intro i s hi ih h
    rw [Finset.prod_insert hi] at h
    rcases hP _ (R.pow_mem (hy i) _) _ (prod_mem fun j _ => R.pow_mem (hy j) _) h with h' | h'
    · exact ⟨i, mem_of_pow_mem_of_isPrime h1 hP (hy i) _ h'⟩
    · exact ih h'

end

section
variable {R R' : Subalgebra k K}

theorem inv_mem_of_isUnitIn {b : K} (h : IsUnitIn R' b) : b⁻¹ ∈ R' := h.2.2

theorem mem_spanIn_of_mem_spanIn_localization (hspan : ∀ {z : K} {T : Set K}, z ∈ spanIn R' T → ∃ b ∈ R, IsUnitIn R' b ∧ b * z ∈ spanIn R T)
    {T : Set K} (hP : ∀ f ∈ R, ∀ g ∈ R, f * g ∈ spanIn R T → f ∈ spanIn R T ∨ g ∈ spanIn R T)
    (hTn : ∀ b, IsUnitIn R' b → b ∉ spanIn R T) {h : K} (hh : h ∈ R) (h' : h ∈ spanIn R' T) : h ∈ spanIn R T := by
  obtain ⟨b, hb, hbu, hbh⟩ := hspan h'
  rcases hP b hb h hh hbh with h1 | h1
  · exact absurd h1 (hTn b hbu)
  · exact h1

theorem spanIn_prime_of_localization (hle : R ≤ R') (hloc : ∀ z ∈ R', ∃ a ∈ R, ∃ b ∈ R, IsUnitIn R' b ∧ z = a / b)
    (hspan : ∀ {z : K} {T : Set K}, z ∈ spanIn R' T → ∃ b ∈ R, IsUnitIn R' b ∧ b * z ∈ spanIn R T)
    {T : Set K} (hP : ∀ f ∈ R, ∀ g ∈ R, f * g ∈ spanIn R T → f ∈ spanIn R T ∨ g ∈ spanIn R T)
    (hTn : ∀ b, IsUnitIn R' b → b ∉ spanIn R T) :
    ∀ f ∈ R', ∀ g ∈ R', f * g ∈ spanIn R' T → f ∈ spanIn R' T ∨ g ∈ spanIn R' T := by
  intro f hf g hg hfg
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := hloc f hf
  obtain ⟨b, hb, t, ht, htu, rfl⟩ := hloc g hg
  have hab : a * b ∈ spanIn R' T := by
    have := mul_mem_spanIn (R'.mul_mem hsu.1 htu.1) hfg
    have e : s * t * (a / s * (b / t)) = a * b := by field_simp [hsu.2.1, htu.2.1]
    rwa [e] at this
  rcases hP a ha b hb (mem_spanIn_of_mem_spanIn_localization hspan hP hTn (R.mul_mem ha hb) hab) with h | h
  · left
    have := mul_mem_spanIn (inv_mem_of_isUnitIn hsu) (spanIn_subset_of_le hle T h)
    rwa [div_eq_mul_inv, mul_comm]
  · right
    have := mul_mem_spanIn (inv_mem_of_isUnitIn htu) (spanIn_subset_of_le hle T h)
    rwa [div_eq_mul_inv, mul_comm]

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
