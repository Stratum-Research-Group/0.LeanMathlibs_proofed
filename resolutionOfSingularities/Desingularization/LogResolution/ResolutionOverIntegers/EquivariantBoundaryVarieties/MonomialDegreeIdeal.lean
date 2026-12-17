import Mathlib

open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]

def monomial (x : ι → A) (a : ι → ℕ) : A := ∏ i, x i ^ a i

def totalDegree (a : ι → ℕ) : ℕ := ∑ i, a i

def SupportedIn (V : Finset ι) (a : ι → ℕ) : Prop := ∀ i, i ∉ V → a i = 0

def monomialDegreeIdeal (x : ι → A) (V : Finset ι) (n : ℕ) : Ideal A := Ideal.span (monomial x '' {a | SupportedIn V a ∧ n ≤ totalDegree a})

def NonZeroDivisorCondition (x : ι → A) (J : Ideal A) (V : Finset ι) : Prop :=
  ∀ S ⊆ V, ∀ i ∈ V, i ∉ S → ∀ g, x i * g ∈ J ⊔ monomialDegreeIdeal x S 1 → g ∈ J ⊔ monomialDegreeIdeal x S 1

def IsQuasiRegular (x : ι → A) (J : Ideal A) (V : Finset ι) : Prop :=
  ∀ n (T : Finset (ι → ℕ)) (c : (ι → ℕ) → A), (∀ a ∈ T, SupportedIn V a ∧ totalDegree a = n) →
    ∑ a ∈ T, monomial x a * c a ∈ J ⊔ monomialDegreeIdeal x V (n + 1) → ∀ a ∈ T, c a ∈ J ⊔ monomialDegreeIdeal x V 1

variable (x : ι → A)

theorem monomial_add (a b : ι → ℕ) : monomial x (a + b) = monomial x a * monomial x b := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

theorem monomial_zero : monomial x 0 = 1 := by simp [monomial]

theorem monomial_single (t : ι) : monomial x (Pi.single t 1) = x t := by
  unfold monomial
  rw [Finset.prod_eq_single t]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem totalDegree_add (a b : ι → ℕ) : totalDegree (a + b) = totalDegree a + totalDegree b := by
  simp [totalDegree, Finset.sum_add_distrib]

theorem totalDegree_single (t : ι) : totalDegree (Pi.single t 1 : ι → ℕ) = 1 := by
  unfold totalDegree
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem eq_zero_of_totalDegree_eq_zero {a : ι → ℕ} (h : totalDegree a = 0) : a = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  simpa using this

theorem sub_single_add_single {a : ι → ℕ} {t : ι} (h : a t ≠ 0) : a - Pi.single t 1 + Pi.single t 1 = a := by
  funext i
  by_cases hi : i = t
  · subst hi; simp; omega
  · simp [Pi.single_apply, hi]

theorem monomial_eq_mul_monomial_sub_single {a : ι → ℕ} {t : ι} (h : a t ≠ 0) : monomial x a = x t * monomial x (a - Pi.single t 1) := by
  conv_lhs => rw [← sub_single_add_single h]
  rw [monomial_add, monomial_single, mul_comm]

theorem totalDegree_sub_single_add_one {a : ι → ℕ} {t : ι} (h : a t ≠ 0) : totalDegree (a - Pi.single t 1) + 1 = totalDegree a := by
  conv_rhs => rw [← sub_single_add_single h]
  rw [totalDegree_add, totalDegree_single]

theorem supportedIn_add {V : Finset ι} {a b : ι → ℕ} (ha : SupportedIn V a) (hb : SupportedIn V b) : SupportedIn V (a + b) := by
  intro i hi; simp [ha i hi, hb i hi]

theorem supportedIn_mono {V W : Finset ι} (h : V ⊆ W) {a : ι → ℕ} (ha : SupportedIn V a) : SupportedIn W a :=
  fun i hi => ha i (fun h' => hi (h h'))

theorem supportedIn_sub_single {V : Finset ι} {a : ι → ℕ} (ha : SupportedIn V a) (t : ι) : SupportedIn V (a - Pi.single t 1) := by
  intro i hi; simp [ha i hi]

theorem supportedIn_single {V : Finset ι} {t : ι} (ht : t ∈ V) : SupportedIn V (Pi.single t 1) := by
  intro i hi
  have : i ≠ t := fun h => hi (h ▸ ht)
  simp [Pi.single_apply, this]

theorem monomial_mem_monomialDegreeIdeal {V : Finset ι} {n : ℕ} {a : ι → ℕ} (ha : SupportedIn V a) (hn : n ≤ totalDegree a) : monomial x a ∈ monomialDegreeIdeal x V n :=
  Ideal.subset_span ⟨a, ⟨ha, hn⟩, rfl⟩

theorem monomialDegreeIdeal_le_of_subset_of_le {V W : Finset ι} {n m : ℕ} (hVW : V ⊆ W) (hnm : m ≤ n) : monomialDegreeIdeal x V n ≤ monomialDegreeIdeal x W m := by
  unfold monomialDegreeIdeal
  apply Ideal.span_mono
  rintro _ ⟨a, ⟨ha, hn⟩, rfl⟩
  exact ⟨a, ⟨supportedIn_mono hVW ha, le_trans hnm hn⟩, rfl⟩

theorem monomialDegreeIdeal_zero (V : Finset ι) : monomialDegreeIdeal x V 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← monomial_zero x]
  exact monomial_mem_monomialDegreeIdeal x (fun _ _ => rfl) (Nat.zero_le _)

theorem monomial_mul_mem_monomialDegreeIdeal {V : Finset ι} {a : ι → ℕ} (ha : SupportedIn V a) {m : ℕ} {g : A} (hg : g ∈ monomialDegreeIdeal x V m) :
    monomial x a * g ∈ monomialDegreeIdeal x V (m + totalDegree a) := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, ⟨hb, hbm⟩, rfl⟩ := hy
    rw [← monomial_add]
    exact monomial_mem_monomialDegreeIdeal x (supportedIn_add ha hb) (by rw [totalDegree_add]; omega)
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hy

theorem monomial_mul_mem_sup_monomialDegreeIdeal {J : Ideal A} {V : Finset ι} {a : ι → ℕ} (ha : SupportedIn V a) {m : ℕ} {g : A}
    (hg : g ∈ J ⊔ monomialDegreeIdeal x V m) : monomial x a * g ∈ J ⊔ monomialDegreeIdeal x V (m + totalDegree a) := by
  obtain ⟨j, hj, d, hd, rfl⟩ := Submodule.mem_sup.mp hg
  rw [mul_add]
  exact add_mem (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ hj))
    (Submodule.mem_sup_right (monomial_mul_mem_monomialDegreeIdeal x ha hd))

theorem exists_finset_sum_of_mem_span_monomial {s : Set (ι → ℕ)} {g : A} (hg : g ∈ Ideal.span (monomial x '' s)) :
    ∃ T : Finset (ι → ℕ), (↑T ⊆ s) ∧ ∃ c : (ι → ℕ) → A, g = ∑ a ∈ T, monomial x a * c a := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination A).mp hg
  refine ⟨l.support, hl, l, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul, mul_comm]

theorem exists_sum_monomial_add_of_mem_sup_monomialDegreeIdeal {J : Ideal A} {V : Finset ι} {n : ℕ} {g : A} (hg : g ∈ J ⊔ monomialDegreeIdeal x V n) :
    ∃ j ∈ J, ∃ T : Finset (ι → ℕ), (∀ a ∈ T, SupportedIn V a ∧ totalDegree a = n) ∧ ∃ c : (ι → ℕ) → A,
      ∃ d ∈ monomialDegreeIdeal x V (n + 1), g = j + ∑ a ∈ T, monomial x a * c a + d := by
  obtain ⟨j, hj, e, he, rfl⟩ := Submodule.mem_sup.mp hg
  have hle : monomialDegreeIdeal x V n ≤ Ideal.span (monomial x '' {a | SupportedIn V a ∧ totalDegree a = n}) ⊔ monomialDegreeIdeal x V (n + 1) := by
    unfold monomialDegreeIdeal
    rw [Ideal.span_le]
    rintro _ ⟨a, ⟨ha, hn⟩, rfl⟩
    rcases Nat.eq_or_lt_of_le hn with h | h
    · exact Submodule.mem_sup_left (Ideal.subset_span ⟨a, ⟨ha, h.symm⟩, rfl⟩)
    · exact Submodule.mem_sup_right (Ideal.subset_span ⟨a, ⟨ha, h⟩, rfl⟩)
  obtain ⟨u, hu, d, hd, rfl⟩ := Submodule.mem_sup.mp (hle he)
  obtain ⟨T, hT, c, rfl⟩ := exists_finset_sum_of_mem_span_monomial x hu
  exact ⟨j, hj, T, fun a ha => hT ha, c, d, hd, by ring⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal
