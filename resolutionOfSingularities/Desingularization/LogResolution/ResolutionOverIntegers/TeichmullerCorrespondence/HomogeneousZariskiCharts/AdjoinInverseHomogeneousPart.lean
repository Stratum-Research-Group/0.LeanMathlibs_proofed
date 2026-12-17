import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorProductCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ}

def homogeneousPart (G : TorusGrading Λ K j) (P : Submodule Λ K) : Submodule Λ K := ⨆ l, G.pc l ⊓ P

theorem eq_zero_of_sum_eq_zero_of_mem_piece (G : TorusGrading Λ K j) (u : Finset (Fin j → ℤ)) (e : (Fin j → ℤ) → K)
    (he : ∀ l ∈ u, e l ∈ G.pc l) (hs0 : ∑ l ∈ u, e l = 0) : ∀ l ∈ u, e l = 0 := by
  classical
  intro l hl
  have h1 : e l = -∑ m ∈ u.erase l, e m := by
    rw [← Finset.add_sum_erase u e hl] at hs0
    exact eq_neg_of_add_eq_zero_left hs0
  have h2 : e l ∈ ⨆ (m) (_ : m ≠ l), G.pc m := by
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm => ?_)
    have hml : m ≠ l := Finset.ne_of_mem_erase hm
    exact (le_iSup₂ (f := fun m (_ : m ≠ l) => G.pc m) m hml) (he m (Finset.mem_of_mem_erase hm))
  exact Submodule.disjoint_def.mp (G.indep l) _ (he l hl) h2

theorem exists_homogeneous_decomposition_of_mem_homogeneousPart (G : TorusGrading Λ K j) {P : Submodule Λ K} {x : K} (hx : x ∈ homogeneousPart G P) :
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ P) ∧
      (∀ l ∉ s, c l = 0) ∧ x = ∑ l ∈ s, c l := by
  unfold homogeneousPart at hx
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp hx
  exact ⟨f.support, f, fun l => Submodule.mem_inf.mp (hf l),
    fun l hl => Finsupp.notMem_support_iff.mp hl, rfl⟩

theorem mem_of_sum_mem_of_le_homogeneousPart (G : TorusGrading Λ K j) {N : Submodule Λ K} (hN : N ≤ homogeneousPart G N)
    (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) (hc : ∀ l, c l ∈ G.pc l)
    (hy : (∑ l ∈ s, c l) ∈ N) : ∀ l ∈ s, c l ∈ N := by
  classical
  obtain ⟨t, d, hd, hd0, hsum⟩ := exists_homogeneous_decomposition_of_mem_homogeneousPart G (hN hy)
  have key := eq_zero_of_sum_eq_zero_of_mem_piece G (s ∪ t) (fun l => (if l ∈ s then c l else 0) - d l)
    (fun l _ => Submodule.sub_mem _ (by split_ifs; exact hc l; exact Submodule.zero_mem _) (hd l).1)
    (by
      have h2 : ∑ l ∈ s ∪ t, d l = ∑ l ∈ t, d l :=
        (Finset.sum_subset Finset.subset_union_right fun l _ hl => hd0 l hl).symm
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.union_inter_cancel_left, h2, ← hsum,
        sub_self])
  intro l hl
  have := key l (Finset.mem_union_left _ hl)
  simp only [hl, if_true, sub_eq_zero] at this
  rw [this]; exact (hd l).2

theorem pow_mem_piece (G : TorusGrading Λ K j) {s : K} {l : Fin j → ℤ} (hs : s ∈ G.pc l) (n : ℕ) : s ^ n ∈ G.pc (n • l) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hs

theorem le_localizationAt (A : Subalgebra Λ K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra Λ K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra Λ K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap Λ A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem inv_mem_localizationAt {A : Subalgebra Λ K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K)⁻¹ ∈ localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem not_mem_of_inv_mem_localizationAt {A : Subalgebra Λ K} {p : Ideal A} (hp : p.IsPrime) {x : K} (hx : x ∈ A) (hx0 : x ≠ 0)
    (hi : x⁻¹ ∈ localizationAt A p) : (⟨x, hx⟩ : A) ∉ p := by
  intro hxp
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 hi
  apply hb
  have : b = ⟨x, hx⟩ * a := Subtype.ext (by
    push_cast
    have hb0 := coe_ne_zero_of_not_mem hb
    field_simp at e
    rw [e])
  rw [this]; exact p.mul_mem_right _ hxp

theorem le_adjoinInverse (A : Subalgebra Λ K) (h : K) : A ≤ adjoinInverse A h := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_adjoinInverse (A : Subalgebra Λ K) (h : K) : h⁻¹ ∈ adjoinInverse A h := Algebra.subset_adjoin (Or.inr rfl)

theorem exists_pow_mul_mem_of_mem_adjoinInverse {A : Subalgebra Λ K} {h x : K} (hh : h ∈ A) (hh0 : h ≠ 0) (hx : x ∈ adjoinInverse A h) :
    ∃ n : ℕ, h ^ n * x ∈ A := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hh0]; exact one_mem _⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨n, hn⟩ := a; obtain ⟨m, hm⟩ := b
    refine ⟨n + m, ?_⟩
    have : h ^ (n + m) * (x + y) = h ^ m * (h ^ n * x) + h ^ n * (h ^ m * y) := by ring
    rw [this]; exact add_mem (mul_mem (pow_mem hh _) hn) (mul_mem (pow_mem hh _) hm)
  | mul x y _ _ a b =>
    obtain ⟨n, hn⟩ := a; obtain ⟨m, hm⟩ := b
    refine ⟨n + m, ?_⟩
    have : h ^ (n + m) * (x * y) = (h ^ n * x) * (h ^ m * y) := by ring
    rw [this]; exact mul_mem hn hm

theorem adjoinInverse_le_adjoinInverse_mul_of_mem_right {A : Subalgebra Λ K} {s t : K} (ht : t ∈ A) (hst : s * t ≠ 0) :
    adjoinInverse A s ≤ adjoinInverse A (s * t) := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | hx)
  · exact le_adjoinInverse A _ hx
  · rw [Set.mem_singleton_iff] at hx; subst hx
    have ht0 : t ≠ 0 := right_ne_zero_of_mul hst
    have hs0 : s ≠ 0 := left_ne_zero_of_mul hst
    have : s⁻¹ = t * (s * t)⁻¹ := by field_simp
    rw [this]; exact mul_mem (le_adjoinInverse A _ ht) (inv_mem_adjoinInverse A _)

theorem adjoinInverse_le_adjoinInverse_mul_of_mem_left {A : Subalgebra Λ K} {s t : K} (hs : s ∈ A) (hst : s * t ≠ 0) :
    adjoinInverse A t ≤ adjoinInverse A (s * t) := by
  rw [mul_comm s t]; exact adjoinInverse_le_adjoinInverse_mul_of_mem_right hs (by rwa [mul_comm])

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside
