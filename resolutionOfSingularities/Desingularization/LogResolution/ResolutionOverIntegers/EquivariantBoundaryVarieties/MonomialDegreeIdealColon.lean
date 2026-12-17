import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialDegreeIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → A)

theorem nonZeroDivisorCondition_of_subset {J : Ideal A} {V V' : Finset ι} (h : NonZeroDivisorCondition x J V) (hV : V' ⊆ V) : NonZeroDivisorCondition x J V' :=
  fun S hS i hi hiS g hg => h S (hS.trans hV) i (hV hi) hiS g hg

theorem monomialDegreeIdeal_one (S : Finset ι) : monomialDegreeIdeal x S 1 = Ideal.span (x '' ↑S) := by
  apply le_antisymm
  · unfold monomialDegreeIdeal; rw [Ideal.span_le]
    rintro _ ⟨a, ⟨ha, hn⟩, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h; push Not at h
      have : totalDegree a = 0 := by simp [totalDegree, h]
      omega
    have hiS : i ∈ S := by by_contra h'; exact hi (ha i h')
    rw [SetLike.mem_coe, monomial_eq_mul_monomial_sub_single x hi]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hiS, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, ← monomial_single x i]
    exact monomial_mem_monomialDegreeIdeal x (supportedIn_single hi) (by rw [totalDegree_single])

theorem exists_add_mul_of_mem_monomialDegreeIdeal_insert {t : ι} {V' : Finset ι} {n : ℕ} {g : A} (hg : g ∈ monomialDegreeIdeal x (insert t V') (n + 1)) :
    ∃ p ∈ monomialDegreeIdeal x V' (n + 1), ∃ q ∈ monomialDegreeIdeal x (insert t V') n, g = p + x t * q := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ⟨ha, hn⟩, rfl⟩ := hy
    by_cases hat : a t = 0
    · refine ⟨monomial x a, monomial_mem_monomialDegreeIdeal x ?_ hn, 0, zero_mem _, by simp⟩
      intro i hi
      by_cases hit : i = t
      · rw [hit]; exact hat
      · exact ha i (by simp [hit, hi])
    · refine ⟨0, zero_mem _, monomial x (a - Pi.single t 1), monomial_mem_monomialDegreeIdeal x (supportedIn_sub_single ha t) ?_,
        by rw [monomial_eq_mul_monomial_sub_single x hat]; simp⟩
      have := totalDegree_sub_single_add_one hat; omega
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨p, hp, q, hq, rfl⟩ := hy
    obtain ⟨p', hp', q', hq', rfl⟩ := hz
    exact ⟨p + p', add_mem hp hp', q + q', add_mem hq hq', by ring⟩
  | smul r y _ hy =>
    obtain ⟨p, hp, q, hq, rfl⟩ := hy
    exact ⟨r * p, Ideal.mul_mem_left _ _ hp, r * q, Ideal.mul_mem_left _ _ hq, by rw [smul_eq_mul]; ring⟩

theorem sum_monomial_mul_mem_sup_monomialDegreeIdeal_succ {J : Ideal A} {V : Finset ι} {n : ℕ} (T : Finset (ι → ℕ)) (c : (ι → ℕ) → A)
    (hT : ∀ a ∈ T, SupportedIn V a ∧ totalDegree a = n) (hc : ∀ a ∈ T, c a ∈ J ⊔ monomialDegreeIdeal x V 1) :
    ∑ a ∈ T, monomial x a * c a ∈ J ⊔ monomialDegreeIdeal x V (n + 1) := by
  refine Submodule.sum_mem _ fun a ha => ?_
  have := monomial_mul_mem_sup_monomialDegreeIdeal x (hT a ha).1 (hc a ha)
  rwa [(hT a ha).2, add_comm] at this

theorem sum_monomial_mul_mem_monomialDegreeIdeal {V : Finset ι} {n : ℕ} (T : Finset (ι → ℕ)) (c : (ι → ℕ) → A)
    (hT : ∀ a ∈ T, SupportedIn V a ∧ totalDegree a = n) : ∑ a ∈ T, monomial x a * c a ∈ monomialDegreeIdeal x V n :=
  Submodule.sum_mem _ fun a ha => Ideal.mul_mem_right _ _ (monomial_mem_monomialDegreeIdeal x (hT a ha).1 (hT a ha).2.ge)

theorem mem_sup_monomialDegreeIdeal_of_mul_mem {J : Ideal A} {t : ι} {V' : Finset ι} (ht : t ∉ V') (hH : NonZeroDivisorCondition x J (insert t V'))
    (hQ : IsQuasiRegular x J V') : ∀ m g, x t * g ∈ J ⊔ monomialDegreeIdeal x V' m → g ∈ J ⊔ monomialDegreeIdeal x V' m := by
  intro m
  induction m with
  | zero => intro g _; rw [monomialDegreeIdeal_zero]; exact Submodule.mem_sup_right Submodule.mem_top
  | succ m ih =>
    intro g hg
    have hg' := ih g (sup_le_sup_left (monomialDegreeIdeal_le_of_subset_of_le x le_rfl (Nat.le_succ m)) _ hg)
    obtain ⟨j, hj, T, hT, c, d, hd, rfl⟩ := exists_sum_monomial_add_of_mem_sup_monomialDegreeIdeal x hg'
    have e1 : x t * ∑ a ∈ T, monomial x a * c a = ∑ a ∈ T, monomial x a * (x t * c a) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    have hsum : ∑ a ∈ T, monomial x a * (x t * c a) ∈ J ⊔ monomialDegreeIdeal x V' (m + 1) := by
      have e : ∑ a ∈ T, monomial x a * (x t * c a) =
          x t * (j + ∑ a ∈ T, monomial x a * c a + d) - x t * j - x t * d := by linear_combination -e1
      rw [e]
      exact sub_mem (sub_mem hg (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ hj)))
        (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hd))
    have hc : ∀ a ∈ T, c a ∈ J ⊔ monomialDegreeIdeal x V' 1 := fun a ha =>
      hH V' (Finset.subset_insert _ _) t (Finset.mem_insert_self _ _) ht (c a)
        (hQ m T (fun a => x t * c a) hT hsum a ha)
    exact add_mem (add_mem (Submodule.mem_sup_left hj) (sum_monomial_mul_mem_sup_monomialDegreeIdeal_succ x T c hT hc))
      (Submodule.mem_sup_right hd)

theorem mem_sup_monomialDegreeIdeal_insert_of_mul_mem {J : Ideal A} {t : ι} {V' : Finset ι} (ht : t ∉ V') (hH : NonZeroDivisorCondition x J (insert t V'))
    (hQ : IsQuasiRegular x J V') {n : ℕ} {g : A} (hg : x t * g ∈ J ⊔ monomialDegreeIdeal x (insert t V') (n + 1)) :
    g ∈ J ⊔ monomialDegreeIdeal x (insert t V') n := by
  obtain ⟨j, hj, e, he, he'⟩ := Submodule.mem_sup.mp hg
  obtain ⟨p, hp, q, hq, rfl⟩ := exists_add_mul_of_mem_monomialDegreeIdeal_insert x he
  have h1 : x t * (g - q) ∈ J ⊔ monomialDegreeIdeal x V' (n + 1) := by
    have : x t * (g - q) = j + p := by linear_combination -he'
    rw [this]; exact add_mem (Submodule.mem_sup_left hj) (Submodule.mem_sup_right hp)
  have h2 := mem_sup_monomialDegreeIdeal_of_mul_mem x ht hH hQ (n + 1) _ h1
  have h3 : g - q ∈ J ⊔ monomialDegreeIdeal x (insert t V') n :=
    sup_le_sup_left (monomialDegreeIdeal_le_of_subset_of_le x (Finset.subset_insert _ _) (Nat.le_succ n)) _ h2
  have : g = (g - q) + q := by ring
  rw [this]; exact add_mem h3 (Submodule.mem_sup_right hq)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal
