import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.MinorIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.PrincipalMinorSpans
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

section

section
variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.exists_mem_span_eq_of_span_union_eq (A B : Set R) (d : R) (hd : d ∈ nonZeroDivisors R) (hS : Ideal.span (A ∪ B) = Ideal.span {d})
    (hB : B ⊆ (maximalIdeal R * Ideal.span {d} : Set R)) : ∃ a ∈ A, Ideal.span {a} = Ideal.span {d} := by
  by_contra hne
  push Not at hne
  have hA : A ⊆ (maximalIdeal R * Ideal.span {d} : Set R) := by
    intro a ha
    have hmem : a ∈ Ideal.span {d} := hS ▸ Ideal.subset_span (Or.inl ha)
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 hmem
    by_cases hu : u ∈ maximalIdeal R
    · exact Ideal.mul_mem_mul hu (Ideal.mem_span_singleton_self d)
    · have hu' : IsUnit u := by
        by_contra h
        exact hu ((mem_maximalIdeal u).2 h)
      exact absurd (Ideal.span_singleton_mul_left_unit hu' d) (hne _ ha)
  have hsub : Ideal.span (A ∪ B) ≤ maximalIdeal R * Ideal.span {d} :=
    Ideal.span_le.2 (Set.union_subset hA hB)
  have hdm : d ∈ maximalIdeal R * Ideal.span {d} := hsub (hS ▸ Ideal.mem_span_singleton_self d)
  obtain ⟨v, hv, hvd⟩ := Ideal.mem_mul_span_singleton.1 hdm
  have h0 : (1 - v) * d = 0 := by rw [sub_mul, one_mul, hvd, sub_self]
  have h1 : 1 - v = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hd).1 h0
  have hv1 : v = 1 := by rw [sub_eq_zero] at h1; exact h1.symm
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (hv1 ▸ hv))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.exists_minor_span_eq_of_principal {M n : ℕ} (m h N : ℕ) (A : Matrix (Fin M) (Fin n) R) (gx : Fin M → R) (t : R)
    (hj : ∃ d ∈ nonZeroDivisors R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h A t = Ideal.span {d})
    (hn : ∃ d ∈ nonZeroDivisors R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N A gx t = Ideal.span {d})
    (hτm : t ^ (h + 1) ∈ maximalIdeal R * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h A t)
    (hth : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors m A gx ⊆ (maximalIdeal R * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N A gx t : Set R)) :
    ∃ (f0 : Fin (m + 1) → Fin M) (J : Fin (m + 1) → Fin n), StrictMono f0 ∧ StrictMono J ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h A t = Ideal.span {(A.submatrix f0 J).det} ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N A gx t = Ideal.span {t ^ N * (A.submatrix f0 J).det} := by
  obtain ⟨d1, hd1, hj⟩ := hj
  obtain ⟨d2, hd2, hn⟩ := hn
  have hS1 : Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors (m + 1) A ∪ {t ^ (h + 1)}) = Ideal.span {d1} := by
    rw [Set.union_comm, ← Set.insert_eq, ← hj]; rfl
  have hB1 : ({t ^ (h + 1)} : Set R) ⊆ (maximalIdeal R * Ideal.span {d1} : Set R) := by
    rw [Set.singleton_subset_iff, ← hj]; exact hτm
  obtain ⟨s, ⟨f0, J, hf, hJ, rfl⟩, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.exists_mem_span_eq_of_span_union_eq _ _ d1 hd1 hS1 hB1
  have hjac : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h A t = Ideal.span {(A.submatrix f0 J).det} := hj.trans hs.symm
  have hS2 : Ideal.span ((fun r => t ^ N * r) '' insert (t ^ (h + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors (m + 1) A) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors m A gx) =
      Ideal.span {d2} := by
    rw [Set.union_comm, ← hn]; rfl
  have hB2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors m A gx ⊆ (maximalIdeal R * Ideal.span {d2} : Set R) := by rw [← hn]; exact hth
  obtain ⟨s2, ⟨r, hr, rfl⟩, hs2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.exists_mem_span_eq_of_span_union_eq _ _ d2 hd2 hS2 hB2
  refine ⟨f0, J, hf, hJ, hjac, le_antisymm ?_ ?_⟩
  · rw [hn, ← hs2, Ideal.span_singleton_le_span_singleton]
    have hrj : r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h A t := Ideal.subset_span hr
    rw [hjac, Ideal.mem_span_singleton] at hrj
    exact mul_dvd_mul_left _ hrj
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span (Or.inr ⟨_, Set.mem_insert_of_mem _ ⟨f0, J, hf, hJ, rfl⟩, rfl⟩)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.PrincipalMinorSpans
