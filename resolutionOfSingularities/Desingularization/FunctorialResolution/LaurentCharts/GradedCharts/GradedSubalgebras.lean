import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MultiProjection
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
namespace Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) :
    R ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n := fun x hx =>
  isIntegral_algebraMap (R := Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G))
    (x := ⟨x, Algebra.subset_adjoin (Or.inl hx)⟩)

private theorem single_coeff_mem_of_hasWeight {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree x m)
    (hS : x ∈ S) (p : Fin r → ℤ) : (single p (x.coeff p) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S := by
  by_cases hp : p = m
  · subst hp
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.eq_single_of_homogeneous hx]
    exact hS
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coeff_eq_zero_of_homogeneous hx hp, single_zero]
    exact S.zero_mem

private theorem adjoin_monomial_quotients_isGradedSubalgebra (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hG : ∀ g ∈ G, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g) (c : K) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G)) := by
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.adjoin_graded _ (fun x hx p => ?_)
  refine hx.elim (fun hxR => Algebra.subset_adjoin (Or.inl (hR x hxR p))) (fun hxG => ?_)
  refine hxG.elim fun g hg => ?_
  refine (hG g hg.1).elim fun m hm => ?_
  have hmem : x ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G) :=
    Algebra.subset_adjoin hx
  have hH : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree x (m + -n) := hg.2 ▸ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_mul hm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse_homogeneous c n)
  exact single_coeff_mem_of_hasWeight hH hmem p

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_isGradedSubalgebra (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hG : ∀ g ∈ G, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g) (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) := by
  intro f hf m
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.isIntegral_component _ (adjoin_monomial_quotients_isGradedSubalgebra R hR G hG c n) hf m

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_isGradedSubalgebra (O : Subalgebra k K) (l : Fin r → K) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K) (nn : Fin r → ℤ)
    (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ : K) (nJ : Fin r → ℤ) (hGn : ∀ g ∈ Gn, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g) (hGJ : ∀ g ∈ GJ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_isGradedSubalgebra _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_isGradedSubalgebra _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_isGraded O l) Gn hGn cn nn) GJ hGJ cJ nJ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_le_iteratedNormalizedBlowupChart (O : Subalgebra k K) (l : Fin r → K) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K) (nn : Fin r → ℤ)
    (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ : K) (nJ : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ :=
  (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup _ Gn cn nn).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup _ GJ cJ nJ)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomials_mem_iteratedNormalizedBlowupChart (O : Subalgebra k K) (l : Fin r → K) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K) (nn : Fin r → ℤ)
    (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ : K) (nJ : Fin r → ℤ) (hl : ∀ D, l D ≠ 0) (D : Fin r) :
    (l D)⁻¹ ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ ∧
      AddMonoidAlgebra.single (-(2 • Pi.single D 1)) ((l D)⁻¹)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ := by
  have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_le_iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ
  refine ⟨inv_ne_zero (hl D), h ?_, ?_, h ?_⟩
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))
  · rw [inv_inv]
    exact h (_root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩)))
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩))))

end

end Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
