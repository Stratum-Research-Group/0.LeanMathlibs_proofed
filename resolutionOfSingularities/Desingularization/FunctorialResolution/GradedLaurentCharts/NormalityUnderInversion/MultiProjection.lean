import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.IntegralProjection
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MultiProjection
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection (s : Finset (Fin r)) (n : Fin r → ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r :=
  ofCoeff (f.coeff.filter (fun m => ∀ D ∈ s, m D = n D))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_multiProjection (s : Finset (Fin r)) (n : Fin r → ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m : Fin r → ℤ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection s n f).coeff m = if (∀ D ∈ s, m D = n D) then f.coeff m else 0 := by
  classical
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection, coeff_ofCoeff, Finsupp.filter_apply]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection_empty (n : Fin r → ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection ∅ n f = f := by
  classical
  ext m
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_multiProjection, if_pos (fun D hD => absurd hD (Finset.notMem_empty D))]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection_insert (D : Fin r) (s : Finset (Fin r)) (n : Fin r → ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection (insert D s) n f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D (n D) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection s n f) := by
  classical
  ext m
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_multiProjection, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_multiProjection]
  by_cases h1 : m D = n D <;> by_cases h2 : ∀ D' ∈ s, m D' = n D' <;> simp [h1, h2]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection_univ (n : Fin r → ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection Finset.univ n f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n f := by
  classical
  ext m
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_multiProjection, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, coeff_single, Finsupp.single_apply]
  by_cases h : n = m
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (funext fun D => (h' D (Finset.mem_univ D)).symm)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.isIntegral_component (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : IsIntegral R x)
    (n : Fin r → ℤ) : IsIntegral R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x) := by
  classical
  have h : ∀ s : Finset (Fin r), IsIntegral R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection s n x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection_empty]; exact hx
    | insert D s _ ih => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection_insert]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.isIntegral_projection R hR D ih _
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.multiProjection_univ]
  exact h _

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MultiProjection
