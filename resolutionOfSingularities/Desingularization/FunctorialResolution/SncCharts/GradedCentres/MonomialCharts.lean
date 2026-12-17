import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousRegularParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.BranchCountRegularity
import Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.LocalizationOfCentres
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.Ingredients.ChartParameterExtension
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' (Z : Set R))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart_eq_monomialChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ) (c : K) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n := rfl

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_monomialChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ) : R ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.mul_monomialInverse_mem_monomialChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ) {x : R} (hx : x ∈ Z) :
    (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n :=
  Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ) : R →ₐ[k] _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n :=
  Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_monomialChart R Z c n)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ) {x : R} (hx : x ∈ Z) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n :=
  ⟨(x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.mul_monomialInverse_mem_monomialChart R Z c n hx⟩

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (p : Ideal R) : Ideal R :=
  Ideal.span {x | x ∈ p ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
