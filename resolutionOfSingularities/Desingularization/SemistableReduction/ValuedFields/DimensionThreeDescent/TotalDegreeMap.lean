import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ReductionDataExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

theorem isSeparable_of_isSimple {F E : Type u} [Field F] [Field E] [Algebra F E] (g : Polynomial F) (θ : E)
    (hg0 : Polynomial.aeval θ g = 0) (hg' : Polynomial.aeval θ (Polynomial.derivative g) ≠ 0) :
    IsSeparable F θ := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp at hg'
  have hint : IsIntegral F θ := (show IsAlgebraic F θ from ⟨g, hg, hg0⟩).isIntegral
  obtain ⟨q, hq⟩ := minpoly.dvd F θ hg0
  unfold IsSeparable
  rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro h0
  apply hg'
  rw [hq, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

theorem totalDegree_map_le {R S : Type u} [CommSemiring R] [CommSemiring S] {m : ℕ} (f : R →+* S)
    (G : MvPolynomial (Fin m) R) : (MvPolynomial.map f G).totalDegree ≤ G.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f G)

theorem totalDegree_map_of_injective {R S : Type u} [CommSemiring R] [CommSemiring S] {m : ℕ} (f : R →+* S)
    (hf : Function.Injective f) (G : MvPolynomial (Fin m) R) :
    (MvPolynomial.map f G).totalDegree = G.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective G hf]

theorem reduction_congr {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) E) {I I' : Set (MvPolynomial (Fin m) E)}
    (h : Submodule.span E I = Submodule.span E I') : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I' := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction
  rw [h]

theorem within_symm {E : Type u} [NormedField E] {m : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin m) E} {ρ : ℝ}
    (h : LiesWithin M₁ M₂ ρ) : LiesWithin M₂ M₁ ρ := fun a l => ⟨(h a l).2, (h a l).1⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
