import Desingularization.SemistableReduction.SeriesFamilies.ResidueParameterCoordinates
import Desingularization.SemistableReduction.SeriesFamilies.ResidueFieldGenerators
import Desingularization.SemistableReduction.SeriesFamilies.SeparableSpecialization
open MvPolynomial
namespace Desingularization.SemistableReduction.BallFamilies.ExistsLogCoordinatesWithResidueParameter
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem isLocalRing_of_isLocalSubalgebra {k K : Type u} [Field k] [Field K] [Algebra k K] (S : Subalgebra k K)
    (h : BirationalAlgebra.IsLocalSubalgebra S) : IsLocalRing S := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  rcases h x x.2 with hx | hx
  · exact Or.inl ((ExistsHomogeneousLogCoord.isUnitIn_coe_iff_isUnit S x).1 hx)
  · exact Or.inr ((ExistsHomogeneousLogCoord.isUnitIn_coe_iff_isUnit S (1 - x)).1 (by simpa using hx))

theorem isSeparable_of_aeval_derivative_ne_zero {L κ : Type*} [Field L] [Field κ] [Algebra L κ] (x : κ) (p : Polynomial L)
    (h0 : Polynomial.aeval x p = 0) (h1 : Polynomial.aeval x (Polynomial.derivative p) ≠ 0) :
    IsSeparable L x := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at h1
  have hint : IsIntegral L x := (isAlgebraic_iff_isIntegral).1 ⟨p, hp0, h0⟩
  obtain ⟨g, hg⟩ := minpoly.dvd L x h0
  have hd : Polynomial.aeval x (Polynomial.derivative (minpoly L x)) ≠ 0 := by
    intro h; apply h1
    rw [hg, Polynomial.derivative_mul, map_add, map_mul, map_mul, h, minpoly.aeval]; simp
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2
    (fun h => hd (by simp [h]))

theorem isSeparable_of_simple_root_mvPolynomial {k κ : Type u} [Field k] [Field κ] [Algebra k κ] (L : IntermediateField k κ)
    {m : ℕ} (V : Fin m → κ) (hV : ∀ j, V j ∈ L) (x : κ) (q : MvPolynomial (Option (Fin m)) k)
    (h0 : aeval (fun o => Option.elim o x V) q = 0)
    (h1 : aeval (fun o => Option.elim o x V) (pderiv none q) ≠ 0) : IsSeparable L x := by
  set w : Fin m → L := fun j => ⟨V j, hV j⟩
  have key : ∀ q' : MvPolynomial (Option (Fin m)) k,
      Polynomial.aeval x (GoodDescendsFromGenericTranslate.specializeToPolynomial w q') = aeval (fun o => Option.elim o x V) q' := by
    intro q'
    have := congrArg (fun φ => φ q') (MvPolynomial.comp_aeval (R := k)
      (fun o => Option.elim o Polynomial.X (fun i => Polynomial.C (w i))) ((Polynomial.aeval x).restrictScalars k))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
    rw [GoodDescendsFromGenericTranslate.specializeToPolynomial, this]
    congr 2; funext o; cases o <;> simp [w]
  refine isSeparable_of_aeval_derivative_ne_zero x (GoodDescendsFromGenericTranslate.specializeToPolynomial w q) (by rw [key]; exact h0) ?_
  rw [← GoodDescendsFromGenericTranslate.specializeToPolynomial_pderiv, key]; exact h1

end Desingularization.SemistableReduction.BallFamilies.ExistsLogCoordinatesWithResidueParameter
