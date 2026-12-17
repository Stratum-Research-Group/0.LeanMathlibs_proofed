import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing
import Desingularization.CommutativeAlgebra.KrullDimMvPolynomial
import Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.KaehlerDifferentialRank
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
open Polynomial TensorProduct Module

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ResidueRelativeDimension

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]

noncomputable def pairToFinsupp : ℕ × ℕ →+ (Fin 2 →₀ ℕ) :=
  (Finsupp.singleAddHom 0).comp (AddMonoidHom.fst ℕ ℕ) + (Finsupp.singleAddHom 1).comp (AddMonoidHom.snd ℕ ℕ)

abbrev ResidueFractionField (p : Ideal A) : Type u := FractionRing (A ⧸ p)

abbrev ResiduePolynomialRing (p : Ideal A) : Type u := FractionRing (MvPolynomial (Fin 2) (ResidueFractionField p))

variable (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A)

noncomputable def toResidueFractionField : K →+* ResidueFractionField p :=
  IsLocalization.lift (M := nonZeroDivisors A) (S := K)
    (g := (algebraMap (A ⧸ p) (ResidueFractionField p)).comp (Ideal.Quotient.mk p)) (fun y => by
      refine isUnit_iff_ne_zero.2 ?_
      rw [RingHom.comp_apply, Ne, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
      exact fun h => Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) h y.2)

noncomputable def monoidAlgebraToResiduePolynomial : AddMonoidAlgebra K (ℕ × ℕ) →+* ResiduePolynomialRing p :=
  (algebraMap (MvPolynomial (Fin 2) (ResidueFractionField p)) (ResiduePolynomialRing p)).comp
    ((MvPolynomial.map (toResidueFractionField p hp)).comp
      (AddMonoidAlgebra.mapDomainRingHom K pairToFinsupp : AddMonoidAlgebra K (ℕ × ℕ) →+* MvPolynomial (Fin 2) K))

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
  (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
  (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A)

noncomputable def reesAlgebraToResiduePolynomial : Q.bigradedAlgebra →+* ResiduePolynomialRing p := (monoidAlgebraToResiduePolynomial p hp).comp (Q.bigradedAlgebra.val : Q.bigradedAlgebra →ₐ[A] _).toRingHom

lemma reesAlgebraToResiduePolynomial_reesMonomial {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    reesAlgebraToResiduePolynomial Q p hp (Q.generator hx) = monoidAlgebraToResiduePolynomial p hp (AddMonoidAlgebra.single ν x) := rfl

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ResidueRelativeDimension
