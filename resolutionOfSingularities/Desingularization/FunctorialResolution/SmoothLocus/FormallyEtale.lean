import Desingularization.FunctorialResolution.SmoothLocus.SeparatingBasis
import Desingularization.FunctorialResolution.GroupoidSmoothness.SeparableFieldExtensions
import Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.KaehlerDifferentialRank
universe u

namespace Desingularization.FunctorialResolution.SmoothLocus

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem formallyEtale_of_separable {k K : Type u} [Field k] [Field K] [Algebra k K] {d : ℕ} (v : Fin d → K)
    (hv : AlgebraicIndependent k v) [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range v)) K]
    [Algebra (MvPolynomial (Fin d) k) K] (hPK : algebraMap (MvPolynomial (Fin d) k) K = (MvPolynomial.aeval v).toRingHom) :
    Algebra.FormallyEtale (MvPolynomial (Fin d) k) K := by
  let e := hv.aevalEquivField
  let algRL : Algebra (MvPolynomial (Fin d) k) (IntermediateField.adjoin k (Set.range v)) :=
    (e.toRingEquiv.toRingHom.comp
      (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)))).toAlgebra
  have : IsLocalization (nonZeroDivisors (MvPolynomial (Fin d) k))
      (IntermediateField.adjoin k (Set.range v)) :=
    IsLocalization.isLocalization_of_algEquiv (S := FractionRing (MvPolynomial (Fin d) k)) _
      (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun _ => rfl))
  have : Algebra.FormallyEtale (MvPolynomial (Fin d) k) (IntermediateField.adjoin k (Set.range v)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin d) k))
  have : IsScalarTower (MvPolynomial (Fin d) k) (IntermediateField.adjoin k (Set.range v)) K := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [hPK]
    exact (hv.aevalEquivField_algebraMap_apply_coe x).symm
  have : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range v)) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  exact Algebra.FormallyEtale.comp (MvPolynomial (Fin d) k) (IntermediateField.adjoin k (Set.range v)) K

end Desingularization.FunctorialResolution.SmoothLocus
