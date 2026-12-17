import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.PartialDerivatives
open KaehlerDifferential MvPolynomial

universe u w

section

variable {n : ℕ} {S : Type w} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.kaehlerBasis (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : Module.Basis (Fin n) S Ω[S⁄ℤ] :=
  letI := C.τ.toAlgebra
  haveI : IsScalarTower ℤ (MvPolynomial (Fin n) ℤ) S := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  ((mvPolynomialBasis ℤ (Fin n)).baseChange S).map
    (tensorKaehlerEquivOfFormallyEtale ℤ (MvPolynomial (Fin n) ℤ) S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.kaehlerBasis_apply (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (l : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.kaehlerBasis C l = D ℤ S (C.coord l) := by
  letI := C.τ.toAlgebra
  haveI : IsScalarTower ℤ (MvPolynomial (Fin n) ℤ) S := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.kaehlerBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply]
  show mapBaseChange ℤ (MvPolynomial (Fin n) ℤ) S (1 ⊗ₜ D ℤ _ (X l)) = _
  rw [mapBaseChange_tmul, one_smul, map_D]
  rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (l : Fin n) (s : S) : S := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.kaehlerBasis C).repr (D ℤ S s) l

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.kaehlerD_eq_sum (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (s : S) : D ℤ S s = ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C l s • D ℤ S (C.coord l) := by
  simp_rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.kaehlerBasis_apply]
  exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.kaehlerBasis C).sum_repr _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv_coordinate (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (l k : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C l (C.coord k) = if k = l then 1 else 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.kaehlerBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv_add (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (l : Fin n) (x y : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C l (x + y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C l x + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C l y := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv, map_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv_mul (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (l : Fin n) (x y : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C l (x * y) = x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C l y + y * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C l x := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv, Derivation.leibniz, map_add, map_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.derivation_expand {K : Type*} [CommRing K] (r : S →+* K) (E : S → K)
    (hadd : ∀ x y, E (x + y) = E x + E y) (hmul : ∀ x y, E (x * y) = r x * E y + r y * E x)
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (s : S) : E s = ∑ l, r (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C l s) * E (C.coord l) := by
  letI := r.toAlgebra
  let E' : Derivation ℤ S K := Derivation.mk' (AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' E hadd))
    (fun a b => by simp [hmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra])
  have h := E'.liftKaehlerDifferential_comp_D s
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.kaehlerD_eq_sum C s, map_sum] at h
  have h' : E' s = E s := rfl
  rw [h'] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.PartialDerivatives
