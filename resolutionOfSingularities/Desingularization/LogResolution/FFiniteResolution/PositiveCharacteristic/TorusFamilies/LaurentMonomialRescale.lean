import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResiduePolynomial
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_map_val (z : Subalgebra k K) {σ : Type} (X : MvPowerSeries σ z) :
    HasCoeffsIn (z : Set K) (map z.val.toRingHom X) := fun d => by rw [coeff_map]; exact (coeff d X).2

theorem liftCoeffsOrZero_map_val (z : Subalgebra k K) {σ : Type} (X : MvPowerSeries σ z) : liftCoeffsOrZero z (map z.val.toRingHom X) = X :=
  map_subtype_injective z (map_liftCoeffsOrZero z (hasCoeffsIn_map_val z X))

section
variable (z : Subalgebra k K) (z' : Subalgebra k K') (ψ : z →+* z') {σ σ' : Type} (e : σ ↪ σ')

noncomputable def renameMapSubalgebraVal (P : MvPowerSeries σ K) : MvPowerSeries σ' K' :=
  map z'.val.toRingHom (rename e (map ψ (liftCoeffsOrZero z P)))

theorem hasCoeffsIn_renameMapSubalgebraVal (P : MvPowerSeries σ K) : HasCoeffsIn (z' : Set K') (renameMapSubalgebraVal z z' ψ e P) := hasCoeffsIn_map_val z' _

variable [IsLocalRing z] [IsLocalRing z'] [IsLocalHom ψ]

theorem residueSeries_renameMapSubalgebraVal (P : MvPowerSeries σ K) :
    residueSeries z' (renameMapSubalgebraVal z z' ψ e P) = renameMap (IsLocalRing.ResidueField.map ψ) e (residueSeries z P) := by
  unfold residueSeries renameMapSubalgebraVal renameMap
  rw [liftCoeffsOrZero_map_val, ← rename_map, map_map, map_map]
  congr 2

theorem residueSeries_laurentMonomialNum {N t : ℕ} {F G : Fin N → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (kk : Fin t → Fin N → ℤ) (j : Fin t) :
    residueSeries z (laurentMonomialNum F G kk j) = laurentMonomialNum (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) kk j := by
  unfold laurentMonomialNum
  rw [residueSeries_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [residueSeries_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _), residueSeries_pow z (hF i), residueSeries_pow z (hG i)]

theorem residueSeries_laurentMonomialDen {N t : ℕ} {F G : Fin N → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (kk : Fin t → Fin N → ℤ) (j : Fin t) :
    residueSeries z (laurentMonomialDen F G kk j) = laurentMonomialDen (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) kk j := by
  unfold laurentMonomialDen
  rw [residueSeries_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hG i) _) (hasCoeffsIn_pow z (hF i) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [residueSeries_mul z (hasCoeffsIn_pow z (hG i) _) (hasCoeffsIn_pow z (hF i) _), residueSeries_pow z (hF i), residueSeries_pow z (hG i)]

theorem ratiosAlgIndependent_of_laurentMonomial_rescale {N t : ℕ} {F G : Fin N → MvPowerSeries σ K} (hR : RatiosAlgIndependent z F G) (kk : Fin t → Fin N → ℤ)
    (hk : Function.Injective (fun β : Fin t →₀ ℕ => fun i => ∑ j, (β j : ℤ) * kk j i))
    (F'' G'' : Fin t → MvPowerSeries σ' K') (hF'' : ∀ j, HasCoeffsIn (z' : Set K') (F'' j))
    (hG'' : ∀ j, HasCoeffsIn (z' : Set K') (G'' j)) (hU : ∀ j, HasUnitCoeff z' (G'' j))
    (hrel : ∀ j, F'' j * renameMapSubalgebraVal z z' ψ e (laurentMonomialDen F G kk j) = G'' j * renameMapSubalgebraVal z z' ψ e (laurentMonomialNum F G kk j)) :
    RatiosAlgIndependent z' F'' G'' := by
  have hF : ∀ i, HasCoeffsIn (z : Set K) (F i) := fun i => (hR.1 i).1
  have hG : ∀ i, HasCoeffsIn (z : Set K) (G i) := fun i => (hR.1 i).2.1
  have h3 := ratiosAlgebraicallyIndependent_renameMap (IsLocalRing.ResidueField.map ψ) e (ratiosAlgebraicallyIndependent_laurentMonomial (ratiosAlgebraicallyIndependent_residueSeries z hR) kk hk)
  have e1 : (fun j => renameMap (IsLocalRing.ResidueField.map ψ) e (laurentMonomialNum (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) kk j)) =
      fun j => residueSeries z' (renameMapSubalgebraVal z z' ψ e (laurentMonomialNum F G kk j)) := funext fun j => by rw [residueSeries_renameMapSubalgebraVal, residueSeries_laurentMonomialNum z hF hG]
  have e2 : (fun j => renameMap (IsLocalRing.ResidueField.map ψ) e (laurentMonomialDen (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) kk j)) =
      fun j => residueSeries z' (renameMapSubalgebraVal z z' ψ e (laurentMonomialDen F G kk j)) := funext fun j => by rw [residueSeries_renameMapSubalgebraVal, residueSeries_laurentMonomialDen z hF hG]
  rw [e1, e2] at h3
  apply ratiosAlgIndependent_of_residueSeries z' hF'' hG''
  refine ratiosAlgebraicallyIndependent_of_mul_eq_mul h3 (fun j => (hasUnitCoeff_iff_residueSeries_ne_zero z' (hG'' j)).mp (hU j)) fun j => ?_
  rw [← residueSeries_mul z' (hF'' j) (hasCoeffsIn_renameMapSubalgebraVal z z' ψ e _), ← residueSeries_mul z' (hG'' j) (hasCoeffsIn_renameMapSubalgebraVal z z' ψ e _), hrel j]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
