import Desingularization.SemistableReduction.SeriesFamilies.PolynomialReductionLift
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RatioIndependence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_map_val (z : Subalgebra k K) {σ : Type} (X : MvPowerSeries σ z) :
    HasCoeffsIn (z : Set K) (map z.val.toRingHom X) := fun d => by rw [coeff_map]; exact (coeff d X).2

theorem liftCoeffs_map_val (z : Subalgebra k K) {σ : Type} (X : MvPowerSeries σ z) : liftCoeffs z (map z.val.toRingHom X) = X :=
  map_val_injective z (map_liftCoeffs z (hasCoeffsIn_map_val z X))

section
variable (z : Subalgebra k K) (z' : Subalgebra k K') (ψ : z →+* z') {σ σ' : Type} (e : σ ↪ σ')

noncomputable def mapRenameToSubalgebra (P : MvPowerSeries σ K) : MvPowerSeries σ' K' :=
  map z'.val.toRingHom (MvPowerSeries.rename e (map ψ (liftCoeffs z P)))

theorem hasCoeffsIn_mapRenameToSubalgebra (P : MvPowerSeries σ K) : HasCoeffsIn (z' : Set K') (mapRenameToSubalgebra z z' ψ e P) := hasCoeffsIn_map_val z' _

variable [IsLocalRing z] [IsLocalRing z'] [IsLocalHom ψ]

theorem reduction_mapRenameToSubalgebra (P : MvPowerSeries σ K) :
    reduction z' (mapRenameToSubalgebra z z' ψ e P) = mapRename (IsLocalRing.ResidueField.map ψ) e (reduction z P) := by
  unfold reduction mapRenameToSubalgebra mapRename
  rw [liftCoeffs_map_val, ← rename_map, map_map, map_map]
  congr 2

theorem reduction_laurentNumerator {N t : ℕ} {F G : Fin N → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (kk : Fin t → Fin N → ℤ) (j : Fin t) :
    reduction z (laurentNumerator F G kk j) = laurentNumerator (fun i => reduction z (F i)) (fun i => reduction z (G i)) kk j := by
  unfold laurentNumerator
  rw [reduction_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [reduction_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _), reduction_pow z (hF i), reduction_pow z (hG i)]

theorem reduction_laurentDenominator {N t : ℕ} {F G : Fin N → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (kk : Fin t → Fin N → ℤ) (j : Fin t) :
    reduction z (laurentDenominator F G kk j) = laurentDenominator (fun i => reduction z (F i)) (fun i => reduction z (G i)) kk j := by
  unfold laurentDenominator
  rw [reduction_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hG i) _) (hasCoeffsIn_pow z (hF i) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [reduction_mul z (hasCoeffsIn_pow z (hG i) _) (hasCoeffsIn_pow z (hF i) _), reduction_pow z (hF i), reduction_pow z (hG i)]

theorem ratiosAlgIndependentAt_of_mul_laurent_eq {N t : ℕ} {F G : Fin N → MvPowerSeries σ K} (hR : RatiosAlgIndependentAt z F G) (kk : Fin t → Fin N → ℤ)
    (hk : Function.Injective (fun β : Fin t →₀ ℕ => fun i => ∑ j, (β j : ℤ) * kk j i))
    (F'' G'' : Fin t → MvPowerSeries σ' K') (hF'' : ∀ j, HasCoeffsIn (z' : Set K') (F'' j))
    (hG'' : ∀ j, HasCoeffsIn (z' : Set K') (G'' j)) (hU : ∀ j, HasUnitCoeff z' (G'' j))
    (hrel : ∀ j, F'' j * mapRenameToSubalgebra z z' ψ e (laurentDenominator F G kk j) = G'' j * mapRenameToSubalgebra z z' ψ e (laurentNumerator F G kk j)) :
    RatiosAlgIndependentAt z' F'' G'' := by
  have hF : ∀ i, HasCoeffsIn (z : Set K) (F i) := fun i => (hR.1 i).1
  have hG : ∀ i, HasCoeffsIn (z : Set K) (G i) := fun i => (hR.1 i).2.1
  have h3 := ratiosAlgebraicallyIndependent_mapRename (IsLocalRing.ResidueField.map ψ) e (ratiosAlgebraicallyIndependent_laurentNumerator (ratiosAlgebraicallyIndependent_reduction_of_ratiosAlgIndependentAt z hR) kk hk)
  have e1 : (fun j => mapRename (IsLocalRing.ResidueField.map ψ) e (laurentNumerator (fun i => reduction z (F i)) (fun i => reduction z (G i)) kk j)) =
      fun j => reduction z' (mapRenameToSubalgebra z z' ψ e (laurentNumerator F G kk j)) := funext fun j => by rw [reduction_mapRenameToSubalgebra, reduction_laurentNumerator z hF hG]
  have e2 : (fun j => mapRename (IsLocalRing.ResidueField.map ψ) e (laurentDenominator (fun i => reduction z (F i)) (fun i => reduction z (G i)) kk j)) =
      fun j => reduction z' (mapRenameToSubalgebra z z' ψ e (laurentDenominator F G kk j)) := funext fun j => by rw [reduction_mapRenameToSubalgebra, reduction_laurentDenominator z hF hG]
  rw [e1, e2] at h3
  apply ratiosAlgIndependentAt_of_reduction z' hF'' hG''
  refine ratiosAlgebraicallyIndependent_of_mul_eq h3 (fun j => (hasUnitCoeff_iff_reduction_ne_zero z' (hG'' j)).mp (hU j)) fun j => ?_
  rw [← reduction_mul z' (hF'' j) (hasCoeffsIn_mapRenameToSubalgebra z z' ψ e _), ← reduction_mul z' (hG'' j) (hasCoeffsIn_mapRenameToSubalgebra z z' ψ e _), hrel j]

end
end Desingularization.SemistableReduction.BallFamilies.RatioIndependence
