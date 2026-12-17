import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
open MvPowerSeries

namespace Desingularization.SemistableReduction.BallFamilies.DenominatorsAlongUnitSection

theorem flat_of_etale_comp {P B S : Type*} [CommRing P] [CommRing B] [CommRing S] (t : P →+* B) (j : B →+* S)
    (ht : t.Etale) (hf : (j.comp t).Flat) : j.Flat := by
  let _ := t.toAlgebra
  let _ := j.toAlgebra
  let _ := (j.comp t).toAlgebra
  have : IsScalarTower P B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.Etale P B := ht
  have : Module.Flat P S := hf
  exact Algebra.FormallyUnramified.flat_of_restrictScalars (R := P) (S := B) S

theorem flat_mvPowerSeries_of_isNoetherianRing (σ R : Type*) [Finite σ] [CommRing R] [IsNoetherianRing R] :
    Module.Flat (MvPolynomial σ R) (MvPowerSeries σ R) :=
  Module.Flat.of_linearEquiv (toAdicCompletionAlgEquiv σ R).toLinearEquiv

end Desingularization.SemistableReduction.BallFamilies.DenominatorsAlongUnitSection
