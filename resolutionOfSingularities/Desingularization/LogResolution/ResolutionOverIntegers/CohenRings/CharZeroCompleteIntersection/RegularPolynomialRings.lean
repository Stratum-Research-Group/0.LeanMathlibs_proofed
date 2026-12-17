import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.ResolutionCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.RegularOfFiniteProjectiveDimension
open IsLocalRing
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.RegularPolynomialPowerSeriesRings

theorem isRegularLocalRing_powerSeries (R : Type u) [CommRing R] [IsRegularLocalRing R] : IsRegularLocalRing (PowerSeries R) := by
  have hk : RingHom.ker (PowerSeries.constantCoeff (R := R)) = Ideal.span {PowerSeries.X} := by
    ext x; rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  let e : (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)}) ≃+* R :=
    (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective fun r => ⟨PowerSeries.C r, by simp⟩)
  have hq : IsRegularLocalRing (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)}) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  have hX : (PowerSeries.X : PowerSeries R) ∈ maximalIdeal _ := fun h => by
    simpa using h.map (PowerSeries.constantCoeff (R := R))
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.RegularityOfFiniteProjectiveDimension.spanFinrank_le_quotient_add_one _ hX
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (le_trans ?_ ringKrullDim_succ_le_ringKrullDim_powerseries)
  rw [← ringKrullDim_eq_of_ringEquiv e, ← hq.spanFinrank_maximalIdeal]
  exact_mod_cast h1

theorem isRegularLocalRing_formalPowerSeriesRing (κ : Type u) [Field κ] : ∀ m : ℕ, IsRegularLocalRing (FormalPowerSeriesRing κ m)
  | 0 => IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) κ).toRingEquiv.symm
  | m + 1 => by
    have := isRegularLocalRing_formalPowerSeriesRing κ m
    have := isRegularLocalRing_powerSeries (FormalPowerSeriesRing κ m)
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv κ m).toRingEquiv.symm

theorem isRegularRing_mvPolynomialOverPowerSeries (κ : Type u) [Field κ] (m N : ℕ) : IsRegularRing (MvPolynomialOverPowerSeries κ m N) := by
  have := isRegularLocalRing_formalPowerSeriesRing κ m
  have := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing (FormalPowerSeriesRing κ m)
  infer_instance

theorem isRegularRing_mvPolynomialOverPolynomial (κ : Type u) [Field κ] (m N : ℕ) : IsRegularRing (MvPolynomialOverPolynomial κ m N) := inferInstance

theorem isNoetherianAndRegularPolynomialRings : IsNoetherianAndRegularPolynomialRings.{u} := by
  intro κ _ m N
  have h1 := isRegularRing_mvPolynomialOverPowerSeries κ m N
  have h2 := isRegularRing_mvPolynomialOverPolynomial κ m N
  exact ⟨inferInstance, fun q _ _ => inferInstance, fun q _ _ => inferInstance⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.RegularPolynomialPowerSeriesRings
