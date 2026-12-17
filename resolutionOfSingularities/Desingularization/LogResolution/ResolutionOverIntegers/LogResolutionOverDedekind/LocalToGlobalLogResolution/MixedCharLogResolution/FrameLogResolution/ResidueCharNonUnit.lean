import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueCharacteristic

theorem eq_residueChar_of_not_isUnit (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) {q : ℕ} (hq : q.Prime) (hu : ¬ IsUnit ((q : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) :
    q = p.p := by
  by_contra hne
  have hcop : Nat.Coprime q p.p := (Nat.coprime_primes hq p.hp.out).2 hne
  have hmem : ((q : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ∈ IsLocalRing.maximalIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) :=
    (IsLocalRing.mem_maximalIdeal _).2 hu
  have hp : ((p.p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ∈ IsLocalRing.maximalIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.maximalIdeal_eq_span_residueChar_parameters]; exact Ideal.subset_span (Set.mem_insert _ _)
  have h1 : (1 : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ∈ IsLocalRing.maximalIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
    have hb := Nat.gcd_eq_gcd_ab q p.p
    rw [hcop.gcd_eq_one] at hb
    have key : ((1 : ℤ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) = ((q : ℤ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) * (q.gcdA p.p : ℤ) +
        ((p.p : ℤ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) * (q.gcdB p.p : ℤ) := by
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, ← hb]; simp
    rw [Int.cast_one] at key
    rw [key]
    simp only [Int.cast_natCast]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hmem) (Ideal.mul_mem_right _ _ hp)
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem not_isUnit_residueChar (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) : ¬ IsUnit ((p.p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
  have h : ((p.p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ∈ IsLocalRing.maximalIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.maximalIdeal_eq_span_residueChar_parameters]; exact Ideal.subset_span (Set.mem_insert _ _)
  exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 h)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueCharacteristic
