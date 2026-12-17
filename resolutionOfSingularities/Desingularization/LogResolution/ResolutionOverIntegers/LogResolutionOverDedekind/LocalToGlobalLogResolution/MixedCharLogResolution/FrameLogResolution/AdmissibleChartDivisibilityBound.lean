import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PowDivisibilityBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueDivisorEquations
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisibilityBound

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses IsLocalRing

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

def IsAdmissibleChartAt (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (ξ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (c : ChartDatum p K h.m) : Prop :=
  IsAdaptedChartDatum h MM c ∧ (∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ ξ) ∧ ∀ i (hi : c.fs i ∈ h.O), h.ρ ⟨c.fs i, hi⟩ ≠ 0

set_option maxHeartbeats 1000000 in
theorem exists_divisibility_bound_of_isDiscreteValuationRing (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH)
    (ξ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) [IsDiscreteValuationRing ξ] (hξ : IsLocalSubalgebra ξ) (e : ξ) (he : e ≠ 0) :
    ∃ n : ℕ, (∀ x ∈ maximalIdeal ξ, ∀ a : ℕ, x ^ a ∣ e → a < n) ∧
      ∀ c, IsAdmissibleChartAt h MM ξ c → ∀ x ∈ maximalIdeal ξ, ∀ (a : ℕ) (i : Fin h.m) (z : ξ) (hi : c.fs i ∈ h.O),
        (z : h.KH) = h.ρ ⟨c.fs i, hi⟩ → x ^ a ∣ z → a < n := by
  by_cases hq : ∃ c, IsAdmissibleChartAt h MM ξ c
  · obtain ⟨c0, hc0, hA0, hnz⟩ := hq
    let w : Fin h.m → ξ := fun i => ⟨h.ρ ⟨c0.fs i, hc0.leO (hc0.fsA i)⟩, hA0 _ (hc0.fsA i) _⟩
    have hE : e * ∏ i, w i ≠ 0 := by
      refine mul_ne_zero he (Finset.prod_ne_zero_iff.2 fun i _ h0 => hnz i (hc0.leO (hc0.fsA i)) ?_)
      exact congrArg Subtype.val h0
    obtain ⟨n, hn⟩ := exists_bound_of_pow_dvd_of_ne_zero hE
    refine ⟨n, fun x hx a hd => hn x hx a (hd.trans (dvd_mul_right _ _)), ?_⟩
    rintro c ⟨hc, hAc, -⟩ x hx a i z hi hz hdz
    obtain ⟨r, hrξ, hr⟩ := exists_residueMap_divisorEquations_eq_mul h hc hc0 ξ hξ hAc hA0 i
    apply hn x hx a
    have heq : w i = ⟨r, hrξ⟩ * z := Subtype.ext (by
      change h.ρ ⟨c0.fs i, hc0.leO (hc0.fsA i)⟩ = r * (z : h.KH)
      rw [hr, hz])
    have hdw : x ^ a ∣ w i := by rw [heq]; exact hdz.mul_left _
    exact hdw.trans ((Finset.dvd_prod_of_mem w (Finset.mem_univ i)).trans (dvd_mul_left _ _))
  · push Not at hq
    obtain ⟨n, hn⟩ := exists_bound_of_pow_dvd_of_ne_zero he
    exact ⟨n, hn, fun c hc => absurd hc (hq c)⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisibilityBound
