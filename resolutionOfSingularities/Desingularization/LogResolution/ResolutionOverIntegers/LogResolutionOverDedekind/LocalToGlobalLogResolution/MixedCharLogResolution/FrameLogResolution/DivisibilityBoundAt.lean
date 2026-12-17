import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AdmissibleChartDivisibilityBound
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

def IsDivisibilityBoundAt (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (ξ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (e : h.KH) (n : ℕ) : Prop :=
  (∀ x : ξ, ¬ IsUnit x → ∀ (a : ℕ) (z : ξ), (z : h.KH) = e → x ^ a ∣ z → a < n) ∧
    ∀ c, IsAdmissibleChartAt h MM ξ c → ∀ x : ξ, ¬ IsUnit x → ∀ (a : ℕ) (i : Fin h.m) (z : ξ) (hi : c.fs i ∈ h.O),
      (z : h.KH) = h.ρ ⟨c.fs i, hi⟩ → x ^ a ∣ z → a < n

theorem exists_isDivisibilityBoundAt (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH)
    (ξ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (hd : IsDiscreteValuationRing ξ) (hξ : IsLocalSubalgebra ξ) {e : h.KH} (heξ : e ∈ ξ)
    (he : e ≠ 0) : ∃ n, IsDivisibilityBoundAt h MM ξ e n := by
  have hne : (⟨e, heξ⟩ : ξ) ≠ 0 := fun h0 => he (congrArg Subtype.val h0)
  obtain ⟨n, h1, h2⟩ := exists_divisibility_bound_of_isDiscreteValuationRing h MM ξ hξ ⟨e, heξ⟩ hne
  refine ⟨n, fun x hx a z hz hdz => h1 x ((mem_maximalIdeal x).2 hx) a ?_,
    fun c hc x hx => h2 c hc x ((mem_maximalIdeal x).2 hx)⟩
  have hze : z = ⟨e, heξ⟩ := Subtype.ext hz
  rw [← hze]
  exact hdz

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisibilityBound
