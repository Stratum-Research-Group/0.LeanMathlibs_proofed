import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueSubalgebraNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncOfRegularSystemOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

theorem ringKrullDim_quotient_span_singleton_of_eq_succ {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] {x : A}
    (hx : x ∈ maximalIdeal A) (hx0 : x ≠ 0) {n : ℕ} (hd : ringKrullDim A = ((n + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (A ⧸ Ideal.span {x}) = (n : WithBot ℕ∞) := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RegularQuotient.ringKrullDim_quotient_span_singleton_add_one hx (mem_nonZeroDivisors_of_ne_zero hx0)
  rw [hd] at h
  generalize ringKrullDim (A ⧸ Ideal.span {x}) = a at h ⊢
  induction a using WithBot.recBotCoe with
  | bot => exact absurd h (by simp; exact WithBot.bot_ne_coe)
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      have h2 : ((⊤ + 1 : ℕ∞) : WithBot ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
      have h3 := WithBot.coe_injective h2
      simp at h3
      exact ENat.top_ne_natCast (n + 1) (by rw [h3]; norm_cast)
    | coe a =>
      have h' : a + 1 = n + 1 := by exact_mod_cast h
      have : a = n := by omega
      subst this
      rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
