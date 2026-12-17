import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ExtensionRegularAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.QuotientPrimeLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncAtChartLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

def IsSaturationExponent {m : ℕ} (c : ChartDatum p K m) (d : ℕ) : Prop :=
  ∀ r ∈ saturationKernel c.A c.fractionChart c.f c.g, ∃ s ∈ c.fractionChart, c.g ^ d * r = c.f * s

theorem IsSaturationExponent.mono {m : ℕ} {c : ChartDatum p K m} {d d' : ℕ} (hs : IsSaturationExponent c d) (hdd : d ≤ d') (hg : c.g ∈ c.A) :
    IsSaturationExponent c d' := by
  intro r hr
  obtain ⟨s, hs, hrs⟩ := hs r hr
  refine ⟨c.g ^ (d' - d) * s, c.fractionChart.mul_mem (c.fractionChart.pow_mem (c.chartRing_le_fractionChart hg) _) hs, ?_⟩
  calc c.g ^ d' * r = c.g ^ (d' - d) * (c.g ^ d * r) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hdd]
    _ = c.f * (c.g ^ (d' - d) * s) := by rw [hrs]; ring

theorem inclusion_mem_of_quotientCoordinate_mem {m : ℕ} {c : ChartDatum p K m} {e : ℕ} (P : Ideal (c.blowupChart e)) (hu : c.quotientCoordinate e ∈ P) (r : c.fractionChart) (y : K)
    (hy : y ∈ c.blowupChart e) (hry : (r : K) = c.f / c.g ^ e * y) : Subalgebra.inclusion (c.fractionChart_le_blowupChart e) r ∈ P := by
  have heq : Subalgebra.inclusion (c.fractionChart_le_blowupChart e) r = c.quotientCoordinate e * ⟨y, hy⟩ := by
    apply Subtype.ext
    rw [Subalgebra.coe_inclusion, hry]
    rfl
  rw [heq]
  exact P.mul_mem_right _ hu

theorem exists_eq_div_pow_mul_of_mem_saturationKernel {m : ℕ} {c : ChartDatum p K m} {d e : ℕ} (hSA : c.S ⊆ c.A) (hfA : c.f ∈ c.A) (hgA : c.g ∈ c.A)
    (hg0 : c.g ≠ 0) (hde : d ≤ e)
    (hs : ∀ r ∈ saturationKernel c.A (adjoinFractions c.A c.S c.g) c.f c.g, ∃ s ∈ adjoinFractions c.A c.S c.g, c.g ^ d * r = c.f * s)
    (r : K) (hr1 : r ∈ adjoinFractions c.A c.S c.g) (hr : r ∈ saturationKernel c.A (adjoinFractions c.A c.S c.g) c.f c.g) :
    ∃ y ∈ adjoinFractions (adjoinFractions c.A c.S c.g) {c.f} (c.g ^ e), r = c.f / c.g ^ e * y :=
  ((extensionChartDecomposition c.A c.S c.f c.g d e hSA hfA hgA hg0 hde hs).2.2 r hr1).2 hr

theorem saturationKernelIdeal_le_comap_of_quotientCoordinate_mem {m : ℕ} {c : ChartDatum p K m} {d e : ℕ} (hSA : c.S ⊆ c.A) (hfA : c.f ∈ c.A) (hgA : c.g ∈ c.A)
    (hg0 : c.g ≠ 0) (hde : d ≤ e) (hs : IsSaturationExponent c d) (P : Ideal (c.blowupChart e)) (hu : c.quotientCoordinate e ∈ P) :
    saturationKernelIdeal c.A c.fractionChart c.f c.g ≤ P.comap (Subalgebra.inclusion (c.fractionChart_le_blowupChart e)) := by
  unfold saturationKernelIdeal
  refine Ideal.span_le.2 fun r hr => ?_
  have hr' : (r : K) ∈ saturationKernel c.A (adjoinFractions c.A c.S c.g) c.f c.g := hr
  obtain ⟨y, hy, hry⟩ := exists_eq_div_pow_mul_of_mem_saturationKernel hSA hfA hgA hg0 hde hs (r : K) r.2 hr'
  rw [SetLike.mem_coe, Ideal.mem_comap]
  exact inclusion_mem_of_quotientCoordinate_mem P hu r y hy hry

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses
