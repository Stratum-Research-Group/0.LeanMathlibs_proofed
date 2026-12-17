import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceBoundaryRadicalProduct
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DropCoordinate
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullDomain
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceRadical

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem mem_span_singleton_iff_mem_spanIn {S : Subalgebra k L} (a z : S) :
    z ∈ Ideal.span {a} ↔ (z : L) ∈ spanIn S {(a : L)} := by
  rw [Ideal.mem_span_singleton', SncCoordinateDrop.mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, c.2, by rw [← hc]; rfl⟩
  · rintro ⟨c, hc, e⟩
    exact ⟨⟨c, hc⟩, Subtype.ext (by rw [e]; rfl)⟩

theorem one_mem_ideal_of_le [IsNoetherianRing k] (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms k) {X : PointSpace k L} {π : IdealSheaf k L} (hX : IsNormalVariety X) (hI : IsCoherentIdeal X π)
    {R R' : Subalgebra k L} (hRX : R ∈ X) (hR'X : R' ∈ X) (hRR' : R ≤ R') (h1 : (1 : L) ∈ π R) :
    (1 : L) ∈ π R' := by
  obtain ⟨A, hA, hRA, hAX⟩ := hv.pt hX hRX
  have hAR : A ≤ R := RadiusTorsor.le_of_mem_spec hRA
  have hR'A : R' ∈ spec A := hv.chart_mem hX hAX hR'X (hAR.trans hRR')
  obtain ⟨T, -, -, -, hsp⟩ := hI A hA hAX
  rw [hsp R hRA] at h1
  rw [hsp R' hR'A]
  exact ToricExtensionNormalizedBlowup.mem_spanIn_of_le hRR' h1

theorem isDVRSubalgebra_localizationAt_span_singleton [IsNoetherianRing k] {S : Subalgebra k L} (hS : IsChartPoint S) {a : S}
    (ha0 : (a : L) ≠ 0) (hP : (Ideal.span {a}).IsPrime) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (localizationAt S (Ideal.span {a})) := by
  have := hP
  have : IsNoetherianRing S := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isLocalSubalgebra_and_isNoetherianRing_of_isChartPoint hS).2.2.2.1
  have hmin : Ideal.span {a} ∈ (Ideal.span {a}).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    exact rfl
  have hh : (Ideal.span {a}).height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  have h0 : Ideal.span {a} ≠ ⊥ := by
    intro e
    have h := Ideal.mem_span_singleton_self a
    rw [e, Ideal.mem_bot] at h
    exact ha0 (congrArg Subtype.val h)
  have hD := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuativeCriterion.isDiscreteValuationRing_localizationAt_of_height_le_one hS _ hh h0
  obtain ⟨-, -, hF, hN, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isLocalSubalgebra_and_isNoetherianRing_of_isChartPoint (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuativeCriterion.isChartPoint_localizationAt hS (Ideal.span {a}))
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuativeCriterion.isValuationSubalgebra_of_isDiscreteValuationRing hF hD, hN, ⟨(a : L)⁻¹, fun hinv => ?_⟩⟩
  have hU : IsUnitIn (localizationAt S (Ideal.span {a})) (a : L) := ⟨Algebra.subset_adjoin (Or.inl a.2), ha0, hinv⟩
  exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_iff_not_isUnitIn_localizationAt hP a).1 (Ideal.mem_span_singleton_self a) hU

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceRadical
