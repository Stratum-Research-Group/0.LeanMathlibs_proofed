import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DVRSubalgebraExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem traceComponentThroughResidueSubsingleton : TraceComponentThroughResidueSubsingleton.{u} p := by
  intro K _ _ _ F hF m D hD hS O hO KH _ _ _ ρ hρ R hRX hR1 hRO i
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  obtain ⟨hOX, hODVR, hO1⟩ := (hD.1 0).2 O hO
  have hmem : ∀ S' ∈ {S' | S' ∈ traceDivisors F D O ρ i ∧ residueSubalgebra O ρ R ≤ S'}, ∃ O₂ ∈ D i.succ, R ≤ O₂ ∧
      ∃ q : Ideal R, q ∈ (centerIdeal R O ⊔ centerIdeal R O₂).minimalPrimes ∧ S' = residueSubalgebra O ρ (localizationAt R q) := by
    rintro S' ⟨⟨R', hR'X, hR'1, hR'O, ⟨O₂, hO₂, hne, hR'O₂⟩, rfl, hdvr⟩, hle⟩
    obtain ⟨A', hA', hR'A', -⟩ := hv.pt F.var hR'X
    have hR'l : IsLocalSubalgebra R' := (hb.pt ⟨A', hA', hR'A'⟩).1
    have hS'l : IsLocalSubalgebra (residueSubalgebra O ρ R') := (hb.val hdvr.1).1
    have hRR' : R ≤ R' := le_of_residueSubalgebra_le hb hv hρ.2 F.var hRX hR'X hRO hR'O hS'l hR'l hle
    have hR's : R' ∈ spec R := (hv.gen F.var hRX).2 ⟨hR'X, hRR'⟩
    obtain ⟨q, hqp, hq, hR'q, -⟩ := hb.atPrime hRR' hR's
    have hmin : q ∈ (centerIdeal R O ⊔ centerIdeal R O₂).minimalPrimes :=
      @mem_minimalPrimes_centerIdeal_sup _ _ _ _ _ hb R R' O O₂ hR's hR'O hR'O₂ q hqp hq
        (exists_eq_add_mul_of_mem_nonUnitsIn_of_isDVRSubalgebra p F hD hO hρ hR'X hR'1 hR'O hO₂ hne hR'O₂ hdvr)
    exact ⟨O₂, hO₂, hRR'.trans hR'O₂, q, hmin, by rw [← hR'q]⟩
  obtain ⟨A, hA, hRA, -⟩ := hv.pt F.var hRX
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have : IsLocalRing R := isLocalRing_of_isChartPoint hpt
  have : IsNoetherianRing R := isNoetherianRing_of_isChartPoint hpt
  obtain ⟨⟨C, hC⟩, -⟩ := hD.2 R hRX hR1
  have hx := boundaryEquation_mem C hC
  have hPA : ∀ {O' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (c : Fin C.r),
      (∀ f : R, (f : K) ∈ nonUnitsIn O' ↔ f ∈ Ideal.span {(⟨C.boundaryEquation c, hx c⟩ : R)}) →
      centerIdeal R O' = Ideal.span {(⟨C.boundaryEquation c, hx c⟩ : R)} := by
    intro O' c h
    refine le_antisymm (Ideal.span_le.2 fun f hf => (h f).1 hf) (Ideal.span_le.2 ?_)
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact Ideal.subset_span ((h _).2 (Ideal.subset_span rfl))
  have hcomp : ∀ {O' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {j : Fin (m + 1)}, O' ∈ D j → R ≤ O' →
      ∃ c : Fin C.r, centerIdeal R O' = Ideal.span {(⟨C.boundaryEquation c, hx c⟩ : R)} := by
    intro O' j hO' hRO'
    obtain ⟨hO'X, hO'DVR, -⟩ := (hD.1 j).2 O' hO'
    have hO'R : O' ∈ spec R := (hv.gen F.var hRX).2 ⟨hO'X, hRO'⟩
    obtain ⟨c, -, hkc⟩ := exists_nonUnitsIn_iff_mem_span_boundaryEquation C hC hRO' ((hb.spec_iff).1 hO'R).2 hO'DVR.1
      (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn p F D hRX hO' hRO' ((hb.spec_iff).1 hO'R).1)
    exact ⟨c, hPA c hkc⟩
  have hJ : ∀ {O₂ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, O₂ ∈ D i.succ → R ≤ O₂ → (centerIdeal R O ⊔ centerIdeal R O₂).IsPrime := by
    intro O₂ hO₂ hRO₂
    obtain ⟨a, ha⟩ := hcomp hO hRO
    obtain ⟨b, hb'⟩ := hcomp hO₂ hRO₂
    rw [ha, hb']
    have := isPrime_span_image_comp_inl (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hC) (span_maximalIdealGenerators C hC) C.dim {a, b}
    rw [Set.image_pair, Ideal.span_insert] at this
    exact this
  intro S₁ h₁ S₂ h₂
  obtain ⟨O₁, hO₁, hRO₁, q₁, hq₁, rfl⟩ := hmem S₁ h₁
  obtain ⟨O₂, hO₂, hRO₂, q₂, hq₂, rfl⟩ := hmem S₂ h₂
  have hO12 : O₁ = O₂ := (hD.2 R hRX hR1).2 i.succ ⟨hO₁, hRO₁⟩ ⟨hO₂, hRO₂⟩
  subst hO12
  have := hJ hO₁ hRO₁
  rw [Ideal.minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff] at hq₁ hq₂
  rw [hq₁, hq₂]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
