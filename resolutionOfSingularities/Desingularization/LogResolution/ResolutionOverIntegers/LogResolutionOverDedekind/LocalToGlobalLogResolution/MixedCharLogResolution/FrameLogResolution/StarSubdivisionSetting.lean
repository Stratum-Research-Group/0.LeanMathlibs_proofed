import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FramedDivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FramedDivisorCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ShrunkChartStrata
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartLogCoordinates
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem exists_toricLogChart_divisorChartStructureAt {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ} (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
    (hGS : IsGoodChartSpace p F D V) (η : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (hηV : η ∈ V) (h1η : (1 : K) ∉ pullback F.X F.π η)
    (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (hR : R ∈ V) (hRη : R ≤ η) :
    ∃ (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
      (W : Fin d → K) (a₀ : Fin r → ℤ),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.IsToricLogChart (divisorChartStructureAt p ⟨K, F, nD, D⟩) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) A e Q y W a₀ ∧
      spec A ⊆ V ∧ R ∈ spec A ∧ (∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0) ∧
      (∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D), R₁ ≤ ρ → R ≤ ρ) := by
  have hA := chartLogCoordinatesAtGeneralizations_powerSeriesBaseRing.{u} p (faceBasisMonomialsPrime_powerSeriesBaseRing.{u} p)
  have hS := chartLogCoordinatesOfStratum.{u} p
  have h1R := one_not_mem_pullback_of_le hGS hηV h1η hR hRη
  obtain ⟨A₀, r, Q, e, α, β, hA₀, hRA₀, -, ⟨T₀⟩, hb₀, hnu, hcs₀⟩ :=
    exists_centered_chart_inside p K F D V hGS R hR h1R
  obtain ⟨A, hAc, hRA, -, hAV, ⟨T⟩, hb, hcs, havoid⟩ := exists_shrunk_chart_with_strata_above hGS hR hA₀ hRA₀ T₀ hb₀ hcs₀
  have hpts : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasLogCoordinatesOnUnitLocus (pullback F.X F.π) D A Q e α := by
    rw [hasLogCoordinatesOnUnitLocus_iff]
    intro u hu hαu
    obtain ⟨ρ, hρ, huρ, himp⟩ := hS K F D V hGS A Q e α β hAc hAV T hb u hu hαu
    have hRρ : R ≤ ρ := havoid u hu ρ hρ huρ
    have hAρ : A ≤ ρ := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p).spec_iff.1 hu).2.1.trans huρ
    have hρA : ρ ∈ spec A := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p).chart_mem hGS.2.2.1 hAV hρ.1 hAρ
    exact himp (hA K F D V hGS A Q e α β hAc hAV T hb R hRA hnu hcs ρ hρA hRρ
      (BoundaryIdealCoherence.isUnitIn_of_le huρ hαu))
  refine ⟨A, r, 0, 0, e, Q, Fin.elim0, Fin.elim0, β, ?_, hAV, hRA, ?_, havoid⟩
  · refine ⟨hAc, T.toric.1, T.toric.2.1, T.toric.2.2, ?_, ?_, T.βint.1, T.βint.2, fun R' hR' => (hb R' hR').2⟩
    · exact ⟨F, nD, D, α, rfl, hGS.1, hGS.2.1, fun R' hR' => hGS.2.2.2.1 R' (hAV hR'), rfl, ⟨T⟩, hb,
        isSncWithDivisors_of_isUnitIn_unitMonomial hGS hAV hb, hpts⟩
    · intro a ha
      change unitMonomial e a ∈ A
      exact T.emem a ha
  · intro a ha hu
    by_contra h0
    exact (hcs.2.1 a ha h0).2 hu

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart in
theorem starSubdivisionSetting_divisorChartStructureAt (hL : ChartToricBoundaryLocalProperties.{u} p) {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (hGS : IsGoodChartSpace p F D V)
    (η : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (hηV : η ∈ V) (h1η : (1 : K) ∉ pullback F.X F.π η) :
    StarSubdivisionSetting (divisorChartStructureAt p ⟨K, F, nD, D⟩) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) V η where
  var := hGS.2.2.1
  sub := boundaryIdealWithDivisors_subset p F D
  span := fun _ => spanIn_spanIn_of_le le_rfl _
  idl := isCoherentBoundaryIdeal p K F D V hGS
  good := fun R hR => (hGS.2.2.2.2 R hR).2.1
  fin := hL.fin K F D V hGS
  div := hL.div K F D V hGS
  gen := hL.gen K F D V hGS
  face := hL.face K F D V hGS
  uniq := hL.uniq K F D V hGS
  strata := hL.strata K F D V hGS
  chartAt := exists_toricLogChart_divisorChartStructureAt p F D V hGS η hηV h1η
  radicalIn_blowupChart := fun J hJ hJoff A r c d e Q y W a₀ hch hAV =>
    radicalBoundaryOnBlowupChart p K F D V hGS η hηV h1η J hJ hJoff A r c d e Q y W a₀ (isToricLogChart_of_divisorChartStructure p (isToricLogChart_divisorChartStructure_of_divisorChartStructureAt hch)) hAV

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FramedDivisorCharts
