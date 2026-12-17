import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharInBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FaceIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartMonomialExpansionPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialFacePrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharNonUnit
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceIdeal

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CenteredChartMonomials

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem exists_spec_face_of_isGoodChartSpace {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)} {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hV : IsGoodChartSpace p F D V) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V) (h1 : (1 : K) ∉ pullback F.X F.π R)
    (C : LogCoordinates R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R)) (G : AddSubmonoid (Fin C.r → ℤ)) (hGQ : G ≤ C.Q)
    (hface : ∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ G → a ∈ G) :
    ∃ η ∈ spec R, (∀ a ∈ G, IsUnitIn η (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a)) ∧
      ∀ R' ∈ spec R, ((∀ a ∈ C.Q, a ∉ G → ¬ IsUnitIn R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a)) ↔ R' ≤ η) := by
  obtain ⟨hOK, hDD, -, -, hpts⟩ := hV
  obtain ⟨⟨-, hC⟩, hGDP⟩ := hpts R hR
  obtain ⟨A, r, Q, e, α, β, hch, hRA, ⟨T⟩, hb, -⟩ := hC.resolve_left (fun h => h1 h.1)
  have hpn : ¬ IsUnit ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
    have h := F.p_nonunit
    rwa [hOK.1] at h
  have hGen : IsGeneratedOn A (pullback F.X F.π) {unitMonomial e α} :=
    ⟨Set.singleton_subset_iff.2 (unitMonomial_mem T), fun R' hR' => (hb R' hR').1⟩
  obtain ⟨s, hsA, hsU, α', β', ⟨T'⟩, -, hnu', -⟩ :=
    (Fact.out : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)).ex p.p p.κ p.red p.e p.m0 p.s p.parameters p.φ p.hB K (pullback F.X F.π) D A R {unitMonomial e α} hpn hch hRA
      (Set.finite_singleton _) hGen (natCast_mem_boundaryIdeal_of_mem_spec T hb)
      (fun R' hR' i => ResidueCharacteristicBoundary.algebraMap_mem_pullback_boundaryIdeal_of_ne_zero F (hOK.2.2.1 rfl) (natCast_mem_boundaryIdeal_of_mem_spec T hb R' hR') (ResidueCharacteristicBoundary.residueChar_cast_ne_zero p K) i) h1 hGDP (fun i => (hDD.1 i).1)
      (fun i O hO => ((hDD.1 i).2 O hO).2.1) C
  have hs0 : s ≠ 0 := hsU.2.1
  obtain ⟨-, hspec⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hch hsA hs0
  have hRs : R ∈ spec (away A s) := by
    rw [hspec]
    exact ⟨hRA, hsU⟩
  have hunit : ∀ a ∈ C.Q, IsUnitIn R (unitMonomial C.e a) → a ∈ G := by
    intro a ha hU
    have : a = 0 := C.inj a ha 0 C.Q.zero_mem _ hU (by
      show unitMonomial C.e a = unitMonomial C.e a * unitMonomial C.e 0
      rw [unitMonomial_zero, mul_one])
    rw [this]
    exact G.zero_mem
  have hPp := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.isPrime_span_unitMonomial_not_mem_face (chartMonomialExpansionProperties_powerSeriesBaseRing p) Fact.out hpn T' hRs hnu' G
    hface hunit
  have hd := (chartMonomialExpansionProperties_powerSeriesBaseRing p K (away A s) p C.Q C.e α' β' Fact.out hpn T' R hRs hnu').2.2.2.2.1
  have hmemR : ∀ a ∈ C.Q, unitMonomial C.e a ∈ R := fun a ha => C.mem a ha
  refine exists_spec_of_faceIdeal_isPrime C.Q C.e G hGQ hmemR hPp (fun a haF hmem => ?_)
  have ha : a ∈ C.Q := hGQ haF
  let E : Set (Fin C.r → ℤ) := {b | b ∈ C.Q ∧ b ∉ G}
  have hE : IsMonoidIdeal C.Q E := ⟨fun b hb => hb.1, fun b hb c hc =>
    ⟨C.Q.add_mem hb.1 hc, fun h => hb.2 (hface b hb.1 c hc h)⟩⟩
  have hin : unitMonomial C.e a ∈ monomialSpanOfSet R C.e E := by
    have h1 : ∀ y : R, (∃ b ∈ C.Q, b ∉ G ∧ (y : K) = unitMonomial C.e b) →
        (y : K) ∈ {f | ∃ q ∈ E, f = unitMonomial C.e q} := fun y ⟨b, hb, hbF, hy⟩ => ⟨b, ⟨hb, hbF⟩, hy⟩
    have hmem' : (⟨unitMonomial C.e a, hmemR a ha⟩ : R) ∈
        Ideal.span {y : R | (y : K) ∈ {f | ∃ q ∈ E, f = unitMonomial C.e q}} :=
      Ideal.span_mono (fun y hy => h1 y hy) hmem
    exact coe_mem_spanIn_of_mem_ideal_span hmem'
  obtain ⟨b, hb, hbU, hab⟩ := ((hd E hE a ha).1 hin)
  exact hab.2 (G.add_mem haF (hunit b hb hbU))

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceIdeal
