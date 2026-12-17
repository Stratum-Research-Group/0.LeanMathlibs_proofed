import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundedLocalCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentChartResidueImage
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

def residueKernelComap (h : ComponentSetting p K) {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : A ≤ h.O) : Ideal A :=
  (RingHom.ker h.ρ).comap (Subalgebra.inclusion hA)

theorem isPrime_residueKernelComap (h : ComponentSetting p K) {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : A ≤ h.O) : (residueKernelComap h hA).IsPrime := by
  have := RingHom.ker_isPrime h.ρ
  exact Ideal.IsPrime.comap _

theorem localizationAt_residueKernelComap_le_component (h : ComponentSetting p K) {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : A ≤ h.O) :
    localizationAt A (residueKernelComap h hA) ≤ h.O := by
  unfold localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hA hx
  · have hb' : h.ρ (Subalgebra.inclusion hA b) ≠ 0 := fun h0 => hb (Ideal.mem_comap.2 (RingHom.mem_ker.2 h0))
    have hU : IsUnitIn h.O ((Subalgebra.inclusion hA b : h.O) : K) := not_not.1 fun hn => hb' ((h.res.2 _).2 hn)
    exact hU.2.2

set_option maxHeartbeats 1000000 in
theorem exists_normalizedBlowup_point_bijective_localization (h : ComponentSetting p K) [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]
    {j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hy : BlowupHypotheses h j0 MM JJ) (c : ChartDatum p K h.m)
    (hc : IsAdaptedChartDatum h MM c) (Q : Ideal (c.fractionChart ⧸ saturationKernelIdeal c.A c.fractionChart c.f c.g)) [hQ : Q.IsPrime] :
    ∃ hR1O : c.fractionChart ≤ h.O, ∃ T ∈ normalizedBlowup h.FH.X j0, ∃ φ : Localization.AtPrime Q →+* T, Function.Bijective φ ∧
      ∀ a : c.fractionChart, (φ (quotientStalkImage _ Q a) : h.KH) = h.ρ (Subalgebra.inclusion hR1O a) := by
  have hP0 := isPrime_residueKernelComap h hc.leO
  have hgO : c.g ∈ h.O := hc.leO hc.unitGenerator_mem_chartRing
  obtain ⟨hR1O, hker, hbl⟩ := NormalizedBlowupProperties.componentChartResidueImage p K h MM (localizationAt c.A (residueKernelComap h hc.leO)) c.A c.S c.f c.g hc.chart
    hc.inWa ⟨_, hP0, rfl⟩ (localizationAt_residueKernelComap_le_component h hc.leO) hc.off hc.divO hc.sfin hc.sA hc.gS
    (by rw [Set.insert_eq_of_mem hc.fS]; exact hc.preJ) hgO (hc.gunit hgO)
  let ψ₀ : c.fractionChart →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] h.KH := h.ρ.comp (Subalgebra.inclusion hR1O)
  have hrange : ψ₀.range = residueSubalgebra h.O h.ρ c.fractionChart := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Subalgebra.inclusion hR1O a, a.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let ψ : c.fractionChart →+* ψ₀.range := ψ₀.rangeRestrict.toRingHom
  have hψs : Function.Surjective ψ := AlgHom.rangeRestrict_surjective ψ₀
  have key : ∀ a : c.fractionChart, ψ a = 0 ↔ (a : K) ∈ saturationKernel c.A c.fractionChart c.f c.g := fun a => by
    rw [← hker a a.2 (hR1O a.2)]
    exact Subtype.ext_iff
  have hkerψ : saturationKernelIdeal c.A c.fractionChart c.f c.g = RingHom.ker ψ := by
    apply le_antisymm
    · rw [saturationKernelIdeal, Ideal.span_le]
      intro a ha
      exact RingHom.mem_ker.2 ((key a).2 ha)
    · intro a ha
      exact Ideal.subset_span ((key a).1 (RingHom.mem_ker.1 ha))
  let e1 : (c.fractionChart ⧸ saturationKernelIdeal c.A c.fractionChart c.f c.g) ≃+* ψ₀.range :=
    (Ideal.quotEquivOfEq hkerψ).trans (RingHom.quotientKerEquivOfSurjective hψs)
  have he1 : ∀ a : c.fractionChart, ((e1 (Ideal.Quotient.mk _ a) : ψ₀.range) : h.KH) = h.ρ (Subalgebra.inclusion hR1O a) :=
    fun a => by
      rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
      rfl
  let q : Ideal ψ₀.range := Q.comap e1.symm
  have hq : q.IsPrime := Ideal.IsPrime.comap _
  have hmap : Q.primeCompl.map e1.toMonoidHom = q.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e1.symm (e1 x) ∉ Q
      rw [RingEquiv.symm_apply_apply]
      exact hx
    · intro hy'
      exact ⟨e1.symm y, hy', e1.apply_symm_apply y⟩
  let φ1 : Localization.AtPrime Q ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q) (Localization.AtPrime q) e1 hmap
  have hAR : ψ₀.range ≤ localizationAt ψ₀.range q := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.le_localizationAt _ q
  let _ : Algebra ψ₀.range (localizationAt ψ₀.range q) := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (localizationAt ψ₀.range q) q := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isLocalization_atPrime_localizationAt hq hAR
  let e2 : Localization.AtPrime q ≃ₐ[ψ₀.range] localizationAt ψ₀.range q := IsLocalization.algEquiv q.primeCompl _ _
  refine ⟨hR1O, localizationAt ψ₀.range q, ?_, e2.toRingEquiv.toRingHom.comp φ1.toRingHom,
    e2.toRingEquiv.bijective.comp φ1.bijective, fun a => ?_⟩
  · rw [← hy.bl]
    exact hbl _ (hrange ▸ ⟨q, hq, rfl⟩)
  · have h1 : φ1 (quotientStalkImage _ Q a) = algebraMap ψ₀.range (Localization.AtPrime q) (e1 (Ideal.Quotient.mk _ a)) :=
      IsLocalization.ringEquivOfRingEquiv_eq hmap _
    have h2 := e2.commutes (e1 (Ideal.Quotient.mk _ a))
    change ((e2 (φ1 (quotientStalkImage _ Q a)) : localizationAt ψ₀.range q) : h.KH) = _
    rw [h1, h2, ← he1 a]
    rfl

def BlowupPointLiesOverBoundary (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ → ∀ (c : ChartDatum p K h.m), IsAdaptedChartDatum h MM c → ∀ (e : ℕ) (P : Ideal (c.blowupChart e)) [P.IsPrime],
      c.quotientCoordinate e ∈ P → (∃ hπ : c.π₀ ∈ c.blowupChart e, (⟨c.π₀, hπ⟩ : c.blowupChart e) ∈ P) →
      ∀ (Q : Ideal (c.fractionChart ⧸ saturationKernelIdeal c.A c.fractionChart c.f c.g)) [Q.IsPrime],
        Q.comap (Ideal.Quotient.mk (saturationKernelIdeal c.A c.fractionChart c.f c.g)) =
          P.comap (Subalgebra.inclusion (c.fractionChart_le_blowupChart e)) →
      ∀ T ∈ normalizedBlowup h.FH.X j0, ∀ φ : Localization.AtPrime Q →+* T, Function.Bijective φ →
        (∀ a : c.fractionChart, ∀ ha : (a : K) ∈ h.O, (φ (quotientStalkImage _ Q a) : h.KH) = h.ρ ⟨a, ha⟩) →
        (1 : h.KH) ∉ pullback h.FH.X h.FH.π T

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors
