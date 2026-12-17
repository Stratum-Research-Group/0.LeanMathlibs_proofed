import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogRegularityOfSnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogRegularOfSnc

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem monomiallyBoundedNearOfSncStructure : MonomiallyBoundedNearOfSncStructure.{u} p := by
  intro K _ _ _ F hF a b ha hb C Ws Vs hD hab
  obtain ⟨⟨J, hJ, hWs⟩, hVW, hsnc, -, hnear⟩ := hD
  have hWm : F.IsBlowupModel Ws := ⟨J, hJ, hWs⟩
  obtain ⟨-, O', hO', hCO', hO'L⟩ := hnear
  refine ⟨⟨J, hJ⟩, hWs, Subtype.val ⁻¹' O', isOpen_induced (t := F.topology) hO', fun w hw => hCO' hw,
    fun w hw => ?_⟩
  have ht : w.1 ∈ F.tube Vs := hO'L ⟨hw, w.2⟩
  refine ⟨ht, ?_⟩
  obtain ⟨-, -, R, hRV, hc⟩ := ht
  have hRWs : R ∈ Ws := hVW.1 hRV
  have hRW : R ∈ normalizedBlowup F.X J := hWs ▸ hRWs
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := id hRW
  have hπX : ∀ R1 ∈ F.X, F.π R1 ⊆ R1 := fun R1 h => EmptyNormSphere.subset_of_isCoherentIdeal F.var F.idl h
  have h1 : (1 : K) ∉ pullback F.X F.π R := by
    intro h
    have hv := EmptyNormSphere.toFun_le_idealNorm_of_mem_pullback F hπX hc h
    have hL : idealNorm F.X F.π w.1 = Real.exp (-1) := w.2.2
    rw [w.1.one, hL] at hv
    linarith [exp_neg_one_lt_one]
  have hgood : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular (pullback F.X F.π) R := isLogRegular_of_isSncWithDivisors _ R _ rfl (hsnc R hRV h1)
  have hRg : R ∈ logRegularLocus F J := ⟨hRW, hgood⟩
  have hpR : ((p : ℕ) : K) ∈ pullback F.X F.π R := by
    have := F.pπ R0 hR0
    rw [hF.1] at this
    exact Submodule.subset_span ⟨R0, hR0, hd, this⟩
  have hp0 : ((p : ℕ) : K) ≠ 0 := by
    intro h0
    apply (Nat.cast_ne_zero.2 (Fact.out : Nat.Prime (p : ℕ)).ne_zero : ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ≠ 0)
    apply FaithfulSMul.algebraMap_injective (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K
    rw [map_natCast, map_zero]; exact h0
  have hopen : IsOpenSubspace Ws Ws := NormSphereGermAxioms.isOpenSubspace_self ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var hWm).1
  have key : ∀ c : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsAdmissibleIdeal F.X c → IsPrincipalAt (pullback F.X c) R → IsMonomiallyBoundedAt ⟨J, hJ⟩ c w := by
    intro c hcq ⟨g, hg⟩
    have hcos := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.pullbackIsQIdeal p K 0 F Ws Ws c hWm hopen hcq).2.2 R hRWs
    rw [hg, radicalIn_spanIn_singleton] at hcos
    have hg0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨-, n, hn⟩ := hcos hpR
      unfold spanIn at hn
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hn
      obtain ⟨r, hr⟩ := hn
      rw [smul_zero] at hr
      exact hp0 (pow_eq_zero_iff'.1 hr.symm).1
    exact EmptyNormSphere.isMonomiallyBoundedAt_of_pullback_eq_spanIn F ⟨J, hJ⟩ c (fun R1 h => EmptyNormSphere.subset_of_isCoherentIdeal F.var hcq.1 h) w hRg hc hg hg0 hcos
  exact ⟨(EmptyNormSphere.isMonomiallyBoundedAt_one_iff F ⟨J, hJ⟩ w).2 ⟨R, hRg, hc⟩, key a ha (hab R hRV).1, key b hb (hab R hRV).2⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
