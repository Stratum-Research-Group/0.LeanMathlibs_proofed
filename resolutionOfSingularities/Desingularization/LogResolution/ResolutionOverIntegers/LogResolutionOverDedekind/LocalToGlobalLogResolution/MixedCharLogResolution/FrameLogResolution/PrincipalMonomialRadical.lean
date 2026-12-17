import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomialDirectImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PullbackSpanOfDominates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodSetOfToricAdicChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CoherentPullbackFaithful
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SubBoundaryLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalCosupportedMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ValuativeCriterionIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ContractionMaxIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalMonomialIdeal

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]
variable {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem isMonomialAt_and_subset_radicalIn_of_isPrincipalAt (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {m : ℕ} {D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)}
    {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hGS : IsGoodChartSpace p F D V) {J J₀ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hJ : IsCoherentIdeal V J)
    (hcos : IsCosupportedIn V J (pullback F.X F.π)) {R₁ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR₁ : R₁ ∈ normalizedBlowup V J₀)
    (hpr : IsPrincipalAt (pullback V J) R₁) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback F.X F.π) D (pullback V J) R₁ ∧ pullback F.X F.π R₁ ⊆ radicalIn R₁ (pullback V J R₁) := by
  have hVv : IsNormalVariety V := hGS.2.2.1
  obtain ⟨g, hg⟩ := hpr
  obtain ⟨R, hR, j, -, -, A, -, hA, hd⟩ := hR₁
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hlocR₁ : IsLocalSubalgebra R₁ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec hB hA
  obtain ⟨A₂, -, hA₂, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).pt hVv hR
  have hlocR : IsLocalSubalgebra R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec hB hA₂
  obtain ⟨R₀, hR₀, hd₀⟩ := hGS.2.2.2.1 R hR
  obtain ⟨g₀, hg₀⟩ := (hGS.2.2.2.2 R hR).2.2
  have e1 := RadicalPullbackPowers.pullback_eq_spanIn_of_dominates p F.var F.π hlocR₁ hR₀ (RadicalPullbackPowers.dominates_trans p hd hd₀)
  have e2 := RadicalPullbackPowers.pullback_eq_spanIn_of_dominates p F.var F.π hlocR hR₀ hd₀
  have hP : pullback F.X F.π R₁ = spanIn R₁ {g₀} := by
    rw [e1, ← LogBlowupSequence.spanIn_spanIn_of_le hd.1 (F.π R₀), ← e2, hg₀, LogBlowupSequence.spanIn_spanIn_of_le hd.1]
  have eJ : pullback V J R₁ = spanIn R₁ (J R) := RadicalPullbackPowers.pullback_eq_spanIn_of_dominates p hVv J hlocR₁ hR hd
  have hgmem : g ∈ pullback V J R₁ := by rw [hg]; exact Submodule.subset_span rfl
  have hgR₁ : g ∈ R₁ := BoundaryIdealNonUnits.pullback_subset hVv hJ R₁ hgmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨A', hA', hRA', hsub⟩ := BoundaryIdealNonUnits.exists_isNormalAffineChart_of_mem hVv hR
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hJ A' hA' hsub
    have hfJ : f ∈ J R := by rw [hS R hRA']; exact Submodule.subset_span hfS
    have hf1 : f ∈ pullback V J R₁ := by
      rw [eJ]; exact Submodule.subset_span hfJ
    rw [hg, RestrictDivisors.mem_spanIn_singleton_iff] at hf1
    obtain ⟨r, -, rfl⟩ := hf1
    exact hf0 (mul_zero r)
  have hg₀R : g₀ ∈ pullback F.X F.π R := by rw [hg₀]; exact Submodule.subset_span rfl
  obtain ⟨-, n, hn⟩ := hcos R hR hg₀R
  have hn₁ : g₀ ^ n ∈ spanIn R₁ {g} := by
    rw [← hg, eJ, ← LogBlowupSequence.spanIn_spanIn_of_le hd.1 (J R)]
    exact Submodule.subset_span hn
  have hg₀R₁ : g₀ ∈ R₁ := hd.1 (BoundaryIdealNonUnits.pullback_subset F.var F.idl R hg₀R)
  have hrad : pullback F.X F.π R₁ ⊆ radicalIn R₁ {g} := by
    rw [hP]
    refine PrincipalCosupportMonomial.spanIn_subset_radicalIn hgR₁ ?_
    rintro x rfl
    exact ⟨hg₀R₁, n, hn₁⟩
  refine ⟨principalCosupportedIsMonomial p K (pullback F.X F.π) D (pullback V J) R₁ g hgR₁ hg0 hg hrad, ?_⟩
  rw [hg]
  intro x hx
  obtain ⟨hxR, k, hk⟩ := hrad hx
  exact ⟨hxR, k, by rw [RestrictDivisors.spanIn_spanIn]; exact hk⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalMonomialIdeal
