import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableModelGoodNearStructure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MinimalMonomialSupport
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
universe u
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealCosupport

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem subset_pullback_of_mem {X : PointSpace Λ K} {J : IdealSheaf Λ K} {R : Subalgebra Λ K} (hR : R ∈ X) : J R ⊆ pullback X J R :=
  fun _ hf => Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩

theorem radicalIn_spanIn_singleton_subset {R : Subalgebra Λ K} {g : K} : radicalIn R (spanIn R {g}) ⊆ radicalIn R {g} := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  simpa only [spanIn, Submodule.span_eq] using hn

theorem isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {c : IdealSheaf Λ K} (hc : F.IsAdmissibleIdeal F.X c) : IsCosupportedIn F.X c F.π :=
  fun R hR => (subset_pullback_of_mem hR).trans (hc.2.2 R hR)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealCosupport

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealCosupport

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem existsModelMonomiallyBoundedEverywhere : ExistsModelMonomiallyBoundedEverywhere.{u} p := by
  intro K _ _ _ F hF hπ a b ha hb
  have hM : ModelProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p
  have hI : IdealsCosupportedInBoundary F ![a, b] := by
    intro i
    fin_cases i
    · exact ⟨ha.1, isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal ha⟩
    · exact ⟨hb.1, isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal hb⟩
  obtain ⟨J, hJ, hW⟩ := PrincipalLogResolutionSaturation.logPrincipalization_of_boundaryContainsParameters.{u} p K F hF.1 (hF.2.2.1 rfl) hF.2.1 hπ 2 ![a, b] hI
  have hmod : F.IsBlowupModel (normalizedBlowup F.X J) := ⟨J, hJ, rfl⟩
  have hop : IsOpenSubspace (normalizedBlowup F.X J) (normalizedBlowup F.X J) := NormSphereGermAxioms.isOpenSubspace_self (hM.var hmod).1
  have hp0 : ((F.p : ℕ) : K) ≠ 0 := by
    rw [← map_natCast (algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) F.p]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)).2
      (Nat.cast_ne_zero.2 F.p_prime.ne_zero)
  refine ⟨⟨J, hJ⟩, fun w => ?_⟩
  obtain ⟨R, ⟨hR, hc⟩, -⟩ := hM.centre hmod w.2.1
  obtain ⟨hsnc, hprin⟩ := hW R hR
  have hgood : R ∈ logRegularLocus F J := ⟨hR, by obtain ⟨C, -⟩ := hsnc.1; exact ⟨C⟩⟩
  have hpR : ((F.p : ℕ) : K) ∈ pullback F.X F.π R := by
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
    exact ToricChart.ToroidalChartNeighborhood.natCast_mem_pullback F.pπ hR₀ hd
  have key : ∀ c : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsAdmissibleIdeal F.X c → IsPrincipalAt (pullback F.X c) R → IsMonomiallyBoundedAt ⟨J, hJ⟩ c w := by
    intro c hcq ⟨g, hg⟩
    have hcos : pullback F.X F.π R ⊆ radicalIn R (pullback F.X c R) := (hM.pullbackIdealQuasiCoherent K 0 F _ _ c hmod hop hcq).2.2 R hR
    have hrad : pullback F.X F.π R ⊆ radicalIn R {g} := by
      rw [hg] at hcos; exact hcos.trans radicalIn_spanIn_singleton_subset
    have hg0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨-, n, hn⟩ := hrad hpR
      simp only [spanIn, Submodule.span_zero_singleton, Submodule.bot_coe, Set.mem_singleton_iff] at hn
      exact hp0 (eq_zero_of_pow_eq_zero hn)
    exact EmptyNormSphere.isMonomiallyBoundedAt_of_pullback_eq_spanIn F ⟨J, hJ⟩ c (fun R0 h => EmptyNormSphere.subset_of_isCoherentIdeal F.var hcq.1 h) w hgood hc hg hg0 hrad
  exact ⟨(EmptyNormSphere.isMonomiallyBoundedAt_one_iff F ⟨J, hJ⟩ w).2 ⟨R, hgood, hc⟩, key a ha (hprin 0), key b hb (hprin 1)⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
