import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalOfSnc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealPrincipalAtSnc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AwayChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsHomogeneousNormalLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsNormalChartInSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.FrobeniusLiftMinors end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.FrobeniusLiftMinors

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.existsNormalChartInSncLocus_of_regularLocalSubalgebraIsNormal (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hSN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsBasicOpenIsSncAt Λ t) (hRsp : RegularSystemOfParametersOpen Λ) (hRN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.RegularLocalSubalgebraIsNormal Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ExistsNormalChartInSncLocus Λ p κ red s t φ := by
  classical
  intro hFrobeniusLiftBase hJ hFN
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hFrobeniusLiftBase
  haveI := hFrobeniusLiftBase.isDomain
  haveI := hFrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase
  haveI := hFrobeniusLiftBase.charZero
  intro D P A hAc hAVL hAη R' hR'X hR'B
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ
  have hfr := isFractionField_imageInResidueField hFrobeniusLiftBase hFN P hAVL hAη
  have hfg := imageInResidueField_fg P.η P.ρ hAc.1 hAη
  have hBn := isNoetherianRing_imageInResidueField P.η P.ρ hAc.1 hAη
  obtain ⟨-, -, -, -, hsnc, -⟩ := hR'X
  have hN := isNormal_of_isSncAt hFrobeniusLiftBase hRN hfr hBn hR'B hsnc
  obtain ⟨h, hhB, hhu, hCc⟩ := exists_isUnitIn_isNormalAffineChart_away hFrobeniusLiftBase hFN hfg hfr hR'B hN
  have h0 := hhu.2.1
  have hR'C : R' ∈ spec (away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) h) :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hhB h0 hR'B hhu
  have hCB : ∀ R'' ∈ spec (away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) h),
      R'' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) ∧ IsUnitIn R'' h :=
    fun R'' hR'' => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hFrobeniusLiftBase hhB h0 hR''
  have hpt : ∀ R'' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A),
      ∃ R₂ ∈ spec A, R₂ ≤ P.η ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ R₂ = R'' :=
    fun R'' hR'' => exists_mem_spec_imageInResidueField_eq P.η P.ρ hFrobeniusLiftBase P.ker hAη hR''
  obtain ⟨SA, hSAf, hSAA, -, hSAg⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.isCoherentIdeal_pullbackBoundaryIdeal hFrobeniusLiftBase hFN D A hAc hAVL
  have hBC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A ≤ away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) h :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ h
  have hgen : IsGeneratedOn (away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) h) P.boundaryIdeal (imageOfSet P.η P.ρ SA) := by
    refine ⟨(imageOfSet_subset_imageInResidueField P.η P.ρ hSAA).trans hBC, fun R'' hR'' => ?_⟩
    obtain ⟨R₂, hR₂A, hR₂η, rfl⟩ := hpt R'' (hCB R'' hR'').1
    exact boundaryIdeal_imageInResidueField_eq_spanIn hFrobeniusLiftBase hFN P (hAVL hR₂A) hR₂η (hSAA.trans (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR₂A)) (hSAg R₂ hR₂A)
  have hp : ∀ R'' ∈ spec (away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) h),
      ((D.Hp.F.p : ℕ) : P.K') ∈ P.boundaryIdeal R'' := by
    intro R'' hR''
    obtain ⟨R₂, hR₂A, hR₂η, rfl⟩ := hpt R'' (hCB R'' hR'').1
    exact residueChar_mem_boundaryIdeal_imageInResidueField hFrobeniusLiftBase hFN P (hAVL hR₂A) hR₂η
  have ht : ∀ R'' ∈ spec (away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) h),
      ∀ i, algebraMap Λ P.K' (t i) ∈ P.boundaryIdeal R'' := by
    intro R'' hR'' i
    obtain ⟨R₂, hR₂A, hR₂η, rfl⟩ := hpt R'' (hCB R'' hR'').1
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := id (hAVL hR₂A)
    exact Submodule.subset_span ⟨algebraMap Λ P.η (t i), R₂, hAVL hR₂A, hR₂η,
      Submodule.subset_span ⟨R₀, hR₀, hdom, D.Hp.boundaryContainsParameters R₀ hR₀ i⟩, fun y hy => ⟨y, hy, rfl⟩,
      (P.ρ.commutes _).symm⟩
  obtain ⟨s₁, hs₁C, hs₁u, hall₁⟩ := hSN P.K' P.boundaryIdeal _ R' (imageOfSet P.η P.ρ SA) D.Hp.F.p D.Hp.F.p_prime
    D.Hp.F.p_nonunit hCc hR'C (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.imageOfSet_finite P.η P.ρ hSAf) hgen hp ht hsnc
  obtain ⟨r, c, x, y, hxR, hx0, hyR, hmax, hdim⟩ := exists_regularSystemOfParameters_of_isSncAt hsnc
  obtain ⟨s₂, hs₂C, hs₂u, -, hall₂⟩ := hRsp P.K' _ R' r c x y hCc hR'C hxR hx0 hyR hmax hdim
  obtain ⟨n₁, hn₁⟩ := (hb.mem_away hhB h0).1 hs₁C
  obtain ⟨n₂, hn₂⟩ := (hb.mem_away hhB h0).1 hs₂C
  have hbbB : h ^ n₁ * s₁ * (h ^ n₂ * s₂) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A := mul_mem hn₁ hn₂
  have hbbu : IsUnitIn R' (h ^ n₁ * s₁ * (h ^ n₂ * s₂)) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.isUnitIn_pow hhu n₁) hs₁u) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.isUnitIn_pow hhu n₂) hs₂u)
  have hbb0 := hbbu.2.1
  have hfu : IsUnitIn R' (h * (h ^ n₁ * s₁ * (h ^ n₂ * s₂))) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul hhu hbbu
  have heq : away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) (h * (h ^ n₁ * s₁ * (h ^ n₂ * s₂))) =
      away (away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) h) (h ^ n₁ * s₁ * (h ^ n₂ * s₂)) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.union_subset (fun z hz => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ _ (hBC hz)) ?_)
      rintro _ rfl
      rw [mul_inv]
      exact mul_mem (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away _ h))
        (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away _ _)
    · have hCf : away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) h ≤
          away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) (h * (h ^ n₁ * s₁ * (h ^ n₂ * s₂))) := by
        refine Algebra.adjoin_le (Set.union_subset (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ _) ?_)
        rintro _ rfl
        have e : h⁻¹ = (h ^ n₁ * s₁ * (h ^ n₂ * s₂)) * (h * (h ^ n₁ * s₁ * (h ^ n₂ * s₂)))⁻¹ := by
          have := hs₁u.2.1
          have := hs₂u.2.1
          field_simp
        rw [e]
        exact mul_mem (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ _ hbbB) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away _ _)
      refine Algebra.adjoin_le (Set.union_subset hCf ?_)
      rintro _ rfl
      have e : (h ^ n₁ * s₁ * (h ^ n₂ * s₂))⁻¹ = h * (h * (h ^ n₁ * s₁ * (h ^ n₂ * s₂)))⁻¹ := by
        have := hs₁u.2.1
        have := hs₂u.2.1
        field_simp
      rw [e]
      exact mul_mem (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ _ hhB) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away _ _)
  have hcf := hb.away_chart hCc (hBC hbbB) hbb0
  refine ⟨_, mul_mem hhB hbbB, hfu, heq ▸ hcf.1, ?_⟩
  rw [heq, hcf.2]
  rintro R'' ⟨hR''C, hbbu''⟩
  have hhu'' := (hCB R'' hR''C).2
  have hCR'' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR''C
  have hb₁'' : IsUnitIn R'' (h ^ n₁ * s₁) :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.of_mul_left hbbu'' (hCR'' (hBC hn₁)) (hCR'' (hBC hn₂))
  have hb₂'' : IsUnitIn R'' (h ^ n₂ * s₂) :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.of_mul_left (by rw [mul_comm]; exact hbbu'') (hCR'' (hBC hn₂)) (hCR'' (hBC hn₁))
  have hs₁'' : IsUnitIn R'' s₁ := by
    have e : s₁ = (h ^ n₁)⁻¹ * (h ^ n₁ * s₁) := by field_simp
    rw [e]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.inv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.isUnitIn_pow hhu'' n₁)) hb₁''
  have hs₂'' : IsUnitIn R'' s₂ := by
    have e : s₂ = (h ^ n₂)⁻¹ * (h ^ n₂ * s₂) := by field_simp
    rw [e]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.inv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.isUnitIn_pow hhu'' n₂)) hb₂''
  have h1'' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hs₁C hs₁''.2.1 hR''C hs₁''
  have h2'' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hs₂C hs₂''.2.1 hR''C hs₂''
  obtain ⟨R₂, hR₂A, hR₂η, rfl⟩ := hpt R'' (hCB R'' hR''C).1
  refine imageInResidueField_mem_divisorSpace_of_isSncAt hFrobeniusLiftBase hFN P (hAVL hR₂A) hR₂η ?_
  by_cases h1 : (1 : P.K') ∈ P.boundaryIdeal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ R₂)
  · obtain ⟨c', y', hy', hmax', hdim'⟩ := hall₂ _ h2''
    exact isSncAt_of_regularSystemOfParameters x y' hy' hmax' hdim' h1
  · exact hall₁ _ h1'' h1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
