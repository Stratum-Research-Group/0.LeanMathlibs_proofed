import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackFormIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.StandardChartRatio
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UniformCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericPointCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DescentAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueAlgEquivDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelFieldTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CompatibleGenericPointMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneralizationOfVanishingForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorImageInZeroLocusOfForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorPullUp
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CenterOfLyingOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorusCoordinatePowers
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
universe u

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.instFactFiniteNormalization {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ] : Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) :=
  ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizationFinite Λ⟩
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

variable [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.torusCoordinates_mem_and_torsorFrame_boundaryIdeal_eq {D : DivisorConstructionData Λ p e t} (R1 : Subalgebra Λ D.Hp.K) (hR1 : R1 ∈ D.Hp.F.X) (i : Fin (D.j + 1)) :
    D.torusCoordinates i ∈ R1 ∧ D.Hp.F.π R1 = spanIn R1 {D.torusCoordinates i ^ D.S.radiusExponent} := by
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.modelProperties Λ
  have hHv : IsNormalVariety D.H.F.X := (hM.var (hM.self D.H.F).1).1
  have hπR1 := D.isRadiusTorsorFrame.2.2.2.1 R1 hR1
  have hR1' := hR1
  rw [D.isRadiusTorsorFrame.2.2.1] at hR1'
  obtain ⟨A, m₁, m₂, hD, hRB⟩ := hR1'
  obtain ⟨R₀, hR₀, hdom, he⟩ := HomogeneousChartUnion.pullToExtension_eq_spanIn_image hHv hD.2.2.1 (fun a ha => HomogeneousChartUnion.algebraMap_mem_radiusTorsorChart ha) hRB
    (pullback D.H.F.X D.H.F.π)
  have hR₀X : R₀ ∈ D.H.F.X := hD.2.2.1 hR₀
  have hπ1 : D.Hp.F.π R1 = spanIn R1 ((algebraMap D.H.K D.Hp.K) '' D.H.F.π R₀) := by
    rw [hπR1, he, TranscendenceDegree.pullback_eq_of_eq_spanIn hHv hR₀X ⟨{m₁}, (hD.2.2.2.2.2.2.2 R₀ hR₀).1⟩]
  induction i using Fin.lastCases with
  | cast i =>
    have h7 := D.levelHypotheses.2.2.2.2.2.2.1 R₀ hR₀X i
    have e : D.torusCoordinates (Fin.castSucc i) = algebraMap D.H.K D.Hp.K (D.ym.T i) := by
      simp [DivisorConstructionData.torusCoordinates, Fin.snoc_castSucc]
    rw [e]
    refine ⟨hdom.1 h7.1, ?_⟩
    rw [hπ1, h7.2, TorusFrameDescent.spanIn_image_spanIn R1 hdom.1, Set.image_singleton, map_pow]
  | last =>
    have e : D.torusCoordinates (Fin.last D.j) = D.Tp := by simp [DivisorConstructionData.torusCoordinates, Fin.snoc_last]
    rw [e]
    obtain ⟨h₁, h₂, hq⟩ := UntiltRestriction.ne_zero_and_div_mem_of_isRadiusTorsorChartData hD
    have hT0 : D.Tp ≠ 0 := RadiusTorsor.ne_zero_of_transcendental D.isRadiusTorsorFrame.1
    have hr : 0 < D.S.radiusExponent := by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent; omega
    have hu := D.isRadiusTorsorFrame.2.2.2.2.2.2.2 A m₁ m₂ hD R1 hRB
    have hle := RadiusTorsor.le_of_mem_spec hRB
    have hA1 : ∀ a ∈ A, algebraMap D.H.K D.Hp.K a ∈ R1 := fun a ha => hle (HomogeneousChartUnion.algebraMap_mem_radiusTorsorChart ha)
    have a1 : algebraMap D.H.K D.Hp.K m₁ ≠ 0 := (map_ne_zero _).2 h₁
    have a2 : algebraMap D.H.K D.Hp.K m₂ ≠ 0 := (map_ne_zero _).2 h₂
    have eT : D.Tp ^ D.S.radiusExponent = algebraMap D.H.K D.Hp.K (m₁ / m₂) * (algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent) := by
      rw [map_div₀, map_div₀]; field_simp
    have hTmem : D.Tp ∈ R1 := by
      apply hle
      apply Algebra.subset_adjoin
      have hB : D.Tp ^ D.S.radiusExponent ∈ Algebra.adjoin Λ (((mapToExtensionField (K' := D.Hp.K) A : Subalgebra Λ D.Hp.K) : Set D.Hp.K) ∪
          {algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent, (algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent)⁻¹}) := by
        have hx := Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨_, hq, rfl⟩) : algebraMap D.H.K D.Hp.K (m₁ / m₂) ∈
          Algebra.adjoin Λ (((mapToExtensionField (K' := D.Hp.K) A : Subalgebra Λ D.Hp.K) : Set D.Hp.K) ∪
          {algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent, (algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent)⁻¹}))
          (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))
        rw [← eT] at hx; exact hx
      exact IsIntegral.of_pow hr (isIntegral_algebraMap (x := (⟨_, hB⟩ : Algebra.adjoin Λ _)))
    refine ⟨hTmem, ?_⟩
    rw [hπ1, (hD.2.2.2.2.2.2.2 R₀ hR₀).1, TorusFrameDescent.spanIn_image_spanIn R1 hdom.1, Set.image_singleton]
    have hm2 : m₂⁻¹ ∈ R₀ := by
      have h1 : (1 : D.H.K) ∈ spanIn R₀ {m₂} := by
        rw [← (hD.2.2.2.2.2.2.2 R₀ hR₀).2]; exact R₀.one_mem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
      have : (c : D.H.K) = m₂⁻¹ := by
        have hc' : (c : D.H.K) * m₂ = 1 := hc
        field_simp; exact hc'
      rw [← this]; exact c.2
    have hm2' : (algebraMap D.H.K D.Hp.K m₂)⁻¹ ∈ R1 := by
      rw [← map_inv₀]; exact hdom.1 hm2
    apply spanIn_singleton_eq_of_div_mem _ _ a1 (pow_ne_zero _ hT0)
    · have : algebraMap D.H.K D.Hp.K m₁ / D.Tp ^ D.S.radiusExponent =
          algebraMap D.H.K D.Hp.K m₂ * (algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent)⁻¹ := by
        rw [map_div₀]; field_simp
      rw [this]; exact R1.mul_mem (hA1 _ hD.2.2.2.2.1) hu.2.2
    · have : D.Tp ^ D.S.radiusExponent / algebraMap D.H.K D.Hp.K m₁ =
          (algebraMap D.H.K D.Hp.K m₂)⁻¹ * (algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent) := by
        rw [map_div₀]; field_simp
      rw [this]; exact R1.mul_mem hm2' hu.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.torusCoordinates_mem_and_blowupSpace_pullback_eq {D : DivisorConstructionData Λ p e t} (RV : Subalgebra Λ D.Hp.K) (hRV : RV ∈ D.blowupSpace) (i : Fin (D.j + 1)) :
    D.torusCoordinates i ∈ RV ∧ pullback D.Hp.F.X D.Hp.F.π RV = spanIn RV {D.torusCoordinates i ^ D.S.radiusExponent} := by
  obtain ⟨R1, hR1, g, hg, hg0, B, hB, hRVB, hdom⟩ := hRV
  refine ⟨hdom.1 (torusCoordinates_mem_and_torsorFrame_boundaryIdeal_eq R1 hR1 i).1, ?_⟩
  unfold pullback spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R1', hR1', hd', hf⟩
    rw [(torusCoordinates_mem_and_torsorFrame_boundaryIdeal_eq R1' hR1' i).2] at hf
    exact spanIn_subset_spanIn_of_le hd'.1 hf
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨R1, hR1, hdom, by rw [(torusCoordinates_mem_and_torsorFrame_boundaryIdeal_eq R1 hR1 i).2]; exact Submodule.subset_span rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates
