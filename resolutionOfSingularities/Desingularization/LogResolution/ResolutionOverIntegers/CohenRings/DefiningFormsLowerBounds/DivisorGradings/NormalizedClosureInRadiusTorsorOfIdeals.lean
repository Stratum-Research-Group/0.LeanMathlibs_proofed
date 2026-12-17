import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizationUnderMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizedClosureHomogeneousCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueMapsPreserveWeights
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueComposites
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapPieces
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FiberResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizedClosureMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizationOfAffineChartMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LocalSubalgebraPreimage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealLevelPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueMapDivision
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ] {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorPointData D)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.normalizedClosure_subset_radiusTorsorOfIdeals (hPi : ∀ (A : Subalgebra Λ D.H.K) (m : D.H.K) (hm : m ∈ D.xm.η),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → spec A ⊆ D.H.F.X → A ≤ D.xm.η → (∀ R ∈ spec A, D.H.F.π R = spanIn R {m}) →
      ∀ R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A.comap D.xm.η.val).map D.xm.ρ)),
        pullback (D.XT.FX D.j).X (D.XT.FX D.j).π R = spanIn R {D.xm.ρ ⟨m, hm⟩}) :
    normalizedClosure D.Hp.F.X P.ξ P.fiberResidueMap ⊆ radiusTorsorOfIdeals (D.XT.FX D.j).G (normalizedClosure D.H.F.X D.xm.η D.xm.ρ)
      (pullback (D.XT.FX D.j).X (D.XT.FX D.j).π) unitIdeal D.S.radiusExponent (D.XT.T D.j) := by
  have hB : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ
  have hV : VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ
  have hNF : NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizationFinite Λ
  have hNI : NormalizationInvariant Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizationInvariant Λ
  intro S hS
  obtain ⟨Ap, hAp, hApV, hApξ, hS1⟩ := hS
  obtain ⟨R, hRV, -, hch⟩ := exists_point_le_of_mem_spec_normalization_map hB hV hNF D.Hp.F.var P.ξmem (FiberResidueMap.fiberResidueMap_surjective P) (FiberResidueMap.fiberResidueMap_eq_zero_iff P)
    hAp hApV hApξ hS1
  rw [D.isRadiusTorsorFrame.2.2.1] at hRV
  obtain ⟨A, m₁', m₂', htd, hRt⟩ := hRV
  obtain ⟨htξ, hS2⟩ := hch _ hRt
  obtain ⟨hA, hAinv, hAV, hm1A, hm2A, ⟨d1, hd1⟩, ⟨d2, hd2⟩, hgen⟩ := htd
  set u' : D.Hp.K := algebraMap D.H.K D.Hp.K (m₂' / m₁') * D.Tp ^ D.S.radiusExponent with hu'
  set B' : Subalgebra Λ D.Hp.K := Algebra.adjoin Λ (((mapToExtensionField (K' := D.Hp.K) A : Subalgebra Λ D.Hp.K) : Set D.Hp.K) ∪
    {u', u'⁻¹}) with hB'
  have hB'ξ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B' ≤ P.ξ := htξ
  have hB'ξ' : B' ≤ P.ξ := (le_normalization B').trans hB'ξ
  have hupA : ∀ a ∈ A, algebraMap D.H.K D.Hp.K a ∈ B' := fun a ha =>
    Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  have hAη : A ≤ D.xm.η := fun a ha => by
    rw [← P.ξover]; exact hB'ξ' (hupA a ha)
  have hηA : D.xm.η ∈ spec A := hV.chart_mem D.H.F.var hAV D.xm.mem hAη
  have hlocA : IsLocalizationOf A D.xm.η := (hB.spec_iff.1 hηA).2
  have hm1u : IsUnitIn D.xm.η m₁' := by
    have h1 := D.xm.off
    rw [(hgen _ hηA).1] at h1
    exact (isUnitIn_iff_mem_of_one_mem_spanIn h1).2 (hAη hm1A)
  have hm2A' : ∀ R' ∈ spec A, IsUnitIn R' m₂' := fun R' hR' => by
    have h1 : (1 : D.H.K) ∈ spanIn R' {m₂'} := by
      rw [← (hgen R' hR').2]; exact R'.one_mem
    exact (isUnitIn_iff_mem_of_one_mem_spanIn h1).2 ((hB.spec_iff.1 hR').2.1 hm2A)
  have hm2inv : m₂'⁻¹ ∈ A := hB.mem_local.2 (fun R' hR' => (hm2A' R' hR').2.2)
  have hm2u : IsUnitIn D.xm.η m₂' := hm2A' _ hηA
  have hm1η := hAη hm1A
  have hm2η := hAη hm2A
  have hqη : m₂' / m₁' ∈ D.xm.η := by rw [div_eq_mul_inv]; exact D.xm.η.mul_mem hm2η hm1u.2.2
  set m₁ := D.xm.ρ ⟨m₁', hm1η⟩ with hm₁
  set m₂ := D.xm.ρ ⟨m₂', hm2η⟩ with hm₂
  set C := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A.comap D.xm.η.val).map D.xm.ρ) with hCdef
  have hC : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart C := isNormalAffineChart_normalization_map_of_isLocalizationOf hB hNF D.xm.surj D.xm.ker hA hlocA
  have hAC : ∀ a (ha : a ∈ A), D.xm.ρ ⟨a, hAη ha⟩ ∈ C := fun a ha => le_normalization _ ⟨⟨a, hAη ha⟩, ha, rfl⟩
  have hu'ξ : u' ∈ P.ξ := P.ξ.mul_mem (algebraMap_mem_fiberPoint P hqη) (P.ξ.pow_mem P.ξT.1 _)
  have hu'ne : u' ≠ 0 := by
    have hq0 : m₂' / m₁' ≠ 0 := div_ne_zero hm2u.2.1 hm1u.2.1
    exact mul_ne_zero ((_root_.map_ne_zero _).2 hq0) (pow_ne_zero _ torsorCoordinate_ne_zero)
  have hu'U : IsUnitIn P.ξ u' := ⟨hu'ξ, hu'ne, hB'ξ' (Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ rfl)))⟩
  set uu : D.XT.KT (D.j + 1) := algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (m₂ / m₁) * D.XT.T D.j ^ D.S.radiusExponent
    with huu
  have hρu : P.fiberResidueMap ⟨u', hu'ξ⟩ = uu := by
    rw [fiberResidueMap_algebraMap_mul_pow P hqη hu'ξ, towerResidueMap_div hm2η hm1u hqη]
  have hρu' : P.fiberResidueMap ⟨u'⁻¹, hu'U.2.2⟩ = uu⁻¹ := by rw [map_inv_of_isUnitIn P.fiberResidueMap hu'U, hρu]
  refine ⟨C, m₁, m₂, ⟨hC, ?_, fun S' h => ⟨A, hA, hAV, hAη, h⟩, le_normalization _ ⟨⟨m₁', hm1η⟩, hm1A, rfl⟩,
    le_normalization _ ⟨⟨m₂', hm2η⟩, hm2A, rfl⟩, ⟨d1, towerResidueMap_mem_piece D d1 ⟨m₁', hm1η⟩ hd1⟩, ⟨d2, towerResidueMap_mem_piece D d2 ⟨m₂', hm2η⟩ hd2⟩,
    fun R' hR' => ⟨hPi A m₁' hm1η hA hAV hAη (fun R h => (hgen R h).1) R' hR', ?_⟩⟩, ?_⟩
  · exact hNI (isHomogeneous_map_comap D.H.F.G (D.XT.FX D.j).G (towerResidueMap_mem_piece D) hAη hAinv) (fg_map_comap _ hA.1 hAη)
      (isFractionField_map_comap D.xm.surj D.xm.ker hlocA)
  · show (R' : Set (D.XT.KT D.j)) = spanIn R' {m₂}
    have hCR : C ≤ R' := (hB.spec_iff.1 hR').2.1
    have hm2ne : m₂ ≠ 0 := fun h0 => (D.xm.ker _).1 h0 hm2u
    have hinv : m₂⁻¹ = D.xm.ρ ⟨m₂'⁻¹, hm2u.2.2⟩ := (map_inv_of_isUnitIn D.xm.ρ hm2u).symm
    refine (spanIn_singleton_eq_of_isUnitIn (R := R') (u := m₂) ⟨hCR (le_normalization _ ⟨⟨m₂', hm2η⟩, hm2A, rfl⟩), hm2ne, ?_⟩).symm
    have := hCR (hAC _ hm2inv); rw [← hinv] at this; exact this
  · have E : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B').comap P.ξ.val).map P.fiberResidueMap) =
        radiusTorsorChart C m₁ m₂ D.S.radiusExponent (D.XT.T D.j) := by
      rw [normalization_map_comap_normalization hB P.fiberResidueMap hB'ξ]
      unfold radiusTorsorChart
      symm
      apply normalization_eq_of_le_of_le_normalization hB
      · have hle : B' ≤ preimageIn P.ξ P.fiberResidueMap (Algebra.adjoin Λ (((mapToExtensionField (K' := D.XT.KT (D.j + 1)) C :
            Subalgebra Λ (D.XT.KT (D.j + 1))) : Set (D.XT.KT (D.j + 1))) ∪
            {algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (m₂ / m₁) * D.XT.T D.j ^ D.S.radiusExponent,
              (algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (m₂ / m₁) * D.XT.T D.j ^ D.S.radiusExponent)⁻¹})) := by
          apply Algebra.adjoin_le
          rintro z (⟨a, ha, rfl⟩ | rfl | rfl)
          · refine mem_preimageIn.2 ⟨⟨_, algebraMap_mem_fiberPoint P (hAη ha)⟩, ?_, rfl⟩
            have := residueComposites_eq P ⟨a, hAη ha⟩
            rw [fiberComposite_apply] at this
            rw [this]
            exact Algebra.subset_adjoin (Or.inl ⟨_, hAC a ha, rfl⟩)
          · refine mem_preimageIn.2 ⟨⟨u', hu'ξ⟩, ?_, rfl⟩
            rw [hρu]; exact Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
          · refine mem_preimageIn.2 ⟨⟨u'⁻¹, hu'U.2.2⟩, ?_, rfl⟩
            rw [hρu']; exact Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ rfl))
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨y', hy'B, hy'⟩ := mem_preimageIn.1 (hle hy)
        have : y' = y := Subtype.ext hy'
        rw [← this]; exact hy'B
      · apply Algebra.adjoin_le
        rintro z (⟨c, hc, rfl⟩ | rfl | rfl)
        · apply NormalizationFinite.mem_normalization_iff.2
          have hci := NormalizationFinite.mem_normalization_iff.1 hc
          refine isIntegral_map_of_ringHom (algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1))) ?_ hci
          rintro _ ⟨a, ha, rfl⟩
          have hmem : algebraMap D.H.K D.Hp.K (a : D.H.K) ∈ B' := hupA _ ha
          refine ⟨⟨_, algebraMap_mem_fiberPoint P a.2⟩, hmem, ?_⟩
          have := residueComposites_eq P a
          rw [fiberComposite_apply] at this
          exact this
        · refine le_normalization _ ⟨⟨u', hu'ξ⟩, Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)), hρu⟩
        · refine le_normalization _ ⟨⟨u'⁻¹, hu'U.2.2⟩, Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ rfl)), hρu'⟩
    rw [← E]; exact hS2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
