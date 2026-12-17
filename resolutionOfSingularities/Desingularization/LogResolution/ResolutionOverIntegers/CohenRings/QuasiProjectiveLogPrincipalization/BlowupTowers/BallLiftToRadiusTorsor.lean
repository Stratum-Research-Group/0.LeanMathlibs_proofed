import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TranscendentalExtensionLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TranscendentalLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LiftToRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorBallLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace TiltExistence
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {m : ℕ} {t : Fin m → Λ}

theorem exists_isTiltAt_of_seminorm_le_one (hcy : UntiltFieldIsValued Vp) (hAC : MonicPolynomialsHaveRoots Vp) (P : UntiltPoint Vp Λ K t) {x : K} (hx : x ∈ P.R)
    (h1 : P.seminorm x ≤ 1) : ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsTiltAt P x c := by
  have hv : P.seminorm x = (untiltFieldNorm Vp P.ξ (P.η ⟨x, hx⟩) : ℝ) := by
    unfold UntiltPoint.seminorm
    rw [dif_pos hx]
  have hle : untiltFieldNorm Vp P.ξ (P.η ⟨x, hx⟩) ≤ 1 := by
    have h2 : (untiltFieldNorm Vp P.ξ (P.η ⟨x, hx⟩) : ℝ) ≤ 1 := hv ▸ h1
    exact_mod_cast h2
  obtain ⟨y, hy⟩ := ((hcy P.ξ P.dist).2.2.2.2.2.2 _).1 hle
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed Vp hAC P.ξ P.dist a
  refine ⟨c, hx, ?_⟩
  rw [← hy, Ideal.Quotient.eq.2 hc]

end TiltExistence

theorem variable_mem_of_mem_radiusTorsor {Λ : Type u} [CommRing Λ] (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ)
    (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) {K K₂ : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂]
    [FaithfulSMul Λ K₂] [Algebra K K₂] [IsScalarTower Λ K K₂] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
    (T : K₂) (r₀ : ℕ) (V : PointSpace Λ K) (hr : 0 < r₀) (hRad : IsRadiusTorsorVariable F F₂ T r₀) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    (hDom : IsSncDomain F (fun _ => True) V) : ∀ R' ∈ radiusTorsor F V r₀ T, T ∈ R' := by
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVo⟩, hVne, hsnc, hVinv, -⟩ := hDom
  obtain ⟨hTt, hTK, hX₂, hπ₂, -, hup, -, -⟩ := id hRad
  have hHV := TorsorChart.torsorHypotheses_of_isOpenSubspace_normalizedBlowup hb hv hm hI hN F hJ hPr hVo hVne hVinv hr
  intro R' hR'T
  obtain ⟨A, m₁, m₂, hD, hR'⟩ := id hR'T
  obtain ⟨-, h₁, h₂, -⟩ := TorsorChart.isChart_torsorChart hb hnf hHV hTK hD
  have hRA := TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hHV hTt hTK hD hR'
  obtain ⟨hgm₁, hgm₂⟩ := hD.2.2.2.2.2.2.2 _ hRA
  have hle : radiusTorsorChart A m₁ m₂ r₀ T ≤ R' := RadiusTorsor.le_of_mem_spec hR'
  have hAR : ∀ a ∈ A, algebraMap K K₂ a ∈ R' :=
    fun a ha => hle (RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r₀ T ⟨a, ha, rfl⟩)
  have hm₂U : IsUnitIn (comapBase (K := K) R') m₂ :=
    RadiusTorsor.isUnitIn_of_one_mem_spanIn (hAR m₂ hD.2.2.2.2.1) (by rw [← hgm₂]; exact (comapBase (K := K) R').one_mem)
  have hu := TorsorChart.isUnitIn_torsorUnit h₁ h₂ hTt hR'
  have hv' : IsUnitIn R' (radiusTorsorUnit m₁ m₂ r₀ T * algebraMap K K₂ m₂⁻¹) :=
    TorsorChart.isUnitIn_mul hu (RadiusTorsor.isUnitIn_comapBase_iff.1 (TorsorChart.isUnitIn_inv hm₂U))
  have hTr : T ^ r₀ = algebraMap K K₂ m₁ * (radiusTorsorUnit m₁ m₂ r₀ T * algebraMap K K₂ m₂⁻¹) := by
    have g1 : algebraMap K K₂ m₁ ≠ 0 := (map_ne_zero _).2 h₁
    have g2 : algebraMap K K₂ m₂ ≠ 0 := (map_ne_zero _).2 h₂
    unfold radiusTorsorUnit
    rw [map_div₀, map_inv₀]
    field_simp
  have hTR : T ^ r₀ ∈ R' := by
    rw [hTr]
    exact R'.mul_mem (hAR m₁ hD.2.2.2.1) hv'.1
  have hnorm := (RadiusTorsor.isLocalSubalgebra_and_normal_of_mem_radiusTorsorOfIdeals hb hnf (radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty (k := Λ) hb hk) hHV hTt hTK R' hR'T).2.1
  refine hnorm T (IsIntegral.of_pow hr ?_)
  exact (isIntegral_algebraMap : IsIntegral R' (algebraMap R' K₂ ⟨T ^ r₀, hTR⟩))

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem ballLiftsToRadiusTorsor_of_existsLiftToTranscendentalExtension (hU : ExistsLiftToTranscendentalExtension Λ p t) (hC : LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ) : BallLiftsToRadiusTorsor Λ p κ red s t φ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ O _ _ _ Vp hprem hAC V T r₀ mm P P' hV hpr hr0 htors hmI hmInv hmono
    hsnc hP hres hP' hT r Q hr hr1 hQ
  have hB : FrobeniusLiftBase Λ p κ red s t φ := hprem.1
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hcy : UntiltFieldIsValued Vp := hprem.2.2.2.2.1
  obtain ⟨R, hRmem, hcR⟩ : ∃ R ∈ normalizedBlowup (StablePrincipalization.radiusTorsor F V r₀ T) mm, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R := hP'.1.2.2.1
  obtain ⟨R'', hR'', hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep.exists_dominates_of_mem_normalizedBlowup hRmem
  have hTR'' : T ∈ R'' := variable_mem_of_mem_radiusTorsor (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hB)
    (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) F F₂ T r₀ V hr0 htors hpr hV R'' hR''
  have hTR : T ∈ R := hd.1 hTR''
  obtain ⟨c, hc⟩ := TiltExistence.exists_isTiltAt_of_seminorm_le_one hcy hAC P' (hcR.1 hTR) (hcR.2 T hTR).1
  obtain ⟨Q', hres', hcQ', hsup⟩ := hU K K₂ O Vp hcy T Q c htors.1
  obtain ⟨hcen, hball⟩ := hC K K₂ j F F₂ O Vp hprem hAC V T r₀ mm P P' hV hpr hr0 htors hmI hmInv hmono hsnc hP
    hres hP' hT r Q Q' c hr hr1 hQ hres' hsup hc hcQ'
  exact ⟨Q', hres', hcen, hball⟩

theorem ballLiftsToRadiusTorsor_of_liftedPointInBallOnTorsorBlowup (hC : LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ) : BallLiftsToRadiusTorsor Λ p κ red s t φ :=
  ballLiftsToRadiusTorsor_of_existsLiftToTranscendentalExtension Λ p κ red s t φ (existsLiftToTranscendentalExtension Λ p t) hC

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
