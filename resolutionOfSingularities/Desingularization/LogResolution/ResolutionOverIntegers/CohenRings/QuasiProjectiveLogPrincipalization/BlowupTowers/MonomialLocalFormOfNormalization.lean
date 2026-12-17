import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogRegularChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialLocalForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ToricChartBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NormalizedBlowupChartToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LogBlowupLocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalToricFormCriteria
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution (torsorOpenInPulledModel)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
universe u
section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ]
  {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {ee mt : ℕ} {sb : Fin ee → Λ} {t : Fin mt → Λ}
  {ph : Λ →+* Λ}

theorem map_le_and_isLocalToricForm_of_mem_normalizedBlowup (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ)
    (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular Λ)
    (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange Λ) (hBL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm.BaseChangedToricChartIsLocallyToric Λ)
    (hLocalToricFormNormalized : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm.LocalToricFormOfNormalizedBlowupChart Λ t)
    {K K₂ : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)}
    {V : PointSpace Λ K} {T : K₂} {r₀ : ℕ} {mm : IdealSheaf Λ K₂}
    (hp₂ : F₂.p = p) (hsc : BoundaryContainsParameters F₂ t) (hDom : StablePrincipalization.IsSncDomain F (fun _ => True) V) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) (hr : 0 < r₀)
    (hRad : StablePrincipalization.IsRadiusTorsorVariable F F₂ T r₀) (hmono : ∀ R ∈ StablePrincipalization.radiusTorsor F V r₀ T, IsMonomialIdealAt (frameBoundaryIdeal F₂) mm R)
    {z : Subalgebra Λ K} (hz : z ∈ V) {R' : Subalgebra Λ K₂} (hR' : R' ∈ normalizedBlowup (StablePrincipalization.radiusTorsor F V r₀ T) mm)
    {W' : Subalgebra Λ K₂} (hW'v : ∀ x : K₂, x ∈ W' ∨ x⁻¹ ∈ W') (hW'R' : Dominates W' R')
    (hW'z : Dominates (W'.comap (IsScalarTower.toAlgHom Λ K K₂)) z) :
    z.map (IsScalarTower.toAlgHom Λ K K₂) ≤ R' ∧
      IsLocalToricForm (z.map (IsScalarTower.toAlgHom Λ K K₂))
        ((IsScalarTower.toAlgHom Λ K K₂) '' boundaryMonoid (frameBoundaryIdeal F) z ∪ {T}) (frameBoundaryIdeal F₂) R' := by
  have hDom' := hDom
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVo⟩, hVne, -, hVinv, -⟩ := hDom'
  obtain ⟨hTt, hTK, -⟩ := id hRad
  obtain ⟨R₀, hR₀, jj, hjj, hj0, Nc, hNc, hspec, hdom⟩ := hR'
  have hR₀V := hR₀
  obtain ⟨A, m₁, m₂, hD, hR₀s⟩ := hR₀
  have hH := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.torsorHypotheses_of_isOpenSubspace_normalizedBlowup hb hv hm hI hN F hJ hPr hVo hVne hVinv hr
  have hRA := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hH hTt hTK hD hR₀s
  have hWvar := (hm.var (hm.isModel_blowup (hm.self F).1 hJ)).1
  have hVvar : IsNormalVariety V := hv.openVar K V _ hWvar hVo hVne
  have hd1 : Dominates (comapBase (K := K) W') (comapBase (K := K) R₀) :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase (dominates_trans hW'R' hdom)
  have hloc : IsLocalSubalgebra (comapBase (K := K) W') := (hb.val (isValuationSubalgebra_comapBase hW'v)).1
  have hz0 := hv.dom_eq hVvar (hD.2.2.1 hRA) hz hloc hd1 hW'z
  obtain ⟨hpt, ⟨R₂, hR₂X, hd2⟩, hgood, hpi, hp, ht, hML⟩ :=
    isChartPoint_and_isLogRegular_of_comapBase_eq hb hgr hv hm hk hnf hI hN hW hE hG hToricBaseChange hBL hp₂ hsc hDom hPr hr hRad hz hD hR₀s hz0
  refine ⟨(map_le_of_le_comapBase (by rw [hz0])).trans hdom.1, ?_⟩
  exact hLocalToricFormNormalized K₂ p (frameBoundaryIdeal F₂) (frameBoundaryIdeal F₂) _ R₀ _ (mm R₀) jj R' Fact.out (hp₂ ▸ F₂.p_nonunit) hp ht ⟨_, hpi⟩ hpt hgood hML
    (hmono R₀ hR₀V) hjj hj0 (hNc ▸ hspec) hdom
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm.pullback_eq_spanIn_of_dominates F₂.var F₂.π hW'v hW'R' hdom hR₂X hd2)

end

theorem radiusTorsorMonomialLocalForm_of_finiteNormalization (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hFN : FiniteNormalization Λ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular Λ) (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange Λ)
    (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorMonomialLocalForm Λ p κ red s t φ := by
  intro hW K K₂ _ _ _ _ _ _ _ _ j F F₂ V T r₀ mm hp hsc hDom hPr hr hRad _ _ hmono _ z hz R' hR' W' hW'v hW'R' hW'z
  haveI := hW.isDomain
  haveI := hW.isNoetherianRing_of_frobeniusLiftBase
  haveI := hW.charZero
  exact (map_le_and_isLocalToricForm_of_mem_normalizedBlowup (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hW hFN) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hW)
    (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hW hFN) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hW hFN) hW hE hG hToricBaseChange
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange.baseChangedToricChartIsLocallyToric_of_toricChartBaseChange Λ hW hM hToricBaseChange) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.localToricFormOfNormalizedBlowupChart_of_toricChart hW hE hToricBaseChange hM)
    hp hsc hDom hPr hr hRad hmono hz hR' hW'v hW'R' hW'z).2
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LocalToricForm
