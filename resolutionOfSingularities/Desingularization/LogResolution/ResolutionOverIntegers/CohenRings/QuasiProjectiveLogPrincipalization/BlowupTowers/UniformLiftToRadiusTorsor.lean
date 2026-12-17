import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GaussPointRingChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtensionInvariantCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FiniteNormalization.FiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace RadiusTorsorExistence

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_gaussExtension_to_radiusTorsor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover.ExistsGaussExtensionInvariantCover Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ j F V' Nn Dd r T F' hr hInv hTH hTor w hwV h1 c hc
  haveI : IsDomain Λ := hB.isDomain
  haveI : IsNoetherianRing Λ := hB.noeth
  haveI : CharZero Λ := hB.charZero
  have hb : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  have hgr : GradingProperties Λ := gradingProperties_of_chartAxioms Λ hb
  obtain ⟨hTr, hTK, hX, -⟩ := hTor
  obtain ⟨A, m₁, m₂, hTorsorData, hwA, h12, h21⟩ := exists_isRadiusTorsorChartData_of_one_mem hb hgr hInv hTH hwV h1
  have hloc : IsLocalSubalgebra w.R := (hb.spec_iff.1 hwA).1
  haveI : IsLocalRing w.R := hb.loc_iff.1 hloc
  obtain ⟨-, -, -, -, hFr, hIC, -⟩ := hb.pt ⟨A, hTorsorData.1, hwA⟩
  haveI := hFr
  haveI := hIC
  have hρ : 0 < c ^ ((r : ℝ)⁻¹) := Real.rpow_pos_of_pos hc _
  have hAw : A ≤ w.R := le_of_mem_spec hwA
  obtain ⟨hm₁, hm₂, -, -⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hTH.2.2.2.2.2 hTH.2.2.2.2.1 hTorsorData hwA
  refine ⟨gaussPoint w T hTr hρ, ?_, gaussPoint_restrictsTo, ?_⟩
  · rw [hX]
    refine ⟨A, m₁, m₂, hTorsorData, ?_⟩
    have hTA' : T ∈ radiusTorsorChart A m₁ m₂ r T := by
      rw [← normalization_laurentAdjoinWithVariable hm₁ hm₂ hr h12]
      exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
    have hAA' : ∀ a ∈ A, algebraMap K K' a ∈ radiusTorsorChart A m₁ m₂ r T :=
      fun a ha => mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨a, ha, rfl⟩
    exact hb.spec_iff.2 ⟨isLocalSubalgebra_point _, radiusTorsorChart_le_gaussPointRing (hT := hTr) (hρ := hρ) hTK hAw (hAw h12) (hAw h21) r,
      exists_eq_div_of_mem_gaussPointRing (hT := hTr) (hρ := hρ) (hb.spec_iff.1 hwA).2.2 hAA' hTA'⟩
  · rw [gaussPoint_apply_T]; exact Real.rpow_inv_natCast_pow hc.le hr.ne'
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_lift_centered_on_radiusTorsor (hB : FrobeniusLiftBase Λ p κ red s t φ) (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ)
    (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hp : ValuativePointProperties Λ)
    {K K₂ : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (T : K₂) (r₀ : ℕ)
    (hr : 0 < r₀) (hRad : IsRadiusTorsorVariable F F₂ T r₀) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    (w : LocalSeminorm Λ K) (hwL : w ∈ F.normSphere) :
    ∃ w₂ : LocalSeminorm Λ K₂, w₂ ∈ F₂.normSphere ∧ w₂.RestrictsTo w ∧ ∀ V : PointSpace Λ K, IsSncDomain F (fun _ => True) V →
      (∃ R ∈ V, w.IsCentredAt R) → ∃ R' ∈ radiusTorsor F V r₀ T, w₂.IsCentredAt R' := by
  obtain ⟨⟨hwX, hw1, R₀, hR₀X, hwc₀⟩, hwn⟩ := hwL
  obtain ⟨hTt, hTK, hX₂, hπ₂, -⟩ := id hRad
  have hHX := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.torsorHypotheses_space hv hm hI F hr hPr
  obtain ⟨w₂, hw₂X, hres, hvT⟩ := exists_gaussExtension_to_radiusTorsor hB K K₂ j F F.X F.π unitIdeal r₀ T F₂ hr F.inv
    hHX.2.2.2.2.2 hRad w hwX hw1 (Real.exp (-1)) (Real.exp_pos _)
  have hw₂X' := hw₂X
  rw [hX₂] at hw₂X'
  obtain ⟨A₀, n₁, n₂, hD₀, hw₂s⟩ := id hw₂X'
  obtain ⟨-, g₁, g₂, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isChart_torsorChart hb hnf hHX hTK hD₀
  have hdw : comapBase (K := K) w₂.R = w.R := hres.1.symm
  have hw₂A₀ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hHX hTt hTK hD₀ hw₂s
  obtain ⟨hgn₁, hgn₂⟩ := hD₀.2.2.2.2.2.2.2 _ hw₂A₀
  rw [hdw] at hw₂A₀ hgn₁ hgn₂
  have hnorm := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.isLocalSubalgebra_and_normal_of_mem_radiusTorsorOfIdeals hb hnf (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty (k := Λ) hb hk) hHX hTt hTK w₂.R hw₂X').2.1
  have hA₀w : ∀ a ∈ A₀, a ∈ w.R := fun a ha => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.le_of_mem_spec hw₂A₀ ha
  have hn₁w : IsUnitIn w.R n₁ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.isUnitIn_of_one_mem_spanIn (hA₀w n₁ hD₀.2.2.2.1) (by rw [← hgn₁]; exact hw1)
  have hn₂w : IsUnitIn w.R n₂ :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.isUnitIn_of_one_mem_spanIn (hA₀w n₂ hD₀.2.2.2.2.1) (by rw [← hgn₂]; exact w.R.one_mem)
  have up : ∀ {x : K}, IsUnitIn w.R x → IsUnitIn w₂.R (algebraMap K K₂ x) := fun h => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.isUnitIn_comapBase_iff.1 (hdw ▸ h)
  have hu₀ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isUnitIn_torsorUnit g₁ g₂ hTt hw₂s
  have hTr₀ : T ^ r₀ = algebraMap K K₂ n₁ * (radiusTorsorUnit n₁ n₂ r₀ T * algebraMap K K₂ n₂⁻¹) := by
    have e1 : algebraMap K K₂ n₁ ≠ 0 := (map_ne_zero _).2 g₁
    have e2 : algebraMap K K₂ n₂ ≠ 0 := (map_ne_zero _).2 g₂
    unfold radiusTorsorUnit; rw [map_div₀, map_inv₀]; field_simp
  have hTUnit : IsUnitIn w₂.R T := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isUnitIn_of_pow hnorm hr (by
    rw [hTr₀]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isUnitIn_mul (up hn₁w) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isUnitIn_mul hu₀ (up (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isUnitIn_inv hn₂w))))
  have hcen : ∀ {V' : PointSpace Λ K} {N : IdealSheaf Λ K} {A : Subalgebra Λ K} {m₁ m₂ : K} {R : Subalgebra Λ K},
      IsRadiusTorsorChartData F.G V' N unitIdeal A m₁ m₂ → R ∈ spec A → w.IsCentredAt R → w.v m₁ = Real.exp (-1) →
      ∃ R' ∈ spec (radiusTorsorChart A m₁ m₂ r₀ T), w₂.IsCentredAt R' := by
    intro V' N A m₁ m₂ R hD hRA hwc hvm
    have hAR : A ≤ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.le_of_mem_spec hRA
    have hm₂R : IsUnitIn R m₂ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.isUnitIn_of_one_mem_spanIn (hAR hD.2.2.2.2.1)
      (by rw [← (hD.2.2.2.2.2.2.2 R hRA).2]; exact R.one_mem)
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorCentering.exists_isCentredAt_spec_radiusTorsorChart hp hres hvT hTUnit hnorm hAR hD.2.2.2.1 hm₂R hwc hvm
  obtain ⟨A, m₁, m₂, hD, hRA⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (k := Λ) hb hgr K j F F.X F.X F.π unitIdeal r₀ hHX R₀ hR₀X
  have hAR₀ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.le_of_mem_spec hRA
  have hvm₁ : w.v m₁ = Real.exp (-1) := by
    rw [← hwn]
    obtain ⟨⟨g, hg, hge⟩, -⟩ := hp.norm F.var hR₀X hwc₀ (Set.finite_singleton m₁) (Set.singleton_nonempty m₁)
      (Set.singleton_subset_iff.2 (hAR₀ hD.2.2.2.1)) (hD.2.2.2.2.2.2.2 R₀ hRA).1
    rw [Set.mem_singleton_iff.1 hg] at hge; exact hge.symm
  obtain ⟨R', hR's, hcR'⟩ := hcen hD hRA hwc₀ hvm₁
  have hR'X : R' ∈ F₂.X := by rw [hX₂]; exact ⟨A, m₁, m₂, hD, hR's⟩
  have hG : IsGeneratedOn A (pullback F.X F.π) {m₁} := ⟨Set.singleton_subset_iff.2 hD.2.2.2.1, fun R hR => by
    rw [hI.pull_self F.var F.idl (hD.2.2.1 hR)]; exact (hD.2.2.2.2.2.2.2 R hR).1⟩
  have hπ₂R' : F₂.π R' = spanIn R' {algebraMap K K₂ m₁} := by
    rw [hπ₂ R' hR'X, (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.genOn_torsorChart_pullToExtension hb hv hk hHX hTt hTK hD hG).2 R' hR's, Set.image_singleton]
  have hw₂1 : (1 : K₂) ∈ F₂.π w₂.R := by
    rw [hπ₂ _ hw₂X]
    refine Submodule.subset_span ⟨1, ⟨w.R, hwX, ?_, ?_⟩, map_one _⟩
    · rw [hdw]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.dominates_refl _
    · rw [hI.pull_self F.var F.idl hwX]; exact hw1
  have hL : w₂ ∈ F₂.normSphere := by
    refine ⟨⟨hw₂X, hw₂1, R', hR'X, hcR'⟩, ?_⟩
    obtain ⟨⟨g, hg, hge⟩, -⟩ := hp.norm F₂.var hR'X hcR' (Set.finite_singleton _) (Set.singleton_nonempty _)
      (Set.singleton_subset_iff.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.le_of_mem_spec hR's
        (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r₀ T ⟨m₁, hD.2.2.2.1, rfl⟩))) hπ₂R'
    rw [hge, Set.mem_singleton_iff.1 hg]; exact (hres.2 m₁).symm.trans hvm₁
  refine ⟨w₂, hL, hres, ?_⟩
  rintro V hDom ⟨R, hRV, hwc⟩
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVo⟩, hVne, -, hVinv, -⟩ := hDom
  have hHV := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.torsorHypotheses_of_isOpenSubspace_normalizedBlowup hb hv hm hI hN F hJ hPr hVo hVne hVinv hr
  obtain ⟨hW₁var, hW₁mod, -, -⟩ := hN.var F.var hJ.1
  obtain ⟨A, m₁, m₂, hD, hRA⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (k := Λ) hb hgr K j F (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r₀ hHV R hRV
  have hRW : R ∈ normalizedBlowup F.X J := hVo.1 hRV
  have hvm₁ : w.v m₁ = Real.exp (-1) := by
    rw [← hwn, ← hp.norm_pull F.var hW₁var hW₁mod.1 F.idl ⟨R, hRW, hwc⟩]
    obtain ⟨⟨g, hg, hge⟩, -⟩ := hp.norm hW₁var hRW hwc (Set.finite_singleton m₁) (Set.singleton_nonempty m₁)
      (Set.singleton_subset_iff.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.le_of_mem_spec hRA hD.2.2.2.1)) (hD.2.2.2.2.2.2.2 R hRA).1
    rw [Set.mem_singleton_iff.1 hg] at hge; exact hge.symm
  obtain ⟨R', hR's, hcR'⟩ := hcen hD hRA hwc hvm₁
  exact ⟨R', ⟨A, m₁, m₂, hD, hR's⟩, hcR'⟩

end

theorem existsUniformLiftToRadiusTorsor_of_frobeniusLiftBase {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : RadiusTorsorAtLevel.ExistsUniformLiftToRadiusTorsor Λ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ hr hRad hPr
  classical
  have hnf : NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB)
  have hb : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB
  have hgr : GradingProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.gradingProperties_of_frobeniusLiftBase hB
  have hv : VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hB
  have hm : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.modelProperties_of_frobeniusLiftBase hnf hB
  have hk : KrullDomainProperty Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.krullDomainProperty_of_frobeniusLiftBase hB
  have hI : IdealSheafProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB
  have hN : NormalizedBlowupProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.normalizedBlowupProperties_of_frobeniusLiftBase hnf hB
  have hp : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase hB
  refine ⟨fun w => if h : w ∈ F.normSphere then
    (exists_lift_centered_on_radiusTorsor Λ p hB hb hgr hv hm hk hnf hI hN hp F F₂ T r₀ hr hRad hPr w h).choose
      else Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorCentering.trivialSeminorm K₂, fun w hw => ?_⟩
  simp only [dif_pos hw]
  exact (exists_lift_centered_on_radiusTorsor Λ p hB hb hgr hv hm hk hnf hI hN hp F F₂ T r₀ hr hRad hPr w hw).choose_spec

end RadiusTorsorExistence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
