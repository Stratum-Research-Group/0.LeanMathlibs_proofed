import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.PrincipalBoundaryIdealOfModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.PullUpToRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BoundaryPowerOnRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupIsVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionBlowupFrame
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupTowerGerm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PullbackToExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Set
universe u

section
variable {k : Type u} [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k]
  [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)]
variable {mm : ℕ} {tt : Fin mm → k}
variable {K K₂ : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K₂] [Algebra k K₂] [FaithfulSMul k K₂]
  [Algebra K K₂] [IsScalarTower k K K₂]
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {F₂ : EquivariantBoundaryVariety k K₂ (j + 1)} {T : K₂} {r₀ : ℕ}

theorem pullUp_of_restriction_radiusTorsor (hGOp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k tt) (hTGp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorIsLogRegular k tt) (hsc : BoundaryContainsParameters F tt)
    (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) (hr : 0 < r₀)
    (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) {s J : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : LocalSeminorm k K₂} (hw : w ∈ F₂.normSphere) (h : IsSeenMonomiallyAt F s J (restrictToSubfield (K := K) w)) :
    IsSeenMonomiallyAt F₂ (pullToExtension F.X s) (pullToExtension F.X J) w := by
  classical
  obtain ⟨R, hRg, hcR, Tm, hTm, hJT, hTv⟩ := h
  obtain ⟨⟨hwX, hw1, R0, hR0, hc0⟩, -⟩ := hw
  have hq := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.pullToExtensionIsAdmissible k K K₂ j F F₂ T r₀ s hRadiusTorsor hPr hr hs).1
  have h1 : (1 : K₂) ∈ pullToExtension F.X s w.R := by
    have hp : (1 : K₂) ∈ pullback F₂.X F₂.π w.R := by
      rw [(ToricExtension.idealSheafProperties k).pull_self F₂.var F₂.idl hwX]; exact hw1
    obtain ⟨-, n, hn⟩ := hq.2.2 w.R hwX hp
    rw [one_pow] at hn
    simpa only [spanIn, pullToExtension, Submodule.span_eq] using hn
  obtain ⟨R', hR'N, hcR'⟩ := NormalizedBlowupCalculus.exists_mem_normalizedBlowup_isCenteredAt (ToricExtension.chartAxioms k) (ToricExtension.varietyProperties k) (ToricExtension.normalizedBlowupProperties k) (ToricExtension.valuativePointProperties k) F₂.var hq.1 w hR0 hc0 hwX h1
  have htr := trace_mem_model_of_mem_model_pullUp (ToricExtension.chartAxioms k) (ToricExtension.gradingProperties k) (ToricExtension.varietyProperties k) (ToricExtension.modelProperties k) (ToricExtension.krullDomainProperty k) (ToricExtension.normalizationFinite k)
    (ToricExtension.idealSheafProperties k) (ToricExtension.normalizedBlowupProperties k) F F₂ hs hPr hr hRadiusTorsor ⟨R, hRg.1⟩ hR'N
  have hc1 : (restrictToSubfield (K := K) w).IsCentredAt (comapBase (K := K) R') :=
    ToricExtensionTube.isCentredAt_of_dominates (RadiusTorsor.dominates_refl _) (RationalIdealNorm.resTo_restrict w) hcR'
  have hNV : IsNormalVariety (normalizedBlowup F.X s) := ((ToricExtension.modelProperties k).var ⟨s, hs, rfl⟩).1
  have hRR : R = comapBase (K := K) R' := (ToricExtension.valuativePointProperties k).cen_uniq hNV hRg.1 htr hcR hc1
  have hdd : Dominates (comapBase (K := K) R') R := hRR ▸ RadiusTorsor.dominates_refl _
  have hdom : ∀ R0 ∈ F.X, Dominates (comapBase (K := K) R') R0 → Dominates R R0 := fun R0 _ hd => hRR ▸ hd
  obtain ⟨R₁, hR₁, hdR₁, huR₁, hlocR, g, hgR₁, hgR⟩ := exists_generator_boundaryIdeal_of_mem_model F hPr hs hRg.1
  obtain ⟨R₁', hR₁', -, -, -, -, -, -, hdom'⟩ := id hR'N
  obtain ⟨B', -, hB', -⟩ := (ToricExtension.varietyProperties k).pt ((ToricExtension.normalizedBlowupProperties k).var F₂.var hq.1).1 hR'N
  have hlocR' : IsLocalSubalgebra R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec (ToricExtension.chartAxioms k) hB'
  have hπq : F.IsAdmissibleIdeal F.X F.π := ((ToricExtension.modelProperties k).self F).2
  have hpiR' : pullback F₂.X F₂.π R' = spanIn R' (algebraMap K K₂ '' {g}) := by
    rw [pull_boundaryIdeal_eq_pull_pullUp hRadiusTorsor, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.pullToExtensionIsAdmissible k K K₂ j F F₂ T r₀ F.π hRadiusTorsor hPr hr hπq).2 R' hlocR' ⟨R₁', hR₁', hdom'⟩]
    exact ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hR₁ (hRR ▸ hdR₁) (fun R₂ hR₂ hd₂ => huR₁ R₂ hR₂ (hRR ▸ hd₂)) hgR₁
  obtain ⟨hW₁var, hW₁mod, -, hW₁inv⟩ := (ToricExtension.normalizedBlowupProperties k).var F.var hs.1
  have hW₁W₁ : IsOpenSubspace (normalizedBlowup F.X s) (normalizedBlowup F.X s) := ⟨subset_rfl, fun _ hR => (ToricExtension.varietyProperties k).pt hW₁var hR⟩
  have hpI := (ToricExtension.idealSheafProperties k).pull_idl F.var hW₁W₁ hW₁mod.1 F.idl
  have hpIdl : IsCoherentIdeal (normalizedBlowup F.X s) (frameBoundaryIdeal F) := hpI.1
  have hpInv : F.G.IsHomogeneousIdeal (normalizedBlowup F.X s) (frameBoundaryIdeal F) := hpI.2.2 F.G F.inv (hW₁inv F.G F.inv hs.2.1) F.πinv
  have hWmod : F.IsBlowupModel (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  have hPW : ∀ R ∈ normalizedBlowup F.X s, IsLogRegular (pullback F.X F.π) R → IsPrincipalAt (pullback F.X F.π) R ∨ IsSncAt (pullback F.X F.π) R := by
    intro R2 hR2 _
    obtain ⟨-, -, -, -, -, g2, -, h2⟩ := exists_generator_boundaryIdeal_of_mem_model F hPr hs hR2
    exact Or.inl ⟨g2, h2⟩
  have hGO0 := hGOp K j F hsc (normalizedBlowup F.X s) hWmod
  have hGO : IsOpenSubspace {R ∈ normalizedBlowup F.X s | IsLogRegular (pullback F.X F.π) R} (normalizedBlowup F.X s) ∧
      F.G.IsCoveredByHomogeneousCharts {R ∈ normalizedBlowup F.X s | IsLogRegular (pullback F.X F.π) R} := ⟨hGO0.1 hPW, hGO0.2.1 hPW⟩
  have hRV' : R ∈ {R ∈ normalizedBlowup F.X s | IsLogRegular (pullback F.X F.π) R} := hRg
  have hHV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F (normalizedBlowup F.X s) {R ∈ normalizedBlowup F.X s | IsLogRegular (pullback F.X F.π) R} (frameBoundaryIdeal F) unitIdeal r₀ :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator.radiusTorsorHypotheses_of_generator (ToricExtension.idealSheafProperties k) F hWmod hGO.1 ⟨R, hRV'⟩ hGO.2 hr (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator.isCoherentIdeal_mono hGO.1.1 hpIdl)
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator.isHomogeneousIdeal_mono hGO.1.1 hpInv) (fun R2 hR2 => boundaryIdeal_principal_of_mem_model hPr hs R2 (hGO.1.1 hR2))
  have heqV := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.torsorOpenInPulledModel (ToricExtension.chartAxioms k) (ToricExtension.gradingProperties k) (ToricExtension.varietyProperties k) (ToricExtension.modelProperties k) (ToricExtension.krullDomainProperty k) (ToricExtension.normalizationFinite k)
    (ToricExtension.idealSheafProperties k) (ToricExtension.normalizedBlowupProperties k) F F₂ {R ∈ normalizedBlowup F.X s | IsLogRegular (pullback F.X F.π) R} s r₀ T hs hGO.1 hGO.2 hPr hr hRadiusTorsor).1
  have hR'V : R' ∈ radiusTorsor F {R ∈ normalizedBlowup F.X s | IsLogRegular (pullback F.X F.π) R} r₀ T := by
    rw [heqV]; exact ⟨hR'N, hRR ▸ hRV'⟩
  have hgood' := hTGp K j F hsc (normalizedBlowup F.X s)
    {R ∈ normalizedBlowup F.X s | IsLogRegular (pullback F.X F.π) R} (frameBoundaryIdeal F) unitIdeal r₀ hHV K₂ T hRadiusTorsor.1 hRadiusTorsor.2.1
    (fun R2 hR2 => ⟨hR2.2, by obtain ⟨-, -, -, -, -, g2, -, h2⟩ := exists_generator_boundaryIdeal_of_mem_model F hPr hs hR2.1; exact ⟨g2, h2⟩⟩) R' hR'V
  have hlocD : IsLocalSubalgebra (comapBase (K := K) R') := hRR ▸ hlocR
  have hupV : pullToExtension {R ∈ normalizedBlowup F.X s | IsLogRegular (pullback F.X F.π) R} (pullback F.X F.π) R' =
      spanIn R' (algebraMap K K₂ '' {g}) :=
    ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hRV' hdd (fun R₂ hR₂ hd₂ => (ToricExtension.varietyProperties k).dom_eq hNV hR₂.1 hRg.1 hlocD hd₂ hdd) hgR
  have hGood : IsLogRegular (pullback F₂.X F₂.π) R' := by
    unfold IsLogRegular at hgood' ⊢; rw [hpiR', ← hupV]; exact hgood'
  refine ⟨R', ⟨hR'N, hGood⟩, hcR', Tm.image (algebraMap K K₂), ?_, ?_, ?_⟩
  · intro m' hm'
    rw [Finset.coe_image] at hm'
    obtain ⟨m, hm, rfl⟩ := hm'
    obtain ⟨hmR, hm0, hrad⟩ := hTm hm
    refine ⟨hdd.1 hmR, (map_ne_zero _).2 hm0, ?_⟩
    rw [pull_boundaryIdeal_eq_pull_pullUp hRadiusTorsor]
    exact pullback_pullToExtension_subset hdom (fun S hS => CubeExtension.spanIn_subset_radicalIn hS) (fun f hf => algebraMap_mem_radicalIn_of_le_comapBase hdd.1 (hrad hf))
  · refine pullback_pullToExtension_subset hdom (fun S hS => fun x hx => (Submodule.span_le.2 hS) hx) (fun f hf => ?_)
    have := algebraMap_mem_spanIn_image (R' := R') (fun a ha => hdd.1 ha) (hJT hf)
    rwa [Finset.coe_image]
  · intro m' hm'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
    rw [idealNorm_pullUp_eq_idealNorm_restriction hRadiusTorsor hr hPr hJ.1 hR0 hc0]
    exact hTv m hm
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace
