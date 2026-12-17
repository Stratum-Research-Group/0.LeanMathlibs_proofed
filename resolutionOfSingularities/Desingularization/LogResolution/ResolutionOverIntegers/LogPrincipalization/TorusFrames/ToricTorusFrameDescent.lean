import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace TorusTowerExtension.TorusGrading

theorem torusGrading_ext {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} {G₁ G₂ : TorusGrading k K j}
    (h : G₁.pc = G₂.pc) : G₁ = G₂ := by
  cases G₁; cases G₂; cases h; rfl

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂]
  [FaithfulSMul Λ K₂] [Algebra K K₂] [IsScalarTower Λ K K₂]

theorem pullToExtension_pullback_eq_frameBoundaryIdeal (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ)
    (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) {J : IdealSheaf Λ K}
    (hJ : F.IsAdmissibleIdeal F.X J) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) {V : PointSpace Λ K} (hVo : IsOpenSubspace V (normalizedBlowup F.X J))
    (hVne : V.Nonempty) (hVinv : F.G.IsCoveredByHomogeneousCharts V) {r₀ : ℕ} (hr : 0 < r₀) {T : K₂} (hRad : IsRadiusTorsorVariable F F₂ T r₀)
    {R' : Subalgebra Λ K₂} (hR' : R' ∈ radiusTorsor F V r₀ T) :
    pullToExtension V (pullback F.X F.π) R' = frameBoundaryIdeal F₂ R' := by
  have hH := TorsorChart.torsorHypotheses_of_isOpenSubspace_normalizedBlowup hb hv hm hI hN F hJ hPr hVo hVne hVinv hr
  have hRad' := hRad
  obtain ⟨hTt, hTK, hX₂, hπ₂, -⟩ := hRad'
  have hVvar : IsNormalVariety V := hv.openVar K V (normalizedBlowup F.X J) (hN.var F.var hJ.1).1 hVo hVne
  have hT0 := (torsorOpenInPulledModel hb hgr hv hm hk hnf hI hN F F₂) V J r₀ T hJ hVo hVinv hPr hr hRad
  have hR'n : R' ∈ preimageOver (normalizedBlowup F₂.X (pullToExtension F.X J)) V := hT0.1 ▸ hR'
  obtain ⟨A, m₁, m₂, hD, hRs⟩ := hR'
  have hR₁A : comapBase (K := K) R' ∈ spec A := TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hH hTt hTK hD hRs
  have hR₁V : comapBase (K := K) R' ∈ V := hD.2.2.1 hR₁A
  have hloc₁ : IsLocalSubalgebra (comapBase (K := K) R') := (hb.spec_iff.1 hR₁A).1
  have hlocR' : IsLocalSubalgebra R' := (hb.spec_iff.1 hRs).1
  obtain ⟨⟨R₂, hR₂X, -, -, -, -, -, -, hd₂⟩, -⟩ := hR'n
  have hHX := TorsorChart.torsorHypotheses_space hv hm hI F hr hPr
  have hR₂t : R₂ ∈ radiusTorsorOfIdeals F.G F.X F.π unitIdeal r₀ T := hX₂ ▸ hR₂X
  obtain ⟨A₀, n₁, n₂, hD₀, hR₂s⟩ := hR₂t
  have hR₀A : comapBase (K := K) R₂ ∈ spec A₀ := TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hHX hTt hTK hD₀ hR₂s
  have hR₀X : comapBase (K := K) R₂ ∈ F.X := hD₀.2.2.1 hR₀A
  have hloc₀ : IsLocalSubalgebra (comapBase (K := K) R₂) := (hb.spec_iff.1 hR₀A).1
  obtain ⟨g, hg⟩ := hPr _ hR₀X
  have hd₁ : Dominates (comapBase (K := K) R') (comapBase (K := K) R₂) := ToricExtensionRegularity.dominates_comapBase hd₂
  have hpull₁ : pullback F.X F.π (comapBase (K := K) R') = spanIn (comapBase (K := K) R') {g} := by
    rw [hI.pull_at F.var hR₀X hloc₁ hd₁, hg, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd₁.1]
  have hup₁ : pullToExtension V (pullback F.X F.π) R' = spanIn R' {algebraMap K K₂ g} := by
    rw [ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hR₁V (RadiusTorsor.dominates_refl _)
      (fun R hR hdR => hv.dom_eq hVvar hR hR₁V hloc₁ hdR (RadiusTorsor.dominates_refl _)) hpull₁, Set.image_singleton]
  have hπR₂ : F₂.π R₂ = spanIn R₂ {algebraMap K K₂ g} := by
    rw [hπ₂ R₂ hR₂X, ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hR₀X (RadiusTorsor.dominates_refl _)
      (fun R hR hdR => hv.dom_eq F.var hR hR₀X hloc₀ hdR (RadiusTorsor.dominates_refl _))
      ((hI.pull_self F.var F.idl hR₀X).trans hg), Set.image_singleton]
  have hpull₂ : frameBoundaryIdeal F₂ R' = spanIn R' {algebraMap K K₂ g} := by
    show pullback F₂.X F₂.π R' = _
    rw [hI.pull_at F₂.var hR₂X hlocR' hd₂, hπR₂, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd₂.1]
  rw [hup₁, hpull₂]

end
end TorusTowerExtension.TorusGrading

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
