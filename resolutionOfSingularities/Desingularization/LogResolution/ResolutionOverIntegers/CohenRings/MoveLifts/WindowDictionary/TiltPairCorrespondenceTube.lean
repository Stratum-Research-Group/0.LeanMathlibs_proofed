import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LiftedIdealNormUniformizerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace LiftedIdealNormBounds

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field kb] [Field Kb] [Algebra kb Kb]
  [FaithfulSMul kb Kb]

theorem idealNorm_eq_of_isChartForm (hPt : ValuativePointProperties kb) {W : PointSpace kb Kb} (hW : IsNormalVariety W) {J : IdealSheaf kb Kb} (hJ : IsCoherentIdeal W J)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb) (hAW : spec D.Rb ⊆ W) {τ₁ τ₂ : TiltPoint Vp kb Kb}
    {τc : D.S →+* O} (h₁ : D.IsChartForm Vp τ₁ τc) (h₂ : D.IsChartForm Vp τ₂ τc) {w₁ w₂ : LocalSeminorm kb Kb} (hO₁ : τ₁.LiesOver w₁)
    (hO₂ : τ₂.LiesOver w₂) : idealNorm W J w₁ = idealNorm W J w₂ := by
  obtain ⟨S, hSf, hSA, ⟨f0, hf0S, -⟩, hSgen⟩ := hJ D.Rb hA hAW
  have hval : ∀ {τ : TiltPoint Vp kb Kb} {w : LocalSeminorm kb Kb}, D.IsChartForm Vp τ τc → τ.LiesOver w →
      ∀ x : D.Rb, ∀ s, Ideal.Quotient.mk _ s = D.ιb x → w.v (x : Kb) = (Vp.v (τc s) : ℝ) := by
    intro τ w h hO x s hs
    rw [hO.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm Vp D τ τc h x s hs
  have hv : ∀ x ∈ D.Rb, w₁.v x = w₂.v x := by
    intro x hx
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨x, hx⟩)
    rw [hval h₁ hO₁ ⟨x, hx⟩ s hs, hval h₂ hO₂ ⟨x, hx⟩ s hs]
  have key : ∀ {τ : TiltPoint Vp kb Kb} {w : LocalSeminorm kb Kb}, D.IsChartForm Vp τ τc → τ.LiesOver w →
      (∃ g ∈ S, idealNorm W J w = w.v g) ∧ ∀ f ∈ S, w.v f ≤ idealNorm W J w := by
    intro τ w h hO
    have hle : D.Rb ≤ w.R := fun x hx => by rw [hO.1]; exact h.1 ⟨x, hx⟩
    have h1 : ∀ f ∈ D.Rb, w.v f ≤ 1 := by
      intro f hf
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)
      rw [hval h hO ⟨f, hf⟩ s hs]; exact_mod_cast Vp.le_one _
    obtain ⟨R, hR, hc⟩ := hPt.cen_ex hle h1
    have hSR : S ⊆ (R : Set Kb) := fun f hf => le_of_mem_spec hR (hSA hf)
    obtain ⟨hg, hall⟩ := hPt.norm hW (hAW hR) hc hSf ⟨f0, hf0S⟩ hSR (hSgen R hR)
    refine ⟨hg, fun f hf => hall f ?_⟩
    rw [hSgen R hR]; exact Submodule.subset_span hf
  obtain ⟨⟨g₁, hg₁, e₁⟩, a₁⟩ := key h₁ hO₁
  obtain ⟨⟨g₂, hg₂, e₂⟩, a₂⟩ := key h₂ hO₂
  refine le_antisymm ?_ ?_
  · rw [e₁, hv g₁ (hSA hg₁)]; exact a₂ g₁ hg₁
  · rw [e₂, ← hv g₂ (hSA hg₂)]; exact a₁ g₂ hg₂
end

theorem tiltPairCorrespondenceTube (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : PartnerNormEqTubePartnerNorm p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy Jb hJb P τ wb hC hO
  obtain ⟨hB, hVa, hI, hPt⟩ := chartAxioms_and_properties_of_isNoetherianRing kb
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap kb yy.tiltData.Kb).injective
  obtain ⟨D, hD, jP, τc, hChartLiftP, hT, hCo⟩ := hC
  obtain ⟨τ', w, hT', hO', htube⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_mem_boundaryTube_of_isChartForm Vp yy.tiltData.T hB hVa hI hPt hD hT
  obtain ⟨hAch, hAX, -⟩ := yy.tiltData.T.chRb D hD
  have hsub : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb (spec D.Rb) ⊆ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb yy.tiltData.T.Fb.X := by
    rintro w' ⟨h1, h2, R, ⟨hR, hR'⟩, hc⟩; exact ⟨h1, h2, R, ⟨hAX hR, hR'⟩, hc⟩
  refine ⟨P, τ', w, ⟨D, hD, jP, τc, hChartLiftP, hT', hCo⟩, hO', hsub htube,
    idealNorm_eq_of_isChartForm hPt yy.tiltData.T.Fb.var hJb D hAch hAX hT' hT hO' hO, _, ⟨D, hD, jP, hChartLiftP, rfl⟩,
    D, hD, jP, jP, hChartLiftP, hChartLiftP, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span 0 (by rw [map_zero]; exact zero_lt_one)
      (fun s => by rw [sub_self]; exact Ideal.zero_mem _), ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.chartDistance_self, NNReal.coe_zero]; exact NNReal.coe_nonneg _

end LiftedIdealNormBounds
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
