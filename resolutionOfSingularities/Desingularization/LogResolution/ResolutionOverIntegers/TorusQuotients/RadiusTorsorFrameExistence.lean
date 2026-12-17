import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorCubeBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupModelDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroIdealOfGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupComapOfAdmissible
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealProduct
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientEquivariance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
universe u

variable (k : Type u) [CommRing k]

theorem existsRadiusTorsorFrame_of_radiusTorsorProperties (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hgr : GradingProperties k)
    (hg : ToricExtensionGradingExists k) (htr : RadiusTorsorRestrictMemSpecOfMemChart k) (hvar : RadiusTorsorIsVariety k) (hid : RadiusTorsorPullbackIdealDegreeZeroGenerated k) (hreg : RadiusTorsorGoodOfOneMemPullbackIdeal k) :
    ExistsRadiusTorsorFrame k := by
  intro K _ _ _ j F W V' N D r hMod hOpen hNe hInv hr hNI hDI hNinv hDinv hND hMono K' _ _ _ _ T hT hTK
  have hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' N D r := ⟨hMod, hOpen, hNe, hInv, hr, hNI, hDI, hNinv, hDinv, hND, hMono⟩
  obtain ⟨G', hG'⟩ := hg K j F.G K' T hT hTK
  have hvar1 := hvar K j F W V' N D r hH K' T hT hTK
  have hinv1 := isCoveredByHomogeneousCharts_radiusTorsorOfIdeals hb hgr hnf hni hH hTK hG'
  obtain ⟨hidl, hπinv, hdeg0⟩ := hid K j F W V' N D r hH K' T G' hT hTK hG'
  have hov' := isLocalSubalgebra_and_normal_of_mem_radiusTorsorOfIdeals hb hnf htr hH hT hTK
  have hpπ : ∀ R' ∈ radiusTorsorOfIdeals F.G V' N D r T, ((F.p : ℕ) : K') ∈ pullToExtension V' (pullback F.X F.π) R' := by
    intro R' hR'
    obtain ⟨A, m₁, m₂, hD, hRA⟩ := id hR'
    have hR1 : comapBase R' ∈ V' := hD.2.2.1 ((hov' R' hR').2.2 A m₁ m₂ hD hRA)
    obtain ⟨J, -, hWJ⟩ := hMod
    have hR1W : comapBase R' ∈ normalizedBlowup F.X J := hWJ ▸ hOpen.1 hR1
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR1W
    have hpd : ((F.p : ℕ) : K) ∈ pullback F.X F.π (comapBase R') :=
      Submodule.subset_span ⟨R0, hR0, hdom, F.pπ R0 hR0⟩
    exact Submodule.subset_span ⟨_, ⟨comapBase R', hR1, dominates_refl _, hpd⟩, map_natCast _ _⟩
  let F' : EquivariantBoundaryVariety k K' (j + 1) :=
    { X := radiusTorsorOfIdeals F.G V' N D r T, G := G', π := pullToExtension V' (pullback F.X F.π), var := hvar1, inv := hinv1,
      idl := hidl, πinv := hπinv, reg := hreg K j F W V' N D r hH K' T hT hTK, p := F.p, p_prime := F.p_prime,
      p_nonunit := F.p_nonunit, pπ := hpπ, πdeg0 := hdeg0 }
  refine ⟨F', rfl, fun _ _ => rfl, rfl, ?_, ?_, ?_⟩
  · intro l f hf
    show algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)
    rw [hG']
    simp only [extendedGradingPiece, Fin.init_snoc, Fin.snoc_last]
    exact ⟨_, ⟨f, hf, rfl⟩, by simp⟩
  · show T ∈ G'.pc (Fin.snoc 0 1)
    rw [hG']
    simp only [extendedGradingPiece, Fin.init_snoc, Fin.snoc_last]
    exact ⟨_, ⟨1, F.G.one, rfl⟩, by simp⟩
  · intro A m₁ m₂ hD
    have htop : (⊤ : Subalgebra k K) ∈ spec A := hb.top hD.1.2.1
    obtain ⟨h₁, h₂, -, -⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD htop
    exact fun R' hR' => ⟨le_of_mem_spec hR' (radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).1, radiusTorsorUnit_ne_zero h₁ h₂ (ne_zero_of_transcendental hT),
      le_of_mem_spec hR' (radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).2⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
