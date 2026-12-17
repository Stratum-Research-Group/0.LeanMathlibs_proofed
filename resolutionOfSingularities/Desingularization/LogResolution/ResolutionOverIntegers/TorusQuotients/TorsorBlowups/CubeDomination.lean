import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.SpanSingletonAddBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace CubeDomination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {μ : K'} {F' : EquivariantBoundaryVariety k K' (j + 1)} {I : IdealSheaf k K} {U : PointSpace k K}

theorem cube_isNormalVariety_and_dominates (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hgr : GradingProperties k) (hM : ModelProperties k)
    (hcube : IsCubeFrame F 1 μ F') (hleaf : InvariantMonomialIdeal.IsRegularInvariantOpenOfModel F I U) (hne : (cube U (pullback F.X F.π) 1 μ).Nonempty) :
    IsNormalVariety (cube U (pullback F.X F.π) 1 μ) ∧ F'.G.IsCoveredByHomogeneousCharts (cube U (pullback F.X F.π) 1 μ) ∧
    (∀ Rc ∈ cube U (pullback F.X F.π) 1 μ, ∃ R₀ ∈ F'.X, Dominates Rc R₀) ∧
    (∀ R₀ ∈ F'.X, ∃ Rx ∈ F.X, Dominates (comapBase (K := K) R₀) Rx) ∧
    (∀ Rc ∈ cube U (pullback F.X F.π) 1 μ, ∃ Ru ∈ U, Dominates (comapBase (K := K) Rc) Ru) := by
  obtain ⟨htr, hadj, hX, -, -, hup, hμ⟩ := hcube
  obtain ⟨hIq, hUo, hUne, hUinv, -⟩ := hleaf
  have hFO := frameOfHomogeneousOpen_of_gradingProperties hb hv hgr hI hM
  have hCV := toricExtensionIsVariety_of_properties k hb hgr hv hI hN
  have hCO := toricExtensionDominatesUnique k hb hv
  obtain ⟨-, hc2, hc3, hc4⟩ := HomogeneousCubeCharts.cube_isOpenSubspace_and_isCoveredByHomogeneousCharts hv hM hFO hCV hCO (toricExtensionGradingExists k) F μ F'.G hup hμ htr hadj hIq
    hUo hUne hUinv
  have hW : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hIq, rfl⟩
  obtain ⟨hWv, hWinv, -⟩ := hM.var hW
  obtain ⟨R₀, hR₀⟩ := hUne
  obtain ⟨FW, hFWX, hFWG, hFWπ, -⟩ := hFO K j F (normalizedBlowup F.X I) (normalizedBlowup F.X I) hW (NumeratorDenominatorIdeals.isOpenSubspace_self hv hWv)
    ⟨R₀, hUo.1 hR₀⟩ hWinv
  obtain ⟨G', hG'⟩ := toricExtensionGradingExists k K j F.G K' μ htr hadj
  obtain ⟨hCvar, -, -⟩ := hCV K j FW 1 one_pos K' μ G' htr hadj (by rw [hFWG]; exact hG')
  rw [hFWX, hFWπ] at hCvar
  have hvar : IsNormalVariety (cube U (pullback F.X F.π) 1 μ) := hv.openVar K' _ _ hCvar hc3 hne
  have hnb := toricExtensionBlowupComm_of_toricExtensionIsVariety k hb hv hI hN hCV K j F 1 one_pos K' μ htr hadj I hIq
  refine ⟨hvar, hc4, fun Rc hRc => ?_, fun R₁ hR₁ => ?_, fun Rc hRc => ((hc2 Rc).1 hRc).2⟩
  · have h1 := ((hc2 Rc).1 hRc).1
    rw [← hnb] at h1
    obtain ⟨R₂, hR₂, hd⟩ := (normalizedBlowup_liesOver : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup (cube F.X F.π 1 μ) (pullToExtension F.X I)) _) Rc h1
    exact ⟨R₂, by rw [hX]; exact hR₂, hd⟩
  · rw [hX] at hR₁
    obtain ⟨-, Rx, hRx, hd, -⟩ := hCO K j F 1 one_pos K' μ htr hadj R₁ hR₁
    exact ⟨Rx, hRx, hd⟩

theorem exists_mem_cube_dominates_of_pullback_subset_spanIn (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hgr : GradingProperties k) (hM : ModelProperties k)
    (hcube : IsCubeFrame F 1 μ F') (hleaf : InvariantMonomialIdeal.IsRegularInvariantOpenOfModel F I U)
    {Z : PointSpace k K} (hZU : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver Z U) {Fp : EquivariantBoundaryVariety k K' (j + 1)}
    (hπp : ∀ Rt ∈ Fp.X, Fp.π Rt = pullToExtension Z (pullback F.X F.π) Rt)
    (htZ : ∀ Rt ∈ Fp.X, comapBase (K := K) Rt ∈ Z) (hμm : ∀ Rt ∈ Fp.X, μ ∈ Rt)
    {R Rt : Subalgebra k K'} (hl : IsLocalSubalgebra R) (hn : IsNormal R) (hRt : Rt ∈ Fp.X) (hd : Dominates R Rt)
    (hO : pullback Fp.X Fp.π R ⊆ spanIn R {μ}) :
    ∃ Rc ∈ cube U (pullback F.X F.π) 1 μ, Dominates R Rc := by
  obtain ⟨htrμ, hadj, -, -, -, hup, hμ⟩ := hcube
  obtain ⟨hIq, hUo, hUne, hUinv, -⟩ := hleaf
  have hμ0 : μ ≠ 0 := fun h => htrμ (h ▸ isAlgebraic_zero)
  have hFO := frameOfHomogeneousOpen_of_gradingProperties hb hv hgr hI hM
  have hCV := toricExtensionIsVariety_of_properties k hb hgr hv hI hN
  have hCO := toricExtensionDominatesUnique k hb hv
  obtain ⟨hc1, hc2, -, -⟩ := HomogeneousCubeCharts.cube_isOpenSubspace_and_isCoveredByHomogeneousCharts hv hM hFO hCV hCO (toricExtensionGradingExists k) F μ F'.G hup hμ htrμ hadj hIq
    hUo hUne hUinv
  have hW : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hIq, rfl⟩
  obtain ⟨hWv, hWinv, -⟩ := hM.var hW
  obtain ⟨Ru, hRu, hdu⟩ := hZU _ (htZ Rt hRt)
  obtain ⟨FW, hFWX, hFWG, hFWπ, -⟩ := hFO K j F (normalizedBlowup F.X I) (normalizedBlowup F.X I) hW (NumeratorDenominatorIdeals.isOpenSubspace_self hv hWv)
    ⟨Ru, hUo.1 hRu⟩ hWinv
  obtain ⟨G', hG'⟩ := toricExtensionGradingExists k K j F.G K' μ htrμ hadj
  obtain ⟨-, -, hch⟩ := hCV K j FW 1 one_pos K' μ G' htrμ hadj (by rw [hFWG]; exact hG')
  obtain ⟨A, hA, hAi, hRuA, hAW, S, hSA, hS0, hSπ⟩ := FW.πdeg0 Ru (by rw [hFWX]; exact hUo.1 hRu)
  obtain ⟨-, -, hspec, -⟩ := hch A S hA hAi hAW hSA hS0 hSπ
  rw [hFWX, hFWπ] at hspec
  have hdR : Dominates (comapBase (K := K) R) Ru := dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hd) hdu
  have hAR : A ≤ comapBase (K := K) R := (RadiusTorsor.le_of_mem_spec hRuA).trans hdR.1
  have hμR : μ ∈ R := hd.1 (hμm Rt hRt)
  have hle : toricExtensionChart A S 1 μ ≤ R := by
    refine RadiusTorsor.normalization_le_of_le (Algebra.adjoin_le ?_) hn
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact ToricExtensionNormalizedBlowup.adjoinElement_le_iff.2 ⟨hAR, hμR⟩ hx
    · have hs0 : s 0 ∈ pullback F.X F.π Ru := by rw [← hFWπ, hSπ Ru hRuA]; exact subset_spanIn (hs 0)
      have hs1 : s 0 ∈ pullback F.X F.π (comapBase (K := K) Rt) := by
        refine spanIn_mono_subalgebra hdu.1 _ (spanIn_mono ?_ hs0)
        rintro f ⟨Rx, hRx, hdx, hf⟩; exact ⟨Rx, hRx, dominates_trans hdu hdx, hf⟩
      have hs2 : algebraMap K K' (s 0) ∈ pullback Fp.X Fp.π R := by
        refine subset_spanIn ⟨Rt, hRt, hd, ?_⟩
        rw [hπp Rt hRt]; exact subset_spanIn ⟨s 0, ⟨_, htZ Rt hRt, dominates_refl _, hs1⟩, rfl⟩
      obtain ⟨c, hc⟩ := mem_spanIn_singleton.1 (hO hs2)
      have e : algebraMap K K' (∏ i, s i) / μ = c := by
        rw [Fin.prod_univ_one, ← hc, mul_div_assoc, div_self hμ0, mul_one]
      rw [SetLike.mem_coe, e]; exact c.2
  obtain ⟨Rc, ⟨hRcA, hdc⟩, -⟩ := hb.centre hl hle
  have hRcW : Rc ∈ cube (normalizedBlowup F.X I) (pullback F.X F.π) 1 μ := by rw [hspec] at hRcA; exact hRcA.1
  obtain ⟨-, R', hR', hd', -⟩ := hc1 Rc hRcW
  have e : R' = Ru := hv.dom_eq hWv hR' (hUo.1 hRu) (CubeExtension.isLocalSubalgebra_comapBase hl)
    (dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hdc) hd') hdR
  subst e
  exact ⟨Rc, (hc2 Rc).2 ⟨hRcW, R', hRu, hd'⟩, hdc⟩

end
end CubeDomination
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
