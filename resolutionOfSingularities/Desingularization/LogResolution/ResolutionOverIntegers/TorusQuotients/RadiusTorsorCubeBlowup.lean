import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorInNormalizedBlowup
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
universe u

variable (k : Type u) [CommRing k]

theorem radiusTorsorSubsetCubeBlowup_of_toricExtension (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hM : ModelProperties k)
    (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hCO : ToricExtensionDominatesUnique k) (hCV : ToricExtensionIsVariety k) (hToricExtensionPreservesIdeals : ToricExtensionPreservesIdeals k) (hCN : ToricExtensionBlowupComm k)
    (hFO : FrameOfHomogeneousOpen k) : RadiusTorsorSubsetCubeBlowup k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' N D r c₀ T F'' hH hc₀ hcube hbound
  have hH0 := hH
  obtain ⟨hWm, hV'o, hV'ne, hV'inv, hr, hNi, hDi, hNinv, hDinv, -, hmono⟩ := hH0
  have hWm0 := hWm
  obtain ⟨hWv, hWinv, -⟩ := hM.var hWm0
  have hWo := NumeratorDenominatorIdeals.isOpenSubspace_self hv hWv
  obtain ⟨JW', hJWQ, hWeq⟩ := hWm
  have hpcG : F''.G.pc = extendedGradingPiece F.G T :=
    ExtendedTorusGrading.piece_eq_extendedGradingPiece hcube.2.2.2.2.2.1 hcube.2.2.2.2.2.2 hcube.1 hcube.2.1
  have hNAdmissible : F.IsAdmissibleIdeal V' N := ⟨hNi, hNinv, fun R hR => by
    obtain ⟨m, hm, he⟩ := (hmono R hR).1; rw [he, radicalIn_spanIn_singleton]; exact hm.2.2⟩
  have hQD : F.IsAdmissibleIdeal V' D := ⟨hDi, hDinv, fun R hR => by
    obtain ⟨m, hm, he⟩ := (hmono R hR).2; rw [he, radicalIn_spanIn_singleton]; exact hm.2.2⟩
  obtain ⟨hNbQ, hNbe⟩ := hM.closeUp K j F W V' N hWm0 hV'o hV'ne hV'inv hNAdmissible
  obtain ⟨hDbQ, hDbe⟩ := hM.closeUp K j F W V' D hWm0 hV'o hV'ne hV'inv hQD
  obtain ⟨R₀, hR₀⟩ := hV'ne
  obtain ⟨FW, hFWX, hFWG, hFWπ, -⟩ := hFO K j F W W hWm0 hWo ⟨R₀, hV'o.1 hR₀⟩ hWinv
  have hpcW : F''.G.pc = extendedGradingPiece FW.G T := by rw [hFWG]; exact hpcG
  obtain ⟨hWcv, -, hchart⟩ := hCV K j FW c₀ hc₀ K' T F''.G hcube.1 hcube.2.1 hpcW
  have hCOW := hCO K j FW c₀ hc₀ K' T hcube.1 hcube.2.1
  have hCIW := hToricExtensionPreservesIdeals K j FW c₀ hc₀ K' T F''.G hcube.1 hcube.2.1 hpcW
  rw [hFWX, hFWπ] at hWcv hchart hCOW hCIW
  rw [hFWG] at hchart hCIW
  have hWc : cube W (pullback F.X F.π) c₀ T = normalizedBlowup F''.X (pullToExtension F.X JW') := by
    rw [hcube.2.2.1, hCN K j F c₀ hc₀ K' T hcube.1 hcube.2.1 JW' hJWQ, hWeq]
  have hCOF := hCO K j F c₀ hc₀ K' T hcube.1 hcube.2.1
  rw [← hcube.2.2.1] at hCOF
  have hCIF := hToricExtensionPreservesIdeals K j F c₀ hc₀ K' T F''.G hcube.1 hcube.2.1 hpcG JW' hJWQ.1
  rw [← hcube.2.2.1] at hCIF
  have hJc : F''.IsAdmissibleIdeal F''.X (pullToExtension F.X JW') := by
    refine ⟨hCIF.1, hCIF.2 hJWQ.2.1, fun R' hR' => ?_⟩
    obtain ⟨hl', Rx, hRx, hdx, -⟩ := hCOF R' hR'
    rw [hI.pull_self F''.var F''.idl hR', hcube.2.2.2.1 R' hR', pullToExtension_eq_spanIn_image_of_isNormalVariety hv F.var hl' hRx hdx]
    exact spanIn_image_subset_radicalIn_pullToExtension hv F.var (isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal hI hJWQ) hl' hRx hdx
  have hTmem : ∀ R ∈ cube W (pullback F.X F.π) c₀ T, T ^ r ∈ R := fun R hR =>
    R.pow_mem (TranscendentalExtension.mem_of_mem_cube hb hR) r
  have hT0 : T ^ r ≠ 0 := pow_ne_zero _ (fun h => hcube.1 (h ▸ isAlgebraic_zero))
  have hmuI := isCoherentIdeal_coordIdeal hb hTmem hT0
  have hmuinv : F''.G.IsHomogeneousIdeal (cube W (pullback F.X F.π) c₀ T) (spanSingleton (T ^ r)) :=
    isInvariant_coordIdeal_of_mem_piece hb hTmem (pow_mem_piece F''.G hcube.2.2.2.2.2.2 r)
  have hWco := NumeratorDenominatorIdeals.isOpenSubspace_self hv hWcv
  have hNup := hCIW (extendByClosure V' N) hNbQ.1
  have hDup := hCIW (extendByClosure V' D) hDbQ.1
  have hm := (hI.ops hDup.1 hmuI).1
  have hNcI := (hI.ops hNup.1 hm).2.1
  have hminv := (hI.ops_inv hDup.1 (hDup.2 hDbQ.2.1) hmuinv).1
  have hNcinv := (hI.ops_inv hNup.1 (hNup.2 hNbQ.2.1) hminv).2.1
  have hcosN : IsCosupportedIn (cube W (pullback F.X F.π) c₀ T) (pullToExtension W (extendByClosure V' N)) (pullback F''.X F''.π) := by
    intro R' hR'
    have hR'n : R' ∈ normalizedBlowup F''.X (pullToExtension F.X JW') := by rw [← hWc]; exact hR'
    obtain ⟨R₁, hR₁, hd₁⟩ := (normalizedBlowup_liesOver : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup F''.X (pullToExtension F.X JW')) F''.X) R' hR'n
    have hl' : IsLocalSubalgebra R' := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hWcv hR').1
    obtain ⟨-, Rx, hRx, hdx₁, -⟩ := hCOF R₁ hR₁
    obtain ⟨-, Rw, hRw, hdw, -⟩ := hCOW R' hR'
    have hdx : Dominates (comapBase (K := K) R') Rx := dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hd₁) hdx₁
    have hRwX : Dominates Rw Rx := by
      have hWX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W F.X := by rw [hWeq]; exact normalizedBlowup_liesOver
      obtain ⟨Rx', hRx', hd'⟩ := hWX Rw hRw
      have e : Rx' = Rx := hv.dom_eq F.var hRx' hRx (CubeExtension.isLocalSubalgebra_comapBase hl') (dominates_trans hdw hd') hdx
      rw [← e]; exact hd'
    rw [pullback_boundaryIdeal_eq_spanIn_image_of_isCubeFrame hb hv hI hcube hl' hR₁ hd₁ hRx hdx₁]
    refine (spanIn_mono (Set.image_mono (fun f hf => show f ∈ pullback F.X F.π Rw from subset_spanIn ⟨Rx, hRx, hRwX, hf⟩))).trans ?_
    exact spanIn_image_subset_radicalIn_pullToExtension hv hWv hNbQ.2.2 hl' hRw hdw
  have hNcQ : F''.IsAdmissibleIdeal (normalizedBlowup F''.X (pullToExtension F.X JW')) (idealAdd (pullToExtension W (extendByClosure V' N)) (idealMul (pullToExtension W (extendByClosure V' D)) (spanSingleton (T ^ r)))) := by
    rw [← hWc]
    exact ⟨hNcI, hNcinv, (hI.ops_cos hWco hNup.1 hm hcosN).2.1⟩
  obtain ⟨It, -, hItQ, hIteq, -⟩ := hM.blowupBlowup K' (j + 1) F'' _ _ hJc hNcQ
  refine ⟨It, hItQ, ?_⟩
  rw [hIteq, ← hWc]
  refine radiusTorsorOfIdeals_subset_normalizedBlowup hb hv hI hN hk hnf hH hcube.1 hcube.2.1 hWv hbound hFWX hFWG hFWπ
    (fun A S h1 h2 h3 h4 h5 h6 => (hchart A S h1 h2 h3 h4 h5 h6).2.2.1) hWcv
    (fun R' hR' => by obtain ⟨-, Rw, hRw, hdw, -⟩ := hCOW R' hR'; exact ⟨Rw, hRw, hdw⟩) hNbe hDbe ?_
  exact hNcI

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
