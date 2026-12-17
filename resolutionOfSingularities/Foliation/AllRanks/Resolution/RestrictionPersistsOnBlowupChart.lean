import Foliation.AllRanks.Resolution.RestrictionBlowupChartTransfer

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

theorem blowupChartRestriction : AnyUniverse.BlowupChartRestriction.{u} := by
  intro M M' _ _ Δ r hr ci v h0 hH hx0 ha
  refine ⟨transformedCoordinate_mem_R_nextStageInvariant_eq_one_isContactSystem Δ hr ci v h0 hH hx0 ha, ?_⟩
  intro Δ' π ρ r' hr' ciM hD' hRes hHM hw hN hF hJ
  subst hr hr'
  have hw1 : 1 ≤ ci.denominator := hH.2.1
  have hN1 : 1 ≤ ci.exponent := hH.2.2.1
  have hwa : ci.scaledWeight ⟨0, h0⟩ = ci.denominator := wa_zero_eq_w_of_a_eq_one hH h0 ha
  obtain ⟨-, -, hs, hker, honto, hsemi, hkerρ, hact, hbrk, hR'⟩ := hRes
  refine ⟨Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_toAdjoinRadicalAway ci ciM π hw hN hF, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radical ci ciM π hw hN hF,
    Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_mem_chartRing ci ciM π hw hN hF hw1 hJ, Foliation.AllRanks.Resolution.BlowupChartRingMap.exists_adjoinRadicalAwayMap_eq_of_mem_chartRing ci ciM π hw hN hF hw1 hJ hs,
    Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_eq_zero_iff ci ciM π hw hN hF hw1 hs h0 hker hwa, ?_⟩
  intro Dt hE D1 hC DtM hEM D1M hCM hx
  obtain ⟨h, hD, hbr, hR1⟩ := hC
  obtain ⟨hM, hDM, hbrM, hRM⟩ := hCM
  have hdec := hH.2.2.2.2.2.2.2.1
  have hdecM := hHM.2.2.2.2.2.2.2.1
  have hRJ : ∀ f ∈ Δ.ideal, f ∈ ci.reesIdeal 1 := hH.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hτι := Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_toAdjoinRadicalAway ci ciM π hw hN hF
  have hτs := Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radical ci ciM π hw hN hF
  have hτsp := Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radicalZpow ci ciM π hw hN hF
  have hmaps := Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_mem_chartRing ci ciM π hw hN hF hw1 hJ
  have hontoτ := Foliation.AllRanks.Resolution.BlowupChartRingMap.exists_adjoinRadicalAwayMap_eq_of_mem_chartRing ci ciM π hw hN hF hw1 hJ hs
  have hkerτ := Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_eq_zero_iff ci ciM π hw hN hF hw1 hs h0 hker hwa
  have hπx : π (ci.contact ⟨0, h0⟩) = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self _
  have hτx : Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF (ci.chartContact ⟨0, h0⟩) = 0 := by
    rw [BlowupChartData.chartContact, _root_.map_mul, hτι, hπx, _root_.map_zero, zero_mul]
  have htact := fun g hg z => laurentChartTransferHom_actionLocal_fieldToLocal Δ Δ' ci ciM π ρ (ci.contact ⟨0, h0⟩) hact hw hN hF hD'.2.1 hw1 hN1
    Dt hE DtM hEM g hg z
  have hmem := fun η => transferFieldDropFirst_blowupFieldOfCoords_mem_chartFields ci ciM hdec h0 ρ (Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF) π hH hHM hw hs
    hJ hact hτs hmaps D1 h η
  let τ : ci.chartRing →+* ciM.chartRing := RingHom.codRestrict
    ((Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF).comp ci.chartRing.val.toRingHom) ciM.chartRing (fun m => hmaps _ m.2)
  have hτ : ∀ m, (τ m : ciM.AdjoinRadicalAway) = Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF m := fun m => rfl
  refine ⟨τ, hτ,
    blowupChart_R_eq_map_of_restriction ci ciM π hs hR' hw hw1 hRJ _ hτι hτsp τ hτ D1 D1M hR1 hRM,
    blowupChartTransfer ci ciM hdec hdecM h0 ρ (Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF) D1 D1M h hM, ?_, ?_, ?_, ?_, ?_⟩
  · intro η'
    exact blowupChartTransfer_surjOn_G ci ciM hdec hdecM h0 ρ _ D1 D1M h hM hH hHM hw π hs hJ hact honto hsemi
      hτι hτs hτsp hontoτ Dt hE ha hτx hD hx η'
  · intro η _ ζ _ f
    exact blowupChartTransfer_smul_add ci ciM hdec hdecM h0 ρ _ D1 D1M h hM hmem τ hτ f η ζ
  · intro η hη f
    exact blowupChartTransfer_act ci ciM hdec hdecM h0 ρ _ D1 D1M h hM hmem hH Dt DtM hE ha hτx hD hDM htact
      τ hτ hx η hη f
  · intro η hη
    simpa only [funext_iff, Pi.smul_apply, smul_eq_mul] using
      blowupChartTransfer_eq_zero_iff ci ciM hdec hdecM h0 ρ _ D1 D1M h hM hmem hH π hs hker honto hsemi hkerρ
        hτs hkerτ Dt hE ha hD τ hτ hτx hx η hη
  · intro η hη ζ hζ
    exact blowupChartTransfer_brk ci ciM hdec hdecM h0 ρ _ D1 D1M h hM hmem hH hH.1 π Dt DtM hE hEM hsemi hτι
      hbrk htact ha hτx hD hbr hDM hbrM hx η hη ζ hζ

end Foliation.AllRanks.Resolution

end
