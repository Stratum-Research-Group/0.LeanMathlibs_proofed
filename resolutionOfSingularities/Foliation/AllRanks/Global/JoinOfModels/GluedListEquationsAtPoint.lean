import Foliation.AllRanks.Global.JoinOfModels.MixedIdealNearCentre

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section gen
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem cartierQuotient_mixedIdealA_eq_span_pow {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) {R : Subalgebra k K} (hRst : R ∈ G.gluedModel ch)
    (hRO : R ∈ normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch)))
    (hIa : pullback W (G.mixedIdealA ch) R ⊆ pullback W (mulIdeal (powIdeal G.blowupIdealA ch.gluingExponent) (G.denominatorA ch)) R)
    (hID : ∀ i, pullback W (G.mixedMemberIdealA ch i) R ⊆ pullback W (mulIdeal (powIdeal (G.closureIdealA ch i) ch.gluingExponent) (G.denominatorA ch)) R)
    {j : K} (hj0 : j ≠ 0) (hj : pullback W G.blowupIdealA R = spanIn R {j}) :
    cartierQuotient W (G.mixedIdealA ch) (G.denominatorA ch) R = spanIn R {j ^ ch.gluingExponent} ∧
      ∀ i (h : K), h ≠ 0 → pullback (G.pieceA ∩ G.pieceB) (G.listA.ideal i) R = spanIn R {h} →
        cartierQuotient W (G.mixedMemberIdealA ch i) (G.denominatorA ch) R = spanIn R {(j ^ ch.closureExponent * h) ^ ch.gluingExponent} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hJst := ((admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch).2.2.2.2.1
  have hJa : IsFrameSupportedIdeal W β G.blowupIdealA := hG.1
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hJa.1
  have hSa := hG.2.2.1
  have hSb := hG.2.2.2.1
  have hLaOn := hG.2.2.2.2.1
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hOa : IsOpenSubspace (G.pieceA ∩ G.pieceB) (normalizedBlowup W G.blowupIdealA) := (ChartProperties.normalVarietyProperties k).inter hSa hSb
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hRO
  have hOv : IsNormalVariety (G.pieceA ∩ G.pieceB) := (ChartProperties.normalVarietyProperties k).openVar K _ _ hva.1 hOa ⟨R₀, hR₀⟩
  have hSav : IsNormalVariety G.pieceA := (ChartProperties.normalVarietyProperties k).openVar K _ _ hva.1 hSa ⟨R₀, hR₀.1⟩
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hvst.1 hRst
  obtain ⟨RW, hRW, hdW⟩ := hva.2.1.1 R₀ (hOa.1 hR₀)
  have hR₀l : IsLocalSubalgebra R₀ := Seeing.isLocalSubalgebra_of_mem_isVariety hOv hR₀
  have hdRW : Dominates R RW := Seeing.dominates_trans hd hdW
  obtain ⟨s, hs0, hs⟩ := principal_pull_factor_gluingIdeal_of_mem_gluedModel hW G ch hJst hRst (G.denominatorA ch)
    ((mem_factors_gluingIdeal_iff G ch _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  refine ⟨cartierQuotient_eq_span_pow_of_le hW ch.gluingExponent hRW hRl hdRW hj0 hs0 hj hs hIa, fun i h hh0 hh => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hva.2.2.1 R₀ (hOa.1 hR₀)
  obtain ⟨h₀, hh₀⟩ := ((hLaOn i).2.2.1 R₀ hR₀.1).1
  have hx0 : pullback W (G.closureIdealA ch i) R₀ = spanIn R₀ {j₀ ^ ch.closureExponent * h₀} := by
    rw [(hch.2.1 i).2 R₀ (hOa.1 hR₀)]
    refine FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow hj₀ ch.closureExponent) ?_
    rw [closeUp_apply_of_mem hSav (hLaOn i).1 hR₀.1]
    exact hh₀
  have hx : pullback W (G.closureIdealA ch i) R = spanIn R {j₀ ^ ch.closureExponent * h₀} := Seeing.pull_principal_of_dominates hW _ hRW hR₀l hRl hdW hd hx0
  have hjR : pullback W G.blowupIdealA R = spanIn R {j₀} := Seeing.pull_principal_of_dominates hW _ hRW hR₀l hRl hdW hd hj₀
  have hhR : pullback (G.pieceA ∩ G.pieceB) (G.listA.ideal i) R = spanIn R {h₀} := by
    rw [(ChartProperties.idealSheafAxioms k).pull_at hOv hR₀ hRl hd, hh₀]
    exact FrameOfVariety.spanIn_spanIn_of_le hd.1 _
  have key : spanIn R {j₀ ^ ch.closureExponent * h₀} = spanIn R {j ^ ch.closureExponent * h} := by
    rw [← FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow hjR ch.closureExponent) hhR, FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow hj ch.closureExponent) hh]
  exact cartierQuotient_eq_span_pow_of_le hW ch.gluingExponent hRW hRl hdRW (mul_ne_zero (pow_ne_zero _ hj0) hh0) hs0 (hx.trans key) hs (hID i)

theorem cartierQuotient_mixedIdealB_eq_span_pow {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) {R : Subalgebra k K} (hRst : R ∈ G.gluedModel ch)
    (hRO : R ∈ normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch)))
    (hIa : pullback W (G.mixedIdealB ch) R ⊆ pullback W (mulIdeal (powIdeal G.blowupIdealB ch.gluingExponent) (G.denominatorB ch)) R)
    (hID : ∀ i, pullback W (G.mixedMemberIdealB ch i) R ⊆ pullback W (mulIdeal (powIdeal (G.closureIdealB ch i) ch.gluingExponent) (G.denominatorB ch)) R)
    {j : K} (hj0 : j ≠ 0) (hj : pullback W G.blowupIdealB R = spanIn R {j}) :
    cartierQuotient W (G.mixedIdealB ch) (G.denominatorB ch) R = spanIn R {j ^ ch.gluingExponent} ∧
      ∀ i (h : K), h ≠ 0 → pullback (G.pieceA ∩ G.pieceB) (G.listB.ideal i) R = spanIn R {h} →
        cartierQuotient W (G.mixedMemberIdealB ch i) (G.denominatorB ch) R = spanIn R {(j ^ ch.closureExponent * h) ^ ch.gluingExponent} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hJst := ((admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch).2.2.2.2.1
  have hJb : IsFrameSupportedIdeal W β G.blowupIdealB := hG.2.1
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hJb.1
  have hSa := hG.2.2.1
  have hSb := hG.2.2.2.1
  have hLbOn := hG.2.2.2.2.2.1
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hOa : IsOpenSubspace (G.pieceA ∩ G.pieceB) (normalizedBlowup W G.blowupIdealB) := by
    have h := (ChartProperties.normalVarietyProperties k).inter hSb hSa
    rwa [Set.inter_comm] at h
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hRO
  have hOv : IsNormalVariety (G.pieceA ∩ G.pieceB) := (ChartProperties.normalVarietyProperties k).openVar K _ _ hvb.1 hOa ⟨R₀, hR₀⟩
  have hSav : IsNormalVariety G.pieceB := (ChartProperties.normalVarietyProperties k).openVar K _ _ hvb.1 hSb ⟨R₀, hR₀.2⟩
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hvst.1 hRst
  obtain ⟨RW, hRW, hdW⟩ := hvb.2.1.1 R₀ (hOa.1 hR₀)
  have hR₀l : IsLocalSubalgebra R₀ := Seeing.isLocalSubalgebra_of_mem_isVariety hOv hR₀
  have hdRW : Dominates R RW := Seeing.dominates_trans hd hdW
  obtain ⟨s, hs0, hs⟩ := principal_pull_factor_gluingIdeal_of_mem_gluedModel hW G ch hJst hRst (G.denominatorB ch)
    ((mem_factors_gluingIdeal_iff G ch _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  refine ⟨cartierQuotient_eq_span_pow_of_le hW ch.gluingExponent hRW hRl hdRW hj0 hs0 hj hs hIa, fun i h hh0 hh => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hvb.2.2.1 R₀ (hOa.1 hR₀)
  obtain ⟨h₀, hh₀⟩ := ((hLbOn i).2.2.1 R₀ hR₀.2).1
  have hx0 : pullback W (G.closureIdealB ch i) R₀ = spanIn R₀ {j₀ ^ ch.closureExponent * h₀} := by
    rw [(hch.2.2.1 i).2 R₀ (hOa.1 hR₀)]
    refine FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow hj₀ ch.closureExponent) ?_
    rw [closeUp_apply_of_mem hSav (hLbOn i).1 hR₀.2]
    exact hh₀
  have hx : pullback W (G.closureIdealB ch i) R = spanIn R {j₀ ^ ch.closureExponent * h₀} := Seeing.pull_principal_of_dominates hW _ hRW hR₀l hRl hdW hd hx0
  have hjR : pullback W G.blowupIdealB R = spanIn R {j₀} := Seeing.pull_principal_of_dominates hW _ hRW hR₀l hRl hdW hd hj₀
  have hhR : pullback (G.pieceA ∩ G.pieceB) (G.listB.ideal i) R = spanIn R {h₀} := by
    rw [(ChartProperties.idealSheafAxioms k).pull_at hOv hR₀ hRl hd, hh₀]
    exact FrameOfVariety.spanIn_spanIn_of_le hd.1 _
  have key : spanIn R {j₀ ^ ch.closureExponent * h₀} = spanIn R {j ^ ch.closureExponent * h} := by
    rw [← FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow hjR ch.closureExponent) hhR, FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow hj ch.closureExponent) hh]
  exact cartierQuotient_eq_span_pow_of_le hW ch.gluingExponent hRW hRl hdRW (mul_ne_zero (pow_ne_zero _ hj0) hh0) hs0 (hx.trans key) hs (hID i)

end gen

end

end Foliation.AllRanks.Global.JoinOfModels
