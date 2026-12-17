import Foliation.AllRanks.Global.ListedStructures.ListedStructureUnionAssembly

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

theorem centre_mem_posPart {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {W : Model k K}
    {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {W' V : Model k K}
    (hW' : IsFrameBlowupModel W β W') (hV : IsOpenSubspace V W') {p p' : IdealQuotientPresentation k K} (hs : SeesPresentationStrongly W β V p p') {w : AnalyticFrameLocus W β}
    {R : Subalgebra k K} (hR : R ∈ V) (hc : w.pt.HasCenter R) (h0 : 0 ≤ p.toFun W β w) : R ∈ effectiveLocus W p V := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have ht := (strongSeeingSplits k K W β hW hβ W' V hW' hV p p' hs).2.2
  have hw : w ∈ tube W β (effectiveLocus W p V) := by rw [ht]; exact ⟨⟨R, hR, hc⟩, h0⟩
  obtain ⟨R₃, hR₃, hc₃⟩ := hw
  obtain ⟨J, hJ, rfl⟩ := hW'
  have hv : IsNormalVariety (normalizedBlowup W J) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).1
  have : R₃ = R := centre_unique_of_isNormalVariety hv (hV.1 hR₃.1) (hV.1 hR) hc₃ hc
  exact this ▸ hR₃

section Main
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem stagesCoincideOnSlabs_of_secondStagePiecesListed_finalStagePiecesListed (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u})
    (hL9 : OffBBookkeeping K F X π) (hL11 : SecondStagePiecesListed K F X π RC) (hL13 : FinalStagePiecesListed K F X π RC RL) :
    StagesCoincideOnSlabs K F X π RC RL := by
  intro hS ff G₄
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβI : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  have hB : ff.residualLocus.Nonempty := G₄.first.listedStructure₀.2.1.1
  have L11 := hL11 hS ff G₄.second
  have L13 := hL13 hS ff G₄
  have L9 := hL9 hS ff G₄.first
  have q6 : (6 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have q7 : (7 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]

  have htA1 : tube ff.model ff.β G₄.lowerPiece = tube ff.model ff.β G₄.second.first.enlargedV₀ := L11.1.2.2.2
  have tχ : ∀ w, 0 ≤ G₄.first.χ w → w ∈ tube ff.model ff.β G₄.lowerPiece := by
    intro w hw
    have h' : w ∈ tube ff.model ff.β G₄.first.chiNonneg₀ := by rw [L9.2.2.2.2.1]; exact hw
    obtain ⟨R, hR, hc⟩ := h'
    rw [htA1]
    exact ⟨R, Or.inl hR, hc⟩
  have htA3 : tube ff.model ff.β G₄.middlePiece = slab G₄.first.χ G₄.first.ψ 5 8 := L13.2.2.2.1
  have htA4 : tube ff.model ff.β G₄.upperPiece = {w | 0 ≤ G₄.first.χ w ∧ 5 ≤ G₄.first.ψ w} ∪
      (tube ff.model ff.β G₄.first.V₁ ∩ {w | 9 ≤ G₄.first.ψ w}) := L13.1.2.2.1

  have hV₀W : G₄.first.V₀ ⊆ normalizedBlowup ff.model G₄.first.ideal₀ := ((G₄.first.listedStructure₀.2.1.2.2.1).1 hB).2.1.1
  obtain ⟨c₀, -, -, hSig0⟩ := L11.1.2.2.1
  have dY : ∀ R ∈ G₄.second.middlePreimage, ∃ R₀ ∈ G₄.first.V₀, Dominates R R₀ := by
    intro R hR
    have hR' : R ∈ normalizedBlowup G₄.second.first.enlargedV₀ c₀ := hSig0 ▸ hR.1.1.1
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_of_mem_nbl hR'
    refine ⟨R₀, ?_, hd⟩
    rcases hR₀ with h | h
    · exact h.1
    · exact h.1
  have lY := isLocalSubalgebra_of_isListedPiece hB L11.2.2.2.2.2.2.2.2.1
  obtain ⟨JY, hJY, hYo⟩ := exists_isFrameSupportedIdeal_isOpenIn_nbl_of_isListedPiece hB L11.2.2.2.2.2.2.2.2.1
  have sY : ∀ q ∈ thresholdLevels, SeesPresentationStrongly ff.model ff.β G₄.second.middlePreimage (G₄.first.pψ q) (G₄.first.pψm q) := fun q hq =>
    seesPresentationStrongly_of_dominates hW G₄.first.listedStructure₀.1.1 hV₀W lY dY (G₄.first.seeψ₀ q hq)

  obtain ⟨Ja, hJa, hA1o⟩ := exists_isFrameSupportedIdeal_isOpenIn_nbl_of_isListedPiece hB L11.1.1
  obtain ⟨Jc, hJc, hA4o⟩ := exists_isFrameSupportedIdeal_isOpenIn_nbl_of_isListedPiece hB L13.1.1
  have vA1 : IsNormalVariety (normalizedBlowup ff.model Ja) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJa.1).1
  have vA4 : IsNormalVariety (normalizedBlowup ff.model Jc) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJc.1).1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro w hw
    exact ⟨tχ w hw.1, by rw [htA3]; exact ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩⟩
  · intro w hw R hR R' hR' c c'
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_of_mem_nbl hR'
    have c₀' : w.pt.HasCenter R₀ := Seeing.centre_of_dominates c' hd
    have l0 := strongSeeingNeg k K ff.model ff.β hW hβI _ _ ⟨JY, hJY, rfl⟩ hYo (G₄.first.pψ 6) (G₄.first.pψm 6)
      (G₄.first.ψ_N 6 q6) (sY 6 q6)
    have hpos : R₀ ∈ effectiveLocus ff.model (G₄.first.pψ 6).neg G₄.second.middlePreimage := by
      refine centre_mem_posPart hW hβI ⟨JY, hJY, rfl⟩ hYo l0.2 hR₀ c₀' ?_
      have e1 := congrFun l0.1 w
      have e2 := congrFun (G₄.first.ψ_fn 6 q6) w
      rw [e1, e2]
      have := hw.2.2
      push_cast
      linarith
    have hR'p : R' ∈ preimageModel G₄.middlePiece (effectiveLocus ff.model (G₄.first.pψ 6).neg G₄.second.middlePreimage) := ⟨hR', R₀, hpos, hd⟩
    rw [L13.2.2.2.2.1] at hR'p
    have hR'A1 : R' ∈ G₄.lowerPiece := hR'p.1.1.1.1
    exact centre_unique_of_isNormalVariety vA1 (hA1o.1 hR) (hA1o.1 hR'A1) c c'
  · intro w hw
    refine ⟨by rw [htA3]; exact ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩, ?_⟩
    rw [htA4]; exact Or.inl ⟨hw.1, by linarith [hw.2.1]⟩
  · intro w hw R hR R' hR' c c'
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_of_mem_nbl hR
    have c₀' : w.pt.HasCenter R₀ := Seeing.centre_of_dominates c hd
    have hpos : R₀ ∈ effectiveLocus ff.model (G₄.first.pψ 7) G₄.second.middlePreimage := by
      refine centre_mem_posPart hW hβI ⟨JY, hJY, rfl⟩ hYo (sY 7 q7) hR₀ c₀' ?_
      rw [G₄.first.ψ_fn 7 q7]
      have := hw.2.1
      push_cast
      linarith
    have hRp : R ∈ preimageModel G₄.middlePiece (effectiveLocus ff.model (G₄.first.pψ 7) G₄.second.middlePreimage) := ⟨hR, R₀, hpos, hd⟩
    rw [L13.2.2.2.2.2] at hRp
    have hRA4 : R ∈ G₄.upperPiece := Or.inl hRp.1.1
    exact centre_unique_of_isNormalVariety vA4 (hA4o.1 hRA4) (hA4o.1 hR') c c'

end Main

end Foliation.AllRanks.Global.ListedStructures
