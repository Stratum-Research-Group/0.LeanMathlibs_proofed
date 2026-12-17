import Foliation.AllRanks.Global.ListedStructures.ListResolutionProperties
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceRestriction
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceBasics

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section Main
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem upperRegion_isOpenIn (hD1 : UpperRegionListed K F X π) (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (G : FirstGluingStage ff) :
    IsNormalVariety (normalizedBlowup ff.model G.ideal₁) ∧ IsOpenSubspace G.upperRegion (normalizedBlowup ff.model G.ideal₁) := by
  obtain ⟨-, hW₁, -, hV₁W, -⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS G
  have hY₁V₁ : IsOpenSubspace G.upperRegion G.V₁ := (hD1 hS ff G).1
  exact ⟨hW₁, fun R hR => hV₁W.1 (hY₁V₁.1 hR), hY₁V₁.2⟩

theorem middlePreimage_isOpenIn_tauBlowup (RC : IdealResolutionRel K F X π) (hD1 : UpperRegionListed K F X π) (hL3 : TauBlowupCompatible K F X π RC)
    (hL4 : TauDataAdmissible K F X π RC) (hS : FoliationSetting K F X π) (ff : FrameData K F X π) (S : BlowupChoice RC ff) :
    IsOpenSubspace S.second.middlePreimage S.tauBlowup ∧ S.second.middlePreimage = normalizedBlowup (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) S.tauIdeal := by
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hW₁, hY₁o⟩ := upperRegion_isOpenIn K F X π hD1 hS S.second.first
  obtain ⟨-, hiii, -, -, -⟩ := hL3 hS ff S
  obtain ⟨hUo, hpre, -, -⟩ := hiii
  have hI : IsCoherentIdeal S.second.first.upperRegion S.tauIdeal := (hL4 hS ff S).2.1
  rcases S.second.first.upperRegion.eq_empty_or_nonempty with hE | hNe
  · have e1 : S.second.middlePreimage = ∅ := by
      rw [← hpre]
      ext R
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hR, -⟩
      obtain ⟨R₀, hR₀, -⟩ := exists_dominates_of_mem_nbl (V := S.second.first.upperRegion) (c := S.tauIdeal) hR
      rw [hE] at hR₀; exact hR₀
    have e2 : normalizedBlowup (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) S.tauIdeal = ∅ := by
      ext R
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hR
      obtain ⟨R₀, hR₀, -⟩ := exists_dominates_of_mem_nbl hR
      have := hR₀.1
      rw [hE] at this; exact this
    rw [e1, e2]
    exact ⟨⟨Set.empty_subset _, fun R hR => absurd hR (Set.notMem_empty _)⟩, rfl⟩
  · have hY1v : IsNormalVariety S.second.first.upperRegion := isVarietyOfIsOpen k _ _ _ hW₁ hY₁o hNe
    have hres := (ChartProperties.normalizedBlowupChartDescription k).res hY1v hI hUo
    have heq : S.second.middlePreimage = normalizedBlowup (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) S.tauIdeal := by
      rw [← hpre, hres.1]; rfl
    refine ⟨?_, heq⟩
    rw [heq]; exact hres.2

theorem tauList_middle_isListedPiece (RC : IdealResolutionRel K F X π) (hL2a : ListedPieceOfListLE K F X π) (hD1 : UpperRegionListed K F X π)
    (hL3 : TauBlowupCompatible K F X π RC) (hL4 : TauDataAdmissible K F X π RC) (hL11 : SecondStagePiecesListed K F X π RC)
    (hS : FoliationSetting K F X π) (ff : FrameData K F X π) (S : BlowupChoice RC ff) : IsListedPiece ff S.second.middlePreimage S.tauList := by
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hLP : IsListedPiece ff S.second.middlePreimage S.second.upperPreimageList := (hL11 hS ff S.second).2.2.2.2.2.2.2.2.1
  have hList : IsFrameList ff S.second.middlePreimage S.tauList :=
    isFrameList_mono ff (hL4 hS ff S).2.2.2.2.2.1 (middlePreimage_isOpenIn_tauBlowup K F X π RC hD1 hL3 hL4 hS ff S).1
  have hiii4 := (hL3 hS ff S).2.1.2.2.2
  refine hL2a hS ff _ _ _ hLP hList ?_
  intro a
  refine ⟨Fin.natAdd S.second.first.list₁.length a, ?_, ?_⟩
  · intro R hR
    have h1 : S.tauList.divisor (Fin.natAdd S.second.first.list₁.length a) = tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine a := Fin.append_right _ _ _
    rw [h1]; exact hiii4 a R hR
  · have h1 : S.tauList.order (Fin.natAdd S.second.first.list₁.length a) = S.second.upperPreimageList.order a := Fin.append_right _ _ _
    rw [h1]

end Main

end Foliation.AllRanks.Global.ListedStructures
