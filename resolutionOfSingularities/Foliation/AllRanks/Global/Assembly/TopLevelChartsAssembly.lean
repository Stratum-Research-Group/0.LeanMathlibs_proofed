import Mathlib
import Foliation.AllRanks.Global.Assembly.TrivialisedKummerModelStatements

open Foliation.Statement.CompleteModels Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem eq_of_locRhoConcl {k E : Type u} [Field k] [Field E] [Algebra k E] {K : IntermediateField k E}
    {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K} (ff : LocalGoodness.FrameData K F X π)
    (hξ : ff.ξ = ⊤) {W' V : Model k K} {La : LocalGoodness.DivisorList k K} (h : DimensionInduction.IsListedPieceOnModel K F X π ff W' V La) :
    V = W' := by
  obtain ⟨_, _, hOT, _, hY⟩ := h
  apply Set.Subset.antisymm
  · by_cases hB : ff.residualLocus.Nonempty
    · exact (hOT.1 hB).2.1.1
    · have hB' : ff.residualLocus = ∅ := Set.not_nonempty_iff_eq_empty.1 hB
      obtain ⟨hW, hV⟩ := hOT.2 hB'
      intro R hR
      rw [hW]
      exact ff.isOpenIn_adaptedNbhd.1 (hV.1 hR)
  · intro R hR
    exact hY R hR (hξ ▸ le_top)

theorem existsCompatibleTopKummerChartsOfRadical_of_steps (hS : FoliationSettingOfRadicalIdeal.{u}) (hF : ExistsNormalizedBlowupFrame.{u}) (hL : ExistsListedPieceInEverySetting.{u})
    (hM : NormalizedBlowupModelIsCompleteNormal.{u}) (hE : TrivializedKummerCoverExists.{u}) (hK : KummerChartsCompatibleOnList.{u}) : ExistsCompatibleTopKummerChartsOfRadical.{u} := by
  intro k E _ _ _ _ _ _ K hKE F sX AX π hT hrad
  have S := hS k E K hKE F sX AX π hT hrad
  obtain ⟨ff, _, hξ, hr, _⟩ := hF k E K F (spaceOfAffineCharts AX) π S
  obtain ⟨W', V, La, hC⟩ := hL k E K F (spaceOfAffineCharts AX) π S ff
  have hVW := eq_of_locRhoConcl ff hξ hC
  subst hVW
  obtain ⟨hMod, _, hOT, hLP, _⟩ := hC
  obtain ⟨s1, A1, hsp, hcomp, hnorm, hdom, hiso⟩ := hM k K sX AX π hT.2.1 hT.2.2.1 hT.2.2.2.2.1 V hMod
  obtain ⟨nc, A, f, h, hch, hcov⟩ := hE k E K F sX AX π S ff hξ hr V La hMod hOT hLP s1 A1 hsp
  obtain ⟨J, -, -, -, hinv⟩ := hMod
  refine ⟨s1, A1, hcomp, hnorm, hdom, hiso, fun R hR => hinv R (hsp ▸ hR), nc, A, f,
    fun c => LocalGoodness.frameKummerField ff La (h c), fun c => (hch c).2, fun c c' => ?_, fun R hR => hcov R (hsp ▸ hR)⟩
  exact hK k E K F (spaceOfAffineCharts AX) π S ff V La hLP.1 (A c) (h c) (A c') (h c') (hch c).1 (hch c').1

end Foliation.AllRanks.Global.Assembly
