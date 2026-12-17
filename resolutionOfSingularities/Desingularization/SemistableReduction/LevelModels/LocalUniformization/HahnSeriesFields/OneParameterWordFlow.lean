import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ThetaCharacterEquations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FlipBalancedShapes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveCover
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveEquationsOfTwoCovers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BalancedWordSpecialization
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
universe u w x

theorem existsOneParameterWordFlow_of_existsBalancedGroupWord (hW : ExistsBalancedGroupWord.{u, u, w, x}) (hExistsAdditiveCover : ExistsAdditiveCover.{u, u, w}) (hExistsAddEqOfTwoCovers : ExistsAdditiveEquationsOfTwoCovers.{u, u, w}) :
    ExistsOneParameterWordFlow.{u, w, x} := by
  intro k κ 𝒜 Y Ξ I _ _ _ _ _ p _ _ _ _ _ _ N n S hinf hgrp hnil i₀ j₀ R X hext
  obtain ⟨M, sh, hbal, hP1, hP2⟩ := hW k κ 𝒜 Y Ξ I N n S hinf hgrp hnil i₀ j₀ R
  obtain ⟨u, h, E, hX⟩ := hext M sh hbal fun y α hα => ⟨(hP1 y α hα).1, (hP1 y α hα).2.1⟩
  have hxi : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y :=
    fun y α hα s => ((hP1 y α hα).1 s).2
  have hadd := fun y α hα => (hP1 y α hα).2.1
  have hne := fun y α hα => (hP1 y α hα).2.2.1
  have hcomm := fun y α hα => (hP1 y α hα).2.2.2.1
  have hgr := fun y α hα => (hP1 y α hα).2.2.2.2
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨e, α, he, hu, hF⟩ := exists_isAdditiveCover_wordEval hExistsAdditiveCover p hinf E hxi hadd hne hcomm y₀
  set αc : Fin e → Fin (M * N) → κ := fun j i => algebraMap k κ (α j i) with hαc
  have hc : ∀ j i (g : 𝒜), S.res g (αc j i) = αc j i := fun j i g => AlgEquiv.commutes _ _
  have hu' : ∀ j w, MvPolynomial.aeval (αc j) (u w) ≠ 0 := fun j w => hu w j
  refine ⟨M, sh, u, h, E, e, α, wordProduct h e αc, hX, he, fun y₀ j => hu y₀ j,
    fun y₀ s y => (wordEval_apply_eq_wordProduct E e αc s (fun j => hu y₀ j) y).symm, ?_, ?_, ?_, ?_⟩
  · intro s t y
    have hadd' : wordEval (h y) (fun _ => 1) αc (s + t) =
        wordEval (h y) (fun _ => 1) αc s * wordEval (h y) (fun _ => 1) αc t := (hF y).add s t
    have h1 := wordEval_apply_eq_wordProduct E e αc (s + t) (fun j => hu y j) (S.basePoint y)
    rw [hadd', Subgroup.coe_mul, Equiv.Perm.mul_apply, wordEval_apply_eq_wordProduct E e αc s (fun j => hu y j),
      wordEval_apply_eq_wordProduct E e αc t (fun j => hu y j)] at h1
    exact h1.symm
  · intro y
    have hinfL : ¬ (algebraicMatroid (S.L (S.xi y)) κ).IsRkFinite univ :=
      fun hf => hinf ((isRkFinite_intermediateField_iff (S.L_fin _)).1 hf)
    obtain ⟨β, hβ⟩ := TwistedCombination.exists_isAlgebraicallyGenericOver (L := S.L (S.xi y)) hinfL
      ((algebraicMatroid (S.L (S.xi y)) κ).isRkFinite_of_finite finite_empty) (M * N)
    have hβ' := (isAlgebraicallyGenericOver_empty_iff _).1 hβ
    obtain ⟨t, ht⟩ := exists_apply_ne_one E hne hβ'
    have hmem : h y β t ∈ range (fun s => wordEval (h y) (fun _ => 1) αc s) := by
      rw [(hF y).onto]; exact Subgroup.subset_closure ⟨β, t, hβ, rfl⟩
    obtain ⟨s, hs⟩ := hmem
    have hs' : wordEval (h y) (fun _ => 1) αc s = h y β t := hs
    refine ⟨s, fun e' => ht ?_⟩
    rw [← hs']
    apply MoveSystem.finiteRankSupportSubgroup.ext_basePoint S
    apply Subtype.ext
    rw [wordEval_apply_eq_wordProduct E e αc s (fun j => hu y j)]
    exact e'
  · intro i b s y hi hb
    exact wordProduct_move_comm_of_isAdditiveCover p E hgr αc hu' (hF y) i s hi hb
  · intro i y b hb
    exact exists_additiveEquations_commuting_with_move hExistsAddEqOfTwoCovers p hinf E hxi hadd αc hc hu' hF i hb
      (fun B fB hSubfieldSubset hbB => (hP2 i y b B hb fB hSubfieldSubset hbB).1)
      (fun B fB hSubfieldSubset hbB => (hP2 i y b B hb fB hSubfieldSubset hbB).2)

theorem existsOneParameterWordFlow : ExistsOneParameterWordFlow.{u, w, x} := existsOneParameterWordFlow_of_existsBalancedGroupWord existsBalancedGroupWord existsAdditiveCover existsAdditiveEquationsOfTwoCovers

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
