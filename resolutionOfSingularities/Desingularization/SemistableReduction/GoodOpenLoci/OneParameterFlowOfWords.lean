import Desingularization.SemistableReduction.GoodOpenLoci.AdditiveCoverValueWord
import Desingularization.SemistableReduction.GoodOpenLoci.ConnectedWordSubgroup
import Desingularization.SemistableReduction.GoodOpenLoci.OneParameterFlowOfWordsDefs
import Desingularization.SemistableReduction.EquivariantFamilies.BalancedShapes
import Desingularization.HahnEmbedding.AdditiveCoverExistence
import Desingularization.HahnEmbedding.CoverGraphZeroLocus
open Set

namespace Desingularization.SemistableReduction.OneParameterFlows
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation Desingularization.SemistableReduction.OneParameterFlows.WordProducts
universe u w x

theorem existsOneParameterFlowOfWords_of_shape_of_cover (hW : ExistsBalancedCommutingShape.{u, u, w, x}) (hAdditiveCover : Desingularization.AbsorbingWords.ExistsAdditiveCover.{u, u, w}) (hComponentZeroLocus : Desingularization.AbsorbingWords.ComponentOfCoverGraphZeroLocus.{u, u, w}) :
    ExistsOneParameterFlowOfWords.{u, w, x} := by
  intro k κ 𝒜 Y Ξ I _ _ _ _ p _ _ _ _ _ _ N n S k₀ _ _ ι hιf hιs hinf hgrp hnil i₀ j₀ R X hext
  obtain ⟨M, sh, hbal, hP1, hP2⟩ := hW k κ 𝒜 Y Ξ I N n S hinf hgrp hnil i₀ j₀ R
  obtain ⟨u, h, E, hX⟩ := hext M sh hbal fun y α hα => ⟨(hP1 y α hα).1, (hP1 y α hα).2.1⟩
  have hxi : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y :=
    fun y α hα s => ((hP1 y α hα).1 s).2
  have hadd := fun y α hα => (hP1 y α hα).2.1
  have hne := fun y α hα => (hP1 y α hα).2.2.1
  have hcomm := fun y α hα => (hP1 y α hα).2.2.2.1
  have hgr := fun y α hα => (hP1 y α hα).2.2.2.2
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨e, α, he, hu, hF⟩ :=
    exists_isAdditiveCover_valueWord hAdditiveCover p k₀ ι hιf hιs hinf E hxi hadd hne hcomm y₀
  set c : Y → Fin e → Fin (M * N) → κ := fun w j i => (ι w (α j i) : κ) with hcdef
  have hcf : ∀ y y', S.xi y = S.xi y' → c y = c y' :=
    fun y y' hy => funext fun j => funext fun i => hιf y y' (α j i) hy
  have hcL : ∀ w j i, c w j i ∈ S.L (S.xi w) := fun w j i => (ι w (α j i)).2
  have hu' : ∀ j w, MvPolynomial.aeval (c w j) (u w) ≠ 0 := fun j w => hu w j
  have happ : ∀ (y₁ : Y) (s : Fin e → κ) (y : S.Fiber y₁),
      ((Desingularization.AbsorbingWords.valueWord (h y₁) (fun _ => 1) (c y₁) s).1 y).1 = wordProductAtPoint h e c s y.1 :=
    fun y₁ s y => valueWord_apply_eq_wordProductAtPoint E e c s (fun y hy => hcf y y₁ hy) (fun j => hu y₁ j) y
  refine ⟨M, sh, u, h, E, e, α, wordProductAtPoint h e c, hX, he, fun y₀ j => hu y₀ j,
    fun y₀ s y => (happ y₀ s y).symm, ?_, ?_, ?_, ?_⟩
  · intro s t y
    have hadd' : Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) (s + t) =
        Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s * Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) t := (hF y).add s t
    have h1 := happ y (s + t) (S.fiberBasePoint y)
    rw [hadd', Subgroup.coe_mul, Equiv.Perm.mul_apply, happ y s, happ y t] at h1
    exact h1.symm
  · intro y
    have hinfL : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (S.L (S.xi y)) κ).IsRkFinite univ :=
      fun hf => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (S.L_fin _)).1 hf)
    obtain ⟨β, hβ⟩ := Desingularization.AbsorbingWords.TwistedCharacterCombination.exists_isGenericTupleOver (L := S.L (S.xi y)) hinfL
      ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (S.L (S.xi y)) κ).isRkFinite_of_finite finite_empty) (M * N)
    have hβ' := (Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation.isGenericTupleOver_empty_iff _).1 hβ
    obtain ⟨t, ht⟩ := Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation.exists_family_ne_one E hne hβ'
    have hmem : h y β t ∈ range (fun s => Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s) := by
      rw [(hF y).onto]; exact Subgroup.subset_closure ⟨β, t, hβ, rfl⟩
    obtain ⟨s, hs⟩ := hmem
    have hs' : Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s = h y β t := hs
    refine ⟨s, fun e' => ht ?_⟩
    rw [← hs']
    apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
    apply Subtype.ext
    rw [happ y s]
    exact e'
  · intro i b s y hi hb
    exact wordProductAtPoint_move_comm p E hgr c hcf hu' (hF y) i s hi hb
  · intro i y b hb
    exact exists_connected_subgroup_wordProductAtPoint_move_comm p hComponentZeroLocus hinf E hxi hadd c hcL hcf hu' hF i hb
      (fun B fB hFieldSubset hbB => (hP2 i y b B hb fB hFieldSubset hbB).1)
      (fun B fB hFieldSubset hbB => (hP2 i y b B hb fB hFieldSubset hbB).2)

theorem existsOneParameterFlowOfWords : ExistsOneParameterFlowOfWords.{u, w, x} := existsOneParameterFlowOfWords_of_shape_of_cover existsBalancedCommutingShape Desingularization.AbsorbingWords.existsAdditiveCover Desingularization.AbsorbingWords.componentOfCoverGraphZeroLocus

end Desingularization.SemistableReduction.OneParameterFlows
