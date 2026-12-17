import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PresentationWordLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MonomialsPullback
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem rankConditionTransportsToCube_of_cubeWordsExtend (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hCh : ChainProperties vk) (hT : TorusPresentationProperties vk) (hWC : CubeWordsExtend vk)
    (hRM : RankConditionMap vk) (hRA : RankConditionAddVariables vk) : BallCodimRankConditions.RankConditionTransportsToCube vk := by
  intro A B i T N s V C c J' m hset y hy z hz hdz hcod
  obtain ⟨hlocy, R, hR, hyR⟩ := isLocalSubalgebra_of_mem_normalizedBlowup hB (hset.op.1 hy)
  obtain ⟨hlocz, z₀, hz₀, hzz₀⟩ := isLocalSubalgebra_of_mem_normalizedBlowup hB (hset.loc.op.1 hz)
  obtain ⟨R₁, hR₁, hd₁, -, hvz, hpow⟩ := CubeMonomials.exists_dominated_point_of_isCube hB hset.cube hz₀
  have hzR := dominates_map_of_dominates i hdz hyR
  have hRR := CubeMonomials.eq_of_dominates_map hV i hlocz hR hR₁ hzR (CubeMonomials.dominates_trans hzz₀ hd₁)
  subst hRR
  obtain ⟨l, hl, ρ, n, u, n', u', htr, hw, hrank⟩ := hcod
  have hlR := isPresentationWordAt_of_dominates hCh hR hlocy hyR hl
  obtain ⟨l', hl', e, e', he, he', hdisj, hτ, hτv⟩ :=
    hWC A B i Unit (fun _ => T) (fun _ => N) hset.cube z₀ hz₀ R₁ hR hd₁ l hlR
  have hlz : c.IsPresentationWordAt z l' := by
    apply isPresentationWordAt_localization hT hset.loc hz
    obtain ⟨l'', h1, h2⟩ := hl'
    exact ⟨l'', h1, h2.imp (fun _ _ hp => presentationsAt_mono _ hzz₀ hp)⟩
  have hT0 : T ≠ 0 := hset.cube.indep.ne_zero ()
  have hTm : T ∈ monomials (pullback C.X C.π) z :=
    mem_monomials_pullback_localization hset.loc (CubeMonomials.variable_mem_monomials_of_isCube hV hset.cube hR hzR hlocz () (hzz₀.1 (hvz ()))
      (fun g hg => hzz₀.1 (hpow () g hg)))
  have hr1 := hRM i y z hdz hlocz _ _ hrank
  have hr2 := hRA z e (e' ∘ (Fintype.equivFin Unit).symm) he
    (he'.comp (Fintype.equivFin Unit).symm.injective)
    (fun x a => hdisj x _) hlocz _ _ hr1
  refine ⟨hTm, l', hlz, ρ + Fintype.card Unit, Fin.append (fun j => i (n j)) (fun _ => T),
    Fin.append (fun j => i (u j)) (fun _ => 1), Fin.append (fun j => i (n' j)) (fun _ => 1),
    Fin.append (fun j => i (u' j)) (fun _ => 1), ?_, ?_, ?_, ?_⟩
  · calc Algebra.trdeg k B.K ≤ Algebra.trdeg k A.K + Fintype.card Unit :=
          CubeMonomials.trdeg_le_trdeg_add_card_of_adjoin_eq_top i (fun _ : Unit => T) hset.cube.gen
      _ ≤ ((ρ + (m + 1) : ℕ) : Cardinal) + Fintype.card Unit := by gcongr
      _ = ((ρ + Fintype.card Unit + (m + 1) : ℕ) : Cardinal) := by push_cast; ring
  · intro j
    refine Fin.addCases (fun j => ?_) (fun a => ?_) j
    · simp only [Fin.append_left]
      obtain ⟨hn, hn', hu, hu', hU, hU'⟩ := hw j
      refine ⟨mem_monomials_pullback_localization hset.loc (map_mem_monomials_pullback hV hset.cube hR hyR hdz hlocz hn),
        mem_monomials_pullback_localization hset.loc (map_mem_monomials_pullback hV hset.cube hR hyR hdz hlocz hn'), hdz.1 ⟨_, hu, rfl⟩,
        hdz.1 ⟨_, hu', rfl⟩, ?_, ?_⟩
      · rw [hτ]; exact CubeMonomials.hasUnitCoeff_rename_map i he y z hdz.1 _ hU
      · rw [hτ]; exact CubeMonomials.hasUnitCoeff_rename_map i he y z hdz.1 _ hU'
    · simp only [Fin.append_right]
      refine ⟨hTm, one_mem_monomials_pullback hV C z, z.one_mem, z.one_mem, ?_, ?_⟩
      · rw [CubeMonomials.expansion_expansionOfList_one]; exact CubeMonomials.hasUnitCoeff_one z
      · rw [CubeMonomials.expansion_expansionOfList_one]; exact CubeMonomials.hasUnitCoeff_one z
  · convert hr2 using 1
    · funext j
      refine Fin.addCases (fun j => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        exact CubeMonomials.C_inv_mul_apply_mul_eq_rename_map i e _ _ hτ (n j) (u j)
      · simp only [Fin.append_right, Function.comp_apply]
        exact CubeMonomials.C_inv_mul_apply_mul_one_eq_one_add_X _ _ _ hT0 (hτv _)
    · funext j
      refine Fin.addCases (fun j => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        exact CubeMonomials.C_inv_mul_apply_mul_eq_rename_map i e _ _ hτ (n' j) (u' j)
      · simp only [Fin.append_right]
        rw [mul_one, CubeMonomials.expansion_expansionOfList_one, inv_one, map_one, one_mul]
  · intro j
    refine Fin.addCases (fun j => ?_) (fun a => ?_) j
    · simp only [Fin.append_left]
      obtain ⟨hn, hn', hu, hu', -, -⟩ := hw j
      exact ⟨Or.inl ⟨n j, hn, u j, hu, rfl, rfl⟩, Or.inl ⟨n' j, hn', u' j, hu', rfl, rfl⟩⟩
    · simp only [Fin.append_right]
      exact ⟨Or.inr ⟨rfl, rfl⟩,
        Or.inl ⟨1, one_mem_monomials_pullback hV A.F y, 1, y.one_mem, (map_one i).symm, (map_one i).symm⟩⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
