import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CubeExtraVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

namespace CubeExtraVariables

noncomputable def logRadius {υ : Type} [Fintype υ] (N : υ → ℕ) (c : υ → ℝ) (x : ValuationSpaceFamilies.VariableIndex) : ℝ :=
  if h : ∃ a, extraVariable N a = x then Real.log (c h.choose) else 0

theorem logRadius_extraVariable {υ : Type} [Fintype υ] (N : υ → ℕ) (c : υ → ℝ) (a : υ) :
    logRadius N c (extraVariable N a) = Real.log (c a) := by
  have h : ∃ b, extraVariable N b = extraVariable N a := ⟨a, rfl⟩
  simp only [logRadius, dif_pos h]
  rw [extraVariable_injective N h.choose_spec]

theorem eq_of_log_eq (x y : ℝ) (hx : 0 ≤ x) (hy0 : 0 < y) (hy1 : y < 1) (h : Real.log x = Real.log y) : x = y := by
  rcases hx.lt_or_eq with hx | hx
  · exact Real.log_injOn_pos (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy0) h
  · subst hx
    rw [Real.log_zero] at h
    exact absurd h.symm (Real.log_neg hy0 hy1).ne

theorem exp_neg_one_lt_and_lt_one_of_log_mem_Ioo (x : ℝ) (hx : 0 ≤ x) (h1 : -1 < Real.log x) (h2 : Real.log x < 0) :
    Real.exp (-1) < x ∧ x < 1 ∧ Real.exp (Real.log x) = x := by
  have hpos : 0 < x := by
    rcases hx.lt_or_eq with hx | hx
    · exact hx
    · subst hx
      rw [Real.log_zero] at h2
      exact absurd h2 (lt_irrefl 0)
  have he := Real.exp_log hpos
  refine ⟨?_, ?_, he⟩
  · rw [← he]
    exact Real.exp_lt_exp.2 h1
  · rw [← he]
    exact Real.exp_lt_one_iff.2 h2

end CubeExtraVariables

open Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeExtraVariables
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem localCubeRefinementOfDimLe_of_localConclusions (n : ℕ) (h1 : LocalConclusionOfMonomialPoint vk) (h2 : LocalConclusionOfNoMonomialPoint vk n) (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hFC : CubeTowers.FamilyLemmas vk)
    (hC : CubeTowers.LogTaylorCalculus vk) (hG : GaussPointsOfCubes vk) (hRho : RhoCharacterization vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hGaussPointSeparation : GlobalPrincipalization.GaussPointSeparation vk) :
    CubeTowers.LocalCubeRefinementOfDimLe vk n := by
  intro Y hn i w Ξ J₀ Q Bx hw hΞ hJ hQc hQn hQr hyp
  obtain ⟨η, hη⟩ := exists_isGauss_of_mem_tube hL hExistsUniqueGaussPoint _ w hw.1
  have E := gaussPoint_properties hL hFC hExistsUniqueGaussPoint hGaussPointSeparation _ w hw η hη
  have hin := gaussPointLocalData_cube hL hFL hFC hC hG hExistsUniqueGaussPoint hGaussPointSeparation Y i w Ξ J₀ Q hw hΞ hJ hQc hQn hQr hyp η hη
  have hout : GaussPointLocalConclusion (Y.A ∅) (Y.A (ValuationSpaceFamilies.cubeVariables i)) (Y.i (Finset.empty_subset _))
      (fun b : ↥(ValuationSpaceFamilies.cubeVariables i) => Y.μ b.1 b.2) η Ξ J₀
      ((fun q : ↥(ValuationSpaceFamilies.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q) := by
    by_cases hc : ∃ r ∈ (fun q : ↥(ValuationSpaceFamilies.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q, ∃ ζ,
        IsGaussExtension (Y.i (Finset.empty_subset _)) (fun b : ↥(ValuationSpaceFamilies.cubeVariables i) => Y.μ b.1 b.2) r η ζ ∧
          IsInvariantUnderUnitBalls (Y.A (ValuationSpaceFamilies.cubeVariables i)) Ξ ζ
    · exact h1 _ _ _ _ _ _ _ _ _ hin hc
    · exact h2 _ _ _ _ _ _ _ _ _ hn hin fun r hr ζ hζ hs => hc ⟨r, hr, ζ, hζ, hs⟩
  obtain ⟨υ, _, N, c, hNc, hsq⟩ := hout
  have hNpos : ∀ a, 0 < N a := fun a => (hNc a).1
  have sq := cubeSquare_cubeVariables_extraVariables Y i N hNpos
  obtain ⟨W, hW, hWp⟩ := hsq _ _ _ _ _ _ sq
  refine ⟨extraVariables N, logRadius N c, W, hW, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := exists_extraVariable_eq_of_mem N x hx
    have hc0 : 0 < c a := lt_trans (Real.exp_pos _) (hNc a).2.1
    have hbd : ValuationSpaceFamilies.variableBound (extraVariable N a) = (N a : ℝ) := by
      simp only [extraVariable, ValuationSpaceFamilies.variableBound]
      exact_mod_cast Nat.sub_add_cancel (hNc a).1
    refine ⟨rfl, ?_, ?_⟩
    · rw [hbd, logRadius_extraVariable]
      have := Real.log_lt_log (Real.exp_pos _) (hNc a).2.1
      rwa [Real.log_exp] at this
    · rw [logRadius_extraVariable]
      exact Real.log_neg hc0 (hNc a).2.2
  · intro z hz hzU hbox
    obtain ⟨w', hw'cls, hr⟩ := hz.2
    have hg' := E.2.2.2 w' hw'cls
    have hzt := hz.1.1
    obtain ⟨ζ, hζ⟩ := exists_isGauss_of_mem_tube hL hExistsUniqueGaussPoint _ z hzt
    have hrest : IsRestriction ((Y.i (Finset.subset_union_left (s₂ := extraVariables N))).comp
        (Y.i (Finset.empty_subset (ValuationSpaceFamilies.cubeVariables i)))) z w' := by
      rw [comp_eq_of_subset Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)]
      exact hr
    have hgext := (hG _ _ _ _ _ _ sq.B0).1 z hzt w' η ζ hrest hg' hζ
    have hzb : ∀ b : ↥(ValuationSpaceFamilies.cubeVariables i),
        Real.exp (-1) < z.v (Y.μ b.1 (Finset.mem_union_left (extraVariables N) b.2)) ∧
        z.v (Y.μ b.1 (Finset.mem_union_left (extraVariables N) b.2)) < 1 ∧
        Real.exp (Y.logCoordinate b.1 (Finset.mem_union_left (extraVariables N) b.2) z) =
          z.v (Y.μ b.1 (Finset.mem_union_left (extraVariables N) b.2)) := by
      rintro ⟨x, hx⟩
      obtain ⟨l, rfl⟩ := exists_eq_inl_of_mem_cube i x hx
      have hb := hbox l hx
      have hh := Bx.h l
      exact exp_neg_one_lt_and_lt_one_of_log_mem_Ioo _ (z.nonneg _) (lt_of_lt_of_le hh.1 hb.1) (lt_of_le_of_lt hb.2 hh.2.2)
    have hcz : ∀ a, z.v (Y.i (Finset.subset_union_right (s₁ := ValuationSpaceFamilies.cubeVariables i)) (Y.μ (extraVariable N a) (extraVariable_mem_extraVariables N a))) = c a := by
      intro a
      rw [Y.i_μ]
      have := hzU (extraVariable N a) (extraVariable_mem_extraVariables N a)
      rw [logRadius_extraVariable] at this
      exact eq_of_log_eq _ _ (z.nonneg _) (lt_trans (Real.exp_pos _) (hNc a).2.1) (hNc a).2.2 this
    have hrb : ∀ b : ↥(ValuationSpaceFamilies.cubeVariables i), Real.exp (-1) < z.v (Y.i (Finset.subset_union_left (s₂ := extraVariables N)) (Y.μ b.1 b.2)) ∧
        z.v (Y.i (Finset.subset_union_left (s₂ := extraVariables N)) (Y.μ b.1 b.2)) < 1 := by
      intro b
      rw [Y.i_μ]
      exact ⟨(hzb b).1, (hzb b).2.1⟩
    have hfun : (fun a => z.v (Sum.elim (fun b : ↥(ValuationSpaceFamilies.cubeVariables i) => Y.i (Finset.subset_union_left (s₂ := extraVariables N)) (Y.μ b.1 b.2))
        (fun a => Y.i (Finset.subset_union_right (s₁ := ValuationSpaceFamilies.cubeVariables i)) (Y.μ (extraVariable N a) (extraVariable_mem_extraVariables N a))) a)) =
        Sum.elim (fun b : ↥(ValuationSpaceFamilies.cubeVariables i) => z.v (Y.i (Finset.subset_union_left (s₂ := extraVariables N)) (Y.μ b.1 b.2))) c := by
      funext x
      rcases x with b | a
      · rfl
      · exact hcz a
    rw [hfun] at hgext
    obtain ⟨hGd, hPr, hRh⟩ := hWp _ hrb ζ hgext
    have hSt := (hFL.cube_properties _ _ _ _ _ _ sq.Bc).2.2.2.1 Ξ hΞ
    have hSJ := (hFL.cube_properties _ _ _ _ _ _ sq.B0).2.2.2.1 J₀ hJ
    have T := hRho.trans _ _ W _ z ζ hSt hW hSJ hzt hζ
    refine ⟨?_, fun hq => T.2 (hRh ⟨_, hq, ?_⟩)⟩
    · have := T.1 hGd hPr
      rwa [comp_eq_of_subset Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)] at this
    · funext b
      rw [Y.i_μ]
      exact (hzb b).2.2

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
