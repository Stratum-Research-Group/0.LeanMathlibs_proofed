import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.ExtraVariables
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

namespace CubeExtraVariables
variable {k : Type u} [Field k]

noncomputable def logRadius {υ : Type} [Fintype υ] (N : υ → ℕ) (c : υ → ℝ) (x : CubeVariables.Variable) : ℝ :=
  if h : ∃ a, extraVar N a = x then Real.log (c h.choose) else 0

theorem logRadius_extraVar {υ : Type} [Fintype υ] (N : υ → ℕ) (c : υ → ℝ) (a : υ) :
    logRadius N c (extraVar N a) = Real.log (c a) := by
  have h : ∃ b, extraVar N b = extraVar N a := ⟨a, rfl⟩
  simp only [logRadius, dif_pos h]
  rw [extraVar_injective N h.choose_spec]

theorem eq_of_log_eq_of_lt_one (x y : ℝ) (hx : 0 ≤ x) (hy0 : 0 < y) (hy1 : y < 1) (h : Real.log x = Real.log y) : x = y := by
  rcases hx.lt_or_eq with hx | hx
  · exact Real.log_injOn_pos (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy0) h
  · subst hx
    rw [Real.log_zero] at h
    exact absurd h.symm (Real.log_neg hy0 hy1).ne

theorem exp_neg_one_lt_and_lt_one_of_log_lt_zero (x : ℝ) (hx : 0 ≤ x) (h1 : -1 < Real.log x) (h2 : Real.log x < 0) :
    Real.exp (-1) < x ∧ x < 1 ∧ Real.exp (Real.log x) = x := by
  have hpos : 0 < x := by
    rcases hx.lt_or_eq with hx | hx
    · exact hx
    · subst hx; rw [Real.log_zero] at h2; exact absurd h2 (lt_irrefl 0)
  have he := Real.exp_log hpos
  refine ⟨?_, ?_, he⟩
  · rw [← he]; exact Real.exp_lt_exp.2 h1
  · rw [← he]; exact Real.exp_lt_one_iff.2 h2

end CubeExtraVariables

open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasLocalCubeCoveringOfDimLE_of_localConclusionMonomial (n : ℕ) (h1 : LocalConclusionMonomial k) (h2 : LocalConclusionNonMonomial k n) (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hFC : BallAppending.FamilyHypotheses k)
    (hC : BallAppending.OrderCalculus k) (hG : GaussPointsOfCubes k) (hRho : RhoCriteria k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hGaussPointSeparation : GlobalPresentations.GaussPointSeparation k) :
    BallAppending.HasLocalCubeCoveringOfDimLE k n := by
  intro Y hn hA i w Ξ J₀ Q Bx hw hΞ hJ hQc hQn hQr hyp
  obtain ⟨η, hη⟩ := exists_isGaussPoint hL hGaussPointExistsUnique _ w hw.1
  have E := isGaussPoint_mem_normalizedTube_and_levelSet hL hFC hGaussPointExistsUnique hGaussPointSeparation _ w hw η hη
  have hin := localHypotheses_of_isDominatedAt_near hL hFL hFC hC hG hGaussPointExistsUnique hGaussPointSeparation Y i w Ξ J₀ Q hw hΞ hJ hQc hQn hQr hyp η hη hA
  have hout : LocalConclusion (Y.A ∅) (Y.A (CubeVariables.cubeVariables i)) (Y.i (Finset.empty_subset _))
      (fun b : ↥(CubeVariables.cubeVariables i) => Y.μ b.1 b.2) η Ξ J₀
      ((fun q : ↥(CubeVariables.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q) := by
    by_cases hc : ∃ r ∈ (fun q : ↥(CubeVariables.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q, ∃ ζ,
        IsGaussExtension (Y.i (Finset.empty_subset _)) (fun b : ↥(CubeVariables.cubeVariables i) => Y.μ b.1 b.2) r η ζ ∧
          IsInvariantUnderUnitBall (Y.A (CubeVariables.cubeVariables i)) Ξ ζ
    · exact h1 _ _ _ _ _ _ _ _ _ hin hc
    · exact h2 _ _ _ _ _ _ _ _ _ hn hin fun r hr ζ hζ hs => hc ⟨r, hr, ζ, hζ, hs⟩
  obtain ⟨υ, _, N, c, hNc, hsq⟩ := hout
  have hNpos : ∀ a, 0 < N a := fun a => (hNc a).1
  have sq := cubeSquare_cubeVariables_extraVars Y i N hNpos
  obtain ⟨W, hW, hWp⟩ := hsq _ _ _ _ _ _ sq
  refine ⟨extraVars N, logRadius N c, W, hW, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := exists_extraVar_eq_of_mem_extraVars N x hx
    have hc0 : 0 < c a := lt_trans (Real.exp_pos _) (hNc a).2.1
    have hbd : CubeVariables.logBound (extraVar N a) = (N a : ℝ) := by
      simp only [extraVar, CubeVariables.logBound]
      exact_mod_cast Nat.sub_add_cancel (hNc a).1
    refine ⟨rfl, ?_, ?_⟩
    · rw [hbd, logRadius_extraVar]
      have := Real.log_lt_log (Real.exp_pos _) (hNc a).2.1
      rwa [Real.log_exp] at this
    · rw [logRadius_extraVar]
      exact Real.log_neg hc0 (hNc a).2.2
  · intro z hz hzU hbox
    obtain ⟨w', hw'cls, hr⟩ := hz.2
    have hg' := E.2.2.2 w' hw'cls
    have hzt := hz.1.1
    obtain ⟨ζ, hζ⟩ := exists_isGaussPoint hL hGaussPointExistsUnique _ z hzt
    have hrest : IsRestriction ((Y.i (Finset.subset_union_left (s₂ := extraVars N))).comp
        (Y.i (Finset.empty_subset (CubeVariables.cubeVariables i)))) z w' := by
      rw [inclusion_comp_inclusion Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)]
      exact hr
    have hgext := (hG _ _ _ _ _ _ sq.B0).1 z hzt w' η ζ hrest hg' hζ
    have hzb : ∀ b : ↥(CubeVariables.cubeVariables i),
        Real.exp (-1) < z.v (Y.μ b.1 (Finset.mem_union_left (extraVars N) b.2)) ∧
        z.v (Y.μ b.1 (Finset.mem_union_left (extraVars N) b.2)) < 1 ∧
        Real.exp (Y.logCoord b.1 (Finset.mem_union_left (extraVars N) b.2) z) =
          z.v (Y.μ b.1 (Finset.mem_union_left (extraVars N) b.2)) := by
      rintro ⟨x, hx⟩
      obtain ⟨l, rfl⟩ := exists_eq_inl_of_mem_cubeVariables i x hx
      have hb := hbox l hx
      have hh := Bx.h l
      exact exp_neg_one_lt_and_lt_one_of_log_lt_zero _ (z.nonneg _) (lt_of_lt_of_le hh.1 hb.1) (lt_of_le_of_lt hb.2 hh.2.2)
    have hcz : ∀ a, z.v (Y.i (Finset.subset_union_right (s₁ := CubeVariables.cubeVariables i)) (Y.μ (extraVar N a) (extraVar_mem_extraVars N a))) = c a := by
      intro a
      rw [Y.i_μ]
      have := hzU (extraVar N a) (extraVar_mem_extraVars N a)
      rw [logRadius_extraVar] at this
      exact eq_of_log_eq_of_lt_one _ _ (z.nonneg _) (lt_trans (Real.exp_pos _) (hNc a).2.1) (hNc a).2.2 this
    have hrb : ∀ b : ↥(CubeVariables.cubeVariables i), Real.exp (-1) < z.v (Y.i (Finset.subset_union_left (s₂ := extraVars N)) (Y.μ b.1 b.2)) ∧
        z.v (Y.i (Finset.subset_union_left (s₂ := extraVars N)) (Y.μ b.1 b.2)) < 1 := by
      intro b
      rw [Y.i_μ]
      exact ⟨(hzb b).1, (hzb b).2.1⟩
    have hfun : (fun a => z.v (Sum.elim (fun b : ↥(CubeVariables.cubeVariables i) => Y.i (Finset.subset_union_left (s₂ := extraVars N)) (Y.μ b.1 b.2))
        (fun a => Y.i (Finset.subset_union_right (s₁ := CubeVariables.cubeVariables i)) (Y.μ (extraVar N a) (extraVar_mem_extraVars N a))) a)) =
        Sum.elim (fun b : ↥(CubeVariables.cubeVariables i) => z.v (Y.i (Finset.subset_union_left (s₂ := extraVars N)) (Y.μ b.1 b.2))) c := by
      funext x
      rcases x with b | a
      · rfl
      · exact hcz a
    rw [hfun] at hgext
    obtain ⟨hGd, hPr, hRh⟩ := hWp _ hrb ζ hgext
    have hSt := (hFL.cubeProperties _ _ _ _ _ _ sq.Bc).2.2.2.1 Ξ hΞ
    have hSJ := (hFL.cubeProperties _ _ _ _ _ _ sq.B0).2.2.2.1 J₀ hJ
    have T := hRho.trans _ _ W _ z ζ hSt hW hSJ hzt hζ
    refine ⟨?_, fun hq => T.2 (hRh ⟨_, hq, ?_⟩)⟩
    · have := T.1 hGd hPr
      rwa [inclusion_comp_inclusion Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)] at this
    · funext b
      rw [Y.i_μ]
      exact (hzb b).2.2

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
