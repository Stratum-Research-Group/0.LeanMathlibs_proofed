import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.CubeAdjoinedVariables
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

namespace AdjoinedVariables

noncomputable def logRadiusOfAdjoinedVar {υ : Type} [Fintype υ] (N : υ → ℕ) (c : υ → ℝ) (x : Desingularization.Patching.Variable) : ℝ :=
  if h : ∃ a, adjoinedVar N a = x then Real.log (c h.choose) else 0

theorem logRadiusOfAdjoinedVar_adjoinedVar {υ : Type} [Fintype υ] (N : υ → ℕ) (c : υ → ℝ) (a : υ) :
    logRadiusOfAdjoinedVar N c (adjoinedVar N a) = Real.log (c a) := by
  have h : ∃ b, adjoinedVar N b = adjoinedVar N a := ⟨a, rfl⟩
  simp only [logRadiusOfAdjoinedVar, dif_pos h]
  rw [adjoinedVar_injective N h.choose_spec]

theorem eq_of_log_eq_of_pos_lt_one (x y : ℝ) (hx : 0 ≤ x) (hy0 : 0 < y) (hy1 : y < 1) (h : Real.log x = Real.log y) : x = y := by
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

end AdjoinedVariables

open Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsLocalRadiusModelUpToDim_of_cubeConclusions (n : ℕ) (h1 : CubeConclusionOfInvariantUnderUnitBall k) (h2 : CubeConclusionOfNotInvariantUnderUnitBall k n) (hL : Cubes.LocalAlgebraInputs k) (hFL : Cubes.CubeTorusBallProperties k) (hFC : Cubes.FamilyResults k)
    (hC : Cubes.NormCalculus k) (hG : CubeGaussPoints k) (hRho : RhoCriteria k) (hGaussPointUnique : BallPresentations.GaussPointUnique k) (hGaussPointSeparation : BallPresentations.GaussPointSeparation k) :
    Cubes.ExistsLocalRadiusModelUpToDim k n := by
  intro Y hn i w Ξ J₀ Q Bx hw hΞ hJ hQc hQn hQr hyp
  obtain ⟨η, hη⟩ := exists_isGaussPoint_of_mem_tube hL hGaussPointUnique _ w hw.1
  have E := mem_link_and_isGaussPoint_of_isGaussPoint hL hFC hGaussPointUnique hGaussPointSeparation _ w hw η hη
  have hin := cubeHypotheses_of_forall_modelBoundsTaylorNorm_near hL hFL hFC hC hG hGaussPointUnique hGaussPointSeparation Y i w Ξ J₀ Q hw hΞ hJ hQc hQn hQr hyp η hη
  have hout : CubeConclusion (Y.A ∅) (Y.A (Desingularization.Patching.cubeVariables i)) (Y.i (Finset.empty_subset _))
      (fun b : ↥(Desingularization.Patching.cubeVariables i) => Y.μ b.1 b.2) η Ξ J₀
      ((fun q : ↥(Desingularization.Patching.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q) := by
    by_cases hc : ∃ r ∈ (fun q : ↥(Desingularization.Patching.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q, ∃ ζ,
        IsGaussExtension (Y.i (Finset.empty_subset _)) (fun b : ↥(Desingularization.Patching.cubeVariables i) => Y.μ b.1 b.2) r η ζ ∧
          IsInvariantUnderUnitBall (Y.A (Desingularization.Patching.cubeVariables i)) Ξ ζ
    · exact h1 _ _ _ _ _ _ _ _ _ hin hc
    · exact h2 _ _ _ _ _ _ _ _ _ hn hin fun r hr ζ hζ hs => hc ⟨r, hr, ζ, hζ, hs⟩
  obtain ⟨υ, _, N, c, hNc, hsq⟩ := hout
  have hNpos : ∀ a, 0 < N a := fun a => (hNc a).1
  have sq := cubeSquare_cubeVariables_adjoinedVarSet Y i N hNpos
  obtain ⟨W, hW, hWp⟩ := hsq _ _ _ _ _ _ sq
  refine ⟨adjoinedVarSet N, logRadiusOfAdjoinedVar N c, W, hW, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := exists_adjoinedVar_eq_of_mem_adjoinedVarSet N x hx
    have hc0 : 0 < c a := lt_trans (Real.exp_pos _) (hNc a).2.1
    have hbd : Desingularization.Patching.logRadiusBound (adjoinedVar N a) = (N a : ℝ) := by
      simp only [adjoinedVar, Desingularization.Patching.logRadiusBound]
      exact_mod_cast Nat.sub_add_cancel (hNc a).1
    refine ⟨rfl, ?_, ?_⟩
    · rw [hbd, logRadiusOfAdjoinedVar_adjoinedVar]
      have := Real.log_lt_log (Real.exp_pos _) (hNc a).2.1
      rwa [Real.log_exp] at this
    · rw [logRadiusOfAdjoinedVar_adjoinedVar]
      exact Real.log_neg hc0 (hNc a).2.2
  · intro z hz hzU hbox
    obtain ⟨w', hw'cls, hr⟩ := hz.2
    have hg' := E.2.2.2 w' hw'cls
    have hzt := hz.1.1
    obtain ⟨ζ, hζ⟩ := exists_isGaussPoint_of_mem_tube hL hGaussPointUnique _ z hzt
    have hrest : IsRestriction ((Y.i (Finset.subset_union_left (s₂ := adjoinedVarSet N))).comp
        (Y.i (Finset.empty_subset (Desingularization.Patching.cubeVariables i)))) z w' := by
      rw [incl_comp_incl Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)]
      exact hr
    have hgext := (hG _ _ _ _ _ _ sq.B0).1 z hzt w' η ζ hrest hg' hζ
    have hzb : ∀ b : ↥(Desingularization.Patching.cubeVariables i),
        Real.exp (-1) < z.v (Y.μ b.1 (Finset.mem_union_left (adjoinedVarSet N) b.2)) ∧
        z.v (Y.μ b.1 (Finset.mem_union_left (adjoinedVarSet N) b.2)) < 1 ∧
        Real.exp (Y.logNormCoord b.1 (Finset.mem_union_left (adjoinedVarSet N) b.2) z) =
          z.v (Y.μ b.1 (Finset.mem_union_left (adjoinedVarSet N) b.2)) := by
      rintro ⟨x, hx⟩
      obtain ⟨l, rfl⟩ := exists_inl_of_mem_cubeVariables i x hx
      have hb := hbox l hx
      have hh := Bx.h l
      exact exp_neg_one_lt_and_lt_one_of_log_mem_Ioo _ (z.nonneg _) (lt_of_lt_of_le hh.1 hb.1) (lt_of_le_of_lt hb.2 hh.2.2)
    have hcz : ∀ a, z.v (Y.i (Finset.subset_union_right (s₁ := Desingularization.Patching.cubeVariables i))
        (Y.μ (adjoinedVar N a) (adjoinedVar_mem_adjoinedVarSet N a))) = c a := by
      intro a
      rw [Y.i_μ]
      have := hzU (adjoinedVar N a) (adjoinedVar_mem_adjoinedVarSet N a)
      rw [logRadiusOfAdjoinedVar_adjoinedVar] at this
      exact eq_of_log_eq_of_pos_lt_one _ _ (z.nonneg _) (lt_trans (Real.exp_pos _) (hNc a).2.1) (hNc a).2.2 this
    have hrb : ∀ b : ↥(Desingularization.Patching.cubeVariables i),
        Real.exp (-1) < z.v (Y.i (Finset.subset_union_left (s₂ := adjoinedVarSet N)) (Y.μ b.1 b.2)) ∧
        z.v (Y.i (Finset.subset_union_left (s₂ := adjoinedVarSet N)) (Y.μ b.1 b.2)) < 1 := by
      intro b
      rw [Y.i_μ]
      exact ⟨(hzb b).1, (hzb b).2.1⟩
    have hfun : (fun a => z.v (Sum.elim
        (fun b : ↥(Desingularization.Patching.cubeVariables i) => Y.i (Finset.subset_union_left (s₂ := adjoinedVarSet N)) (Y.μ b.1 b.2))
        (fun a => Y.i (Finset.subset_union_right (s₁ := Desingularization.Patching.cubeVariables i))
          (Y.μ (adjoinedVar N a) (adjoinedVar_mem_adjoinedVarSet N a))) a)) =
        Sum.elim (fun b : ↥(Desingularization.Patching.cubeVariables i) =>
          z.v (Y.i (Finset.subset_union_left (s₂ := adjoinedVarSet N)) (Y.μ b.1 b.2))) c := by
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
      rwa [incl_comp_incl Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)] at this
    · funext b
      rw [Y.i_μ]
      exact (hzb b).2.2

end Desingularization.SemistableReduction.CubeTranslations
