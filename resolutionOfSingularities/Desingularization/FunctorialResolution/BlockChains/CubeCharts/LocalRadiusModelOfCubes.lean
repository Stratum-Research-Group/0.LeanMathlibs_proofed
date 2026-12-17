import Desingularization.SemistableReduction.CubeCharts.LocalRadiusModelOfCubes
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.CubeAdjoinedVariables
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

namespace AdjoinedVariables

end AdjoinedVariables

open Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.existsLocalRadiusModelUpToDim_of_cubeConclusions (n : ℕ) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfNotInvariantUnderUnitBall k n) (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hFC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k)
    (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hG : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) (hRho : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hGaussPointSeparation : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointSeparation k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalRadiusModelUpToDim k n := by
  intro Y hn i w Ξ J₀ Q Bx hw hΞ hJ hQc hQn hQr hyp
  obtain ⟨η, hη⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.exists_isGaussPoint_of_mem_tube hL hGaussPointUnique _ w hw.1
  have E := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.mem_link_and_isGaussPoint_of_isGaussPoint hL hFC hGaussPointUnique hGaussPointSeparation _ w hw η hη
  have hin := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.cubeHypotheses_of_forall_modelBoundsTaylorNorm_near hL hFL hFC hC hG hGaussPointUnique hGaussPointSeparation Y i w Ξ J₀ Q hw hΞ hJ hQc hQn hQr hyp η hη
  have hout : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusion (Y.A ∅) (Y.A (Desingularization.Patching.cubeVariables i)) (Y.i (Finset.empty_subset _))
      (fun b : ↥(Desingularization.Patching.cubeVariables i) => Y.μ b.1 b.2) η Ξ J₀
      ((fun q : ↥(Desingularization.Patching.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q) := by
    by_cases hc : ∃ r ∈ (fun q : ↥(Desingularization.Patching.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q, ∃ ζ,
        IsGaussExtension (Y.i (Finset.empty_subset _)) (fun b : ↥(Desingularization.Patching.cubeVariables i) => Y.μ b.1 b.2) r η ζ ∧
          _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall (Y.A (Desingularization.Patching.cubeVariables i)) Ξ ζ
    · exact h1 _ _ _ _ _ _ _ _ _ hin hc
    · exact h2 _ _ _ _ _ _ _ _ _ hn hin fun r hr ζ hζ hs => hc ⟨r, hr, ζ, hζ, hs⟩
  obtain ⟨υ, _, N, c, hNc, hsq⟩ := hout
  have hNpos : ∀ a, 0 < N a := fun a => (hNc a).1
  have sq := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.cubeSquare_cubeVariables_adjoinedVarSet Y i N hNpos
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
    obtain ⟨ζ, hζ⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.exists_isGaussPoint_of_mem_tube hL hGaussPointUnique _ z hzt
    have hrest : IsRestriction ((Y.i (Finset.subset_union_left (s₂ := adjoinedVarSet N))).comp
        (Y.i (Finset.empty_subset (Desingularization.Patching.cubeVariables i)))) z w' := by
      rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.incl_comp_incl Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)]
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
      rwa [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.incl_comp_incl Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)] at this
    · funext b
      rw [Y.i_μ]
      exact (hzb b).2.2

end Desingularization.SemistableReduction.CubeTranslations
