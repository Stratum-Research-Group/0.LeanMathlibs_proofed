import Desingularization.SemistableReduction.LocalDominatingModels.PatchOnSliceForAllFrames
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.CubeRestriction
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

open Desingularization.SemistableReduction.Cubes.OneVariableCubeSlices Desingularization.SemistableReduction.Cubes.ExistsSliceAtWallPoint in
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.existsPatchOnSliceForAllFrames_of_existsSimultaneousSlices (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsPatchOnSliceForAllFrames k := by
  intro A B i ι _ _ v N hc a b J s₁ s₂ M Ξ ha hb hJ hs₁ hs₂ hM hΞ
  obtain ⟨r, hr, hS⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.slicingBound_of_slicing L Fm C h2 A B i (v default) (N default) M a b s₁ s₂ Ξ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.OneVariableCubeSlices.isOneVariableCube_of_isCube hc) hM
    ha hb hs₁ hs₂ hΞ
  refine ⟨r, hr, fun w hwL => ?_⟩
  intro t Ov ht0 ht1 hsee
  have hw : w ∈ A.F.tube A.space := hwL.1
  have hcf := Fm.cubeProperties A B i ι v N hc
  have hpi : A.idealNorm A.F.π w = Real.exp (-1) := hwL.2
  obtain ⟨u, hu, hres, huv⟩ := hcf.2.2.2.2.2.2.2.1 w hw (fun _ => Real.exp t) (fun a => by
    rw [Unique.eq_default a, hpi, ← Real.exp_nat_mul]
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_one_iff.2 ht1⟩)
  have huL : u ∈ B.F.link := by
    refine ⟨hu, ?_⟩
    obtain ⟨w', -, hres', hn, -⟩ := hcf.2.2.2.2.2.2.1 u hu
    rw [eq_of_isRestriction hres' hres] at hn
    exact hn.trans hpi
  have hut : u.v (v default) = Real.exp t := huv default
  have hOv : Ov u := ⟨huL, hres, by rw [hut]; exact Real.log_exp t⟩
  have hapos := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.OneVariableCubeSlices.idealNorm_pos_of_isAdmissibleIdeal L ha.1 hw
  have hbpos := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.OneVariableCubeSlices.idealNorm_pos_of_isAdmissibleIdeal L hb.1 hw
  have hwall : u.v (v default) ^ M * A.idealNorm b w = A.idealNorm a w := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have : Real.exp t ^ M = A.idealNorm a w / A.idealNorm b w := by
      rw [← Real.exp_nat_mul]
      have : (M : ℝ) * t = A.logNorm a w - A.logNorm b w := by
        show (M : ℝ) * ((A.logNorm a w - A.logNorm b w) / M) = _
        field_simp
      rw [this, Real.exp_sub, Real.exp_log hapos, Real.exp_log hbpos]
    rw [hut, this, div_mul_cancel₀ _ hbpos.ne']
  have hOverWallDominating : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWallDominatingIdeals A B i (v default) M a b Ξ u w :=
    ⟨⟨hu, hw, hres, hwall⟩, (hsee u hOv).1, (hsee u hOv).2.1⟩
  obtain ⟨h1, h2'⟩ := hS u w hOverWallDominating
  refine ⟨h1 J hJ (hsee u hOv).2.2, fun s hs hsa _ hE => ?_⟩
  have hsSt : A.IsStable s := by rcases hs with rfl | rfl <;> assumption
  exact h2' s hs (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSliceAtWallPoint.isGoodAtCenter_of_modelBoundsTaylorNorm C hsSt ha hw hsa) (hE u hOv)

end Desingularization.SemistableReduction.Cubes
