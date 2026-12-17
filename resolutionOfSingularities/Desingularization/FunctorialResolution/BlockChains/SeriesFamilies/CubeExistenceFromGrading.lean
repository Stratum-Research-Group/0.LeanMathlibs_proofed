import Desingularization.SemistableReduction.SeriesFamilies.CubeExistenceFromGrading
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeRestrictionDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeProperties_of_cubeGradingDetermined (hG : CubeGradingDetermined k) (hcod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeCodimLE k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeStableIdealsPullback k) (hP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeRestrictionOfPoints k) (hE : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGaussExtension k)
    (hO : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubePreimageInvariantOpen k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k := by
  intro A B i ι _ v N h
  obtain ⟨σ, hσ⟩ := h.wt
  have hV : IsCubeVariables i v N := ⟨h.pos, h.indep, h.gen⟩
  obtain ⟨-, he, hr⟩ := hG i ι v N A.F.G B.F.G σ hV hσ
  have hS' := hS A B i ι v N h
  exact ⟨by simp only [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.effectiveDim, he], by simp only [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.rank, hr], hcod A B i ι v N h, hS'.1,
    hS'.2.1, hS'.2.2, hP A B i ι v N h, hE A B i ι v N h, hO A B i ι v N h⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubePreservesGood_of_cubeGoodnessPullback (hGd : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback k) (hDn : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeHasseNormsBallSupremaEq k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubePreservesGood k := by
  intro A B i ι _ v N h s hs u hu w hw hg
  exact ⟨hGd A B i ι v N h s hs u hu w hw hg, fun J hJ => hDn A B i ι v N h s hs u hu w hw hg J hJ⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsCube_of_existsCubeGrading (hGE : ExistsCubeGrading k) (hF : CubeIsFrame k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeChainLifts k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCube k := by
  intro A K' _ _ i ι _ v N hN hind hgen
  have hV : IsCubeVariables i v N := ⟨hN, hind, hgen⟩
  obtain ⟨G', σ, hpc⟩ := hGE i ι v N A.F.G hV
  have htr : ∀ f, IsHomogeneous A.F.G f → IsHomogeneous G' (i f) := by
    rintro f ⟨l, hf⟩
    refine ⟨fun b => Sum.elim l (0 : ι → ℤ) (σ b), ?_⟩
    show i f ∈ (G'.pc _ : Set K')
    rw [hpc]
    exact ⟨f, hf, by simp⟩
  have hv : ∀ a, IsHomogeneous G' (v a) := by
    intro a
    classical
    refine ⟨fun b => Sum.elim (0 : Fin A.j → ℤ) (Pi.single a 1) (σ b), ?_⟩
    show v a ∈ (G'.pc _ : Set K')
    rw [hpc]
    refine ⟨1, A.F.G.one, ?_⟩
    rw [map_one, one_mul, Finset.prod_eq_single a]
    · simp
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · simp
  obtain ⟨F', hX, hGG, hπ, hpp⟩ := hF i ι v N A.F hV A.pp G' htr hv
  have hpc' : ∀ l e, (F'.G.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i A.F.G v l e := by
    rw [hGG]
    exact hpc
  obtain ⟨c', hl⟩ := hC A i ι v N F' σ hV hX hπ hpc'
  refine ⟨_, F', c', hpp, ⟨hN, hind, hgen, hX, fun R' _ => by rw [hπ], ⟨σ, fun l e f hf => ?_⟩, hl⟩⟩
  show _ ∈ (F'.G.pc _ : Set K')
  rw [hpc']
  exact ⟨f, hf, rfl⟩
end Desingularization.SemistableReduction.BallFamilies
