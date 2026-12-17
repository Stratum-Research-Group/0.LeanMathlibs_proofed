import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeProperties_of_cubeGradingCharacterization (hG : CubeGradingCharacterization k) (hcod : CodimLEOnCube k) (hS : CubePullbackStable k) (hP : CubePointRestriction k) (hE : CubeGaussExtensionExists k)
    (hO : CubePreimageOpenInvariant k) : BallAppending.CubeProperties k := by
  intro A B i ι _ v N h
  obtain ⟨σ, hσ⟩ := h.wt
  have hV : IsCubeVariables i v N := ⟨h.pos, h.indep, h.gen⟩
  obtain ⟨-, he, hr⟩ := hG i ι v N A.F.G B.F.G σ hV hσ
  have hS' := hS A B i ι v N h
  exact ⟨by simp only [LocalizedFrame.effectiveDim, he], by simp only [LocalizedFrame.rank, hr], hcod A B i ι v N h, hS'.1,
    hS'.2.1, hS'.2.2, hP A B i ι v N h, hE A B i ι v N h, hO A B i ι v N h⟩

theorem cubePreservesLogRegular_of_cubeTubeGoodOfGood (hGd : CubeTubeGoodOfGood k) (hDn : CubeHasseNormBallSupEq k) : BallAppending.CubePreservesLogRegular k := by
  intro A B i ι _ v N h s hs u hu w hw hg
  refine ⟨hGd A B i ι v N h s hs u hu w hw hg, ?_⟩
  intro J hJ
  exact hDn A B i ι v N h s hs u hu w hw hg J hJ

theorem existsCube_of_cubeChainLifts (hGE : CubeGradingExists k) (hF : CubeFrameExists k) (hC : CubeChainLifts k) : BallAppending.ExistsCube k := by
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

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
