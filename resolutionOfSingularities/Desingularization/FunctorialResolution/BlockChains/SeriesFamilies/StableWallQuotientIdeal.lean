import Desingularization.SemistableReduction.SeriesFamilies.StableWallQuotientIdeal
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallQuotientDefs
namespace Desingularization.SemistableReduction.BallFamilies.WallQuotient
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotient.isStable_congr {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {W : Desingularization.LogRegularModels.Model k K} {J J' : Desingularization.LogRegularModels.IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) (hs : c.IsStable W J) : c.IsStable W J' := by
  obtain ⟨⟨hI, hG, hC⟩, hm⟩ := hs
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro A hA hsub
    obtain ⟨S, h1, h2, h3, h4⟩ := hI A hA hsub
    exact ⟨S, h1, h2, h3, fun R hR => (h R (hsub hR)).symm.trans (h4 R hR)⟩
  · intro A hA hGA hsub
    obtain ⟨S, h1, h2, h4⟩ := hG A hA hGA hsub
    exact ⟨S, h1, h2, fun R hR => (h R (hsub hR)).symm.trans (h4 R hR)⟩
  · intro R hR
    rw [← h R hR]
    exact hC R hR
  · intro m hm' R hR p hp f hf
    rw [← h R hR] at hf ⊢
    exact hm m hm' R hR p hp f hf
end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotient.isStable_uniformizerIdeal (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : A.IsStable A.uniformizerIdeal :=
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotient.isStable_congr A.c (fun _ hR => (hI.pull_self A.F.var A.F.idl hR).symm) (hSO A.K A.j A.F A.c).1

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotient.isStable_wallQuotientIdeal (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K)
    (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b) := by
  have hops := (hSO A.K A.j A.F A.c).2
  have hπ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotient.isStable_uniformizerIdeal hSO hI A
  have hpow := (hops _ _ hπ hπ).2.2 (N * M)
  have hmb := (hops _ _ hpow hb).2.1
  have h2 := (hops _ _ ha hmb).1
  have h1 := (hops _ _ ha hb).1
  exact (hops _ _ h1 h2).2.1

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotient.isOpenIn_wallQuotientOpen (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K)
    (ha : A.IsStable a) (hb : A.IsStable b) (hs : A.IsStable (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) :
    Desingularization.LogRegularModels.IsOpenSubspace (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) (Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) := by
  have hW := hN.var A.F.var hs.1.1
  have hWW : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) (Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) :=
    ⟨subset_rfl, fun R hR => hV.pt hW.1 hR⟩
  have hov := hW.2.1.1
  have hpa := (hI.pull_idl A.F.var hWW hov ha.1.1).1
  have hpb := (hI.pull_idl A.F.var hWW hov hb.1.1).1
  have hpπ := (hI.pull_idl A.F.var hWW hov A.F.idl).1
  have hpow := (hI.ops hpπ hpπ).2.2.1 (N * M)
  have hmul := (hI.ops hpow hpb).1
  have o1 := (hI.le_open hWW hpa hpb).1
  have o2 := (hI.le_open hWW hmul hpa).1
  have := hV.inter o1 o2
  convert this using 1
  ext R
  simp only [_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_setOf_eq]
  tauto

end Desingularization.SemistableReduction.BallFamilies.WallQuotient
