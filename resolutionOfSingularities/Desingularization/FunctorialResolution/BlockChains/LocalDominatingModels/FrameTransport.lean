import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.LocalDominatingModels.FrameTransport
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.FamilyResults
namespace Desingularization.FunctorialResolution.BlockChains
universe u
section
variable {k : Type u} [Field k]

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization.transport {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F F' : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : _root_.Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V)
    (hG : F'.G = F.G) (hπ : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.pullback F'.X F'.π R = _root_.Desingularization.LogRegularModels.pullback F.X F.π R) : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' V where
  tor := c.tor
  isTor := by rw [hG]; exact c.isTor
  M := c.M
  πst := by
    intro m hm R hR p hp f hf
    rw [hπ R hR] at hf ⊢
    exact c.πst m hm R hR p hp f hf
  rad := by
    intro m hm i
    rcases c.rad m hm i with h | h
    · exact Or.inl h
    · refine Or.inr fun R hR => ?_
      have := h R hR
      unfold _root_.Desingularization.LogRegularModels.monomials at this ⊢
      rw [hπ R ((m.chart i).2.1 hR)]
      exact this
  commT := c.commT
  blk := c.blk
  blk_le := c.blk_le
  comm := c.comm
  commB := c.commB
  abs := c.abs
  unit := by
    intro m hm R hR q hq hu
    have := c.unit m hm R hR q hq hu
    unfold _root_.Desingularization.SemistableReduction.BallPresentations.IsLogSubmersive at this ⊢
    rw [hπ R hR]
    exact this

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization.localizedFrame (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (V : _root_.Desingularization.LogRegularModels.Model k A.K) (hVv : _root_.Desingularization.LogRegularModels.IsNormalVariety V) (hinv : A.F.G.IsCoveredByInvariantCharts V)
    (hQ : A.F.IsAdmissibleIdeal V (_root_.Desingularization.LogRegularModels.pullback A.F.X A.F.π))
    (hreg : ∀ R ∈ V, (1 : A.K) ∈ _root_.Desingularization.LogRegularModels.pullback A.F.X A.F.π R → _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback A.F.X A.F.π) R) : _root_.Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j :=
  ⟨V, A.F.G, _root_.Desingularization.LogRegularModels.pullback A.F.X A.F.π, hVv, hinv, hQ.1, hQ.2.1, hreg⟩

end
