import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.FunctorialResolution.BlockChains
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain {j} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j) (V : _root_.Desingularization.LogRegularModels.Model k K) where
  tor : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K
  isTor : _root_.Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation F.G tor
  M : List (_root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily V)
  πst : ∀ m ∈ M, m.IsStable V (_root_.Desingularization.LogRegularModels.pullback F.X F.π)
  rad : ∀ m ∈ M, ∀ i, (m.p i).T = 0 ∨ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (m.A i), (m.p i).T ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R
  commT : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R tor q
  blk : ℕ := 0
  blk_le : blk ≤ M.length := by simp
  comm : (M.drop blk).Pairwise fun m m' => ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R p q
  commB : ∀ m ∈ M.take blk, ∀ m' ∈ M.drop blk, ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R p q := by
    intro m hm; simp at hm
  abs : 0 < blk → ∀ R ∈ V, ∀ l', List.Forall₂ (fun (m : _root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily V) p => p ∈ m.presentationsAt R) (M.take blk) l' →
    ∀ p ∈ tor :: l', _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs (tor :: l') p := by
    intro h; exact absurd h (Nat.lt_irrefl 0)
  unit : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, _root_.Desingularization.LogRegularModels.IsUnitIn R q.T →
    _root_.Desingularization.SemistableReduction.BallPresentations.IsLogSubmersive (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList [tor, q])

def _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain.IsPresentationWordAt {j} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (R : Subalgebra k K)
    (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) : Prop :=
  ∃ l', l = c.tor :: l' ∧ List.Forall₂ (fun (m : _root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily V) p => p ∈ m.presentationsAt R) c.M l'

def _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain.IsStable {j} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (W : _root_.Desingularization.LogRegularModels.Model k K) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  F.IsAdmissibleIdeal W J ∧ ∀ m ∈ c.M, m.IsStable W J

def _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain.IsGaussPoint {j} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (w η : _root_.Desingularization.LogRegularModels.SeminormPoint k K) : Prop :=
  ∃ R ∈ V, w.HasCenter R ∧ R ≤ η.R ∧ η.R ∈ V ∧ ∃ l, c.IsPresentationWordAt R l ∧ ∀ f ∈ R, η.v f = _root_.Desingularization.SemistableReduction.BallPresentations.gaussNorm w ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f)

def _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain.CodimLE {j} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (W : _root_.Desingularization.LogRegularModels.Model k K) (w : _root_.Desingularization.LogRegularModels.SeminormPoint k K) (m : ℕ) : Prop :=
  ∃ R ∈ W, w.HasCenter R ∧ ∃ l, c.IsPresentationWordAt R l ∧ ∃ η, c.IsGaussPoint w η ∧ ∃ ξ ∈ W, η.HasCenter ξ ∧
    ∃ (ρ : ℕ) (n d a b : Fin ρ → K), Algebra.trdeg k K ≤ (ρ + m : ℕ) ∧
      (∀ i, n i ∈ R ∧ d i ∈ R ∧ n i ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback F.X F.π) ξ ∧ d i ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback F.X F.π) ξ ∧
        _root_.Desingularization.LogRegularModels.IsUnitIn w.R (a i) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn w.R (b i) ∧ w.v (a i) = η.v (n i) ∧ w.v (b i) = η.v (d i)) ∧
      _root_.Desingularization.SemistableReduction.BallPresentations.LeadingCoeffsAlgIndep w (fun i => C (a i)⁻¹ * (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ (n i)) (fun i => C (b i)⁻¹ * (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ (d i))

end Desingularization.FunctorialResolution.BlockChains
