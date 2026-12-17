import Desingularization.SemistableReduction.SeriesFamilies.CodimensionConditions
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEAt {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (z : Subalgebra k K) (m : ℕ) : Prop :=
  ∃ l, c.IsPresentationWordAt z l ∧ ∃ (ρ : ℕ) (n u n' u' : Fin ρ → K), Algebra.trdeg k K ≤ (ρ + m : ℕ) ∧
    (∀ i, n i ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z ∧ n' i ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z ∧ u i ∈ z ∧ u' i ∈ z ∧
      HasUnitCoeff z ((composeList l).τ (u i)) ∧ HasUnitCoeff z ((composeList l).τ (u' i))) ∧
    RatiosAlgIndependentAt z (fun i => C (n i)⁻¹ * (composeList l).τ (n i * u i)) (fun i => C (n' i)⁻¹ * (composeList l).τ (n' i * u' i))

end

variable (k : Type u) [Field k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodAtOfCodimLE : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) W',
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V →
  (W' = V ∨ ∃ J, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J ∧ Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback F.X F.π) ∧ W' = Desingularization.LogRegularModels.normalizedBlowup V J) →
  ∀ w ∈ F.tube V, ∀ z ∈ W', w.HasCenter z → ∀ m, c.CodimLE W' w m → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEAt c z m

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfCodAt : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) W',
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V →
  (W' = V ∨ ∃ J, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J ∧ Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback F.X F.π) ∧ W' = Desingularization.LogRegularModels.normalizedBlowup V J) →
  ∀ w ∈ F.tube V, ∀ z ∈ W', w.HasCenter z → ∀ m, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEAt c z m → c.CodimLE W' w m

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodIffCodAtEveryPoint : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (m : ℕ), A.CodimLE m ↔ ∀ z ∈ A.space, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEAt A.c z m

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeWordsLift : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ z' ∈ B.space, ∀ R ∈ A.space, Desingularization.LogRegularModels.Dominates z' (R.map i) → ∀ l, A.c.IsPresentationWordAt R l →
  ∃ l', B.c.IsPresentationWordAt z' l' ∧ ∃ (e : (composeList l).σ → (composeList l').σ) (e' : ι → (composeList l').σ), Function.Injective e ∧
    Function.Injective e' ∧ (∀ x a, e x ≠ e' a) ∧
    (∀ f, (composeList l').τ (i f) = rename e (MvPowerSeries.map i.toRingHom ((composeList l).τ f))) ∧
    ∀ a, (composeList l').τ (v a) = C (v a) * (1 + X (e' a))
end Desingularization.SemistableReduction.BallFamilies
