import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.LocalUniformization.ResolutionAndUniformization
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallPresentations
universe u
variable (k : Type u) [Field k]

section
variable {k} {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

def pullAlong (i : K →ₐ[k] K') (V : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K' :=
  fun R' => Desingularization.LogRegularModels.spanIn R' {g | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ ∃ f ∈ J R, g = i f}

def IsPureTranscendentalBasis (i : K →ₐ[k] K') {l : ℕ} (v : Fin l → K') : Prop :=
  AlgebraicIndependent i.fieldRange v ∧ IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤

def Induces (R₀ : Subalgebra k K) (ρ : R₀ →ₐ[k] K') (p : LocalPresentation k K) (p' : LocalPresentation k K') : Prop :=
  ∃ h : p'.N = p.N, (∀ a, p'.ε a = p.ε (Fin.cast h a)) ∧ (∃ hT : p.T ∈ R₀, p'.T = ρ ⟨p.T, hT⟩) ∧
    ∀ f : R₀, ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain (finCongr h) d) (p.τ f) ∈ R₀,
      coeff d (p'.τ (ρ f)) = ρ ⟨_, hf⟩

def IsBallPresentation (i : K →ₐ[k] K') (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) {l} (v : Fin l → K') (T : K')
    (p' : LocalPresentation k K') : Prop :=
  p'.T = T ∧ (∀ a, p'.τ (v a) = C (v a)) ∧ ∃ (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (e : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ≃ Fin p'.N),
    (∀ a, p'.τ (i (c.e a)) = C (i (c.e a)) * (1 + C T * X (e (Sum.inl a)))) ∧
    (∀ a, p'.τ (i (c.y a)) = C (i (c.y a)) + C T * X (e (Sum.inr (Sum.inl a)))) ∧
    (∀ a, p'.τ (i (c.W a)) = C (i (c.W a)) + C T * X (e (Sum.inr (Sum.inr a))))

def IsBallPresentationAt (i : K →ₐ[k] K') (π : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K) {l} (v : Fin l → K') (T : K')
    (R' : Subalgebra k K') (p' : LocalPresentation k K') : Prop :=
  (∃ R₁ ∈ V, IsBallPresentation i π R₁ v T p') ∧ ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ ∃ p'', IsBallPresentation i π R v T p'' ∧
    ∃ c : Fin p''.N → MvPowerSeries (Fin p'.N) K', IsReparametrization R' c ∧ ∀ f, p'.τ f = subst c (p''.τ f)

end
end Desingularization.SemistableReduction.BallPresentations
