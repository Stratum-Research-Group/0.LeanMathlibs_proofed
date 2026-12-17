import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.ResolutionAndLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {vk} {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
def cube (i : K →ₐ[k] K') (V : ModelSpace vk K) (π : IdealSheaf vk K) (N : ℕ) (μ : K') : ModelSpace vk K' :=
  {R' | ∃ R ∈ V, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ R' ∈ spec (normalization (Algebra.adjoin vk.integer
    ((R.map (i.restrictScalars vk.integer) : Set K') ∪ {μ} ∪ (fun f => i f / μ) '' idealPow π N R)))}
def pullbackIdeal (i : K →ₐ[k] K') (V : ModelSpace vk K) (J : IdealSheaf vk K) : IdealSheaf vk K' :=
  fun R' => span R' {g | ∃ R ∈ V, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ ∃ f ∈ J R, g = i f}
def IsPureTranscendentalGeneratedBy (i : K →ₐ[k] K') {l : ℕ} (v : Fin l → K') : Prop :=
  AlgebraicIndependent i.fieldRange v ∧ IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤
def InducesPresentation (R₀ : Subalgebra vk.integer K) (ρ : R₀ →ₐ[vk.integer] K') (p : LocalPresentation vk K) (p' : LocalPresentation vk K') : Prop :=
  ∃ h : p'.N = p.N, (∀ a, p'.ε a = p.ε (Fin.cast h a)) ∧ (∃ hT : p.T ∈ R₀, p'.T = ρ ⟨p.T, hT⟩) ∧
    ∀ f : R₀, ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain (finCongr h) d) (p.τ f) ∈ R₀,
      coeff d (p'.τ (ρ f)) = ρ ⟨_, hf⟩
def IsBallPresentation (i : K →ₐ[k] K') (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) {l} (v : Fin l → K') (T : K')
    (p' : LocalPresentation vk K') : Prop :=
  p'.T = T ∧ (∀ a, p'.τ (v a) = C (v a)) ∧ ∃ (c : LogCoordinates R (π R)) (e : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ≃ Fin p'.N),
    (∀ a, p'.τ (i (c.e a)) = C (i (c.e a)) * (1 + C T * X (e (Sum.inl a)))) ∧
    (∀ a, p'.τ (i (c.y a)) = C (i (c.y a)) + C T * X (e (Sum.inr (Sum.inl a)))) ∧
    (∀ a, p'.τ (i (c.W a)) = C (i (c.W a)) + C T * X (e (Sum.inr (Sum.inr a))))
def IsBallPresentationAt (i : K →ₐ[k] K') (π : IdealSheaf vk K) (V : ModelSpace vk K) {l} (v : Fin l → K') (T : K')
    (R' : Subalgebra vk.integer K') (p' : LocalPresentation vk K') : Prop :=
  (∃ R₁ ∈ V, IsBallPresentation i π R₁ v T p') ∧ ∃ R ∈ V, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ ∃ p'', IsBallPresentation i π R v T p'' ∧
    ∃ c : Fin p''.N → MvPowerSeries (Fin p'.N) K', IsChangeOfParameters R' c ∧ ∀ f, p'.τ f = subst c (p''.τ f)
end

end Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
