import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def HasUnitCoeff {σ : Type} (z : Subalgebra vk.integer K) (F : MvPowerSeries σ K) : Prop := ∃ d, IsUnitIn z (coeff d F)

noncomputable def homogenization {σ : Type} {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K) :
    MvPowerSeries σ K :=
  ∑ α ∈ q.support, C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i)

def ReductionsAlgebraicallyIndependent {σ : Type} (z : Subalgebra vk.integer K) {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) : Prop :=
  (∀ i, HasCoeffsIn z (F i) ∧ HasCoeffsIn z (G i) ∧ HasUnitCoeff z (G i)) ∧
  ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) K), (∀ α, q.coeff α ∈ z) → (∃ α, IsUnitIn z (q.coeff α)) →
    (∀ i, q.degreeOf i ≤ D) → HasUnitCoeff z (homogenization q D F G)

def CodimLEAt {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) (z : Subalgebra vk.integer K) (m : ℕ) : Prop :=
  ∃ l, c.IsPresentationWordAt z l ∧ ∃ (ρ : ℕ) (n u n' u' : Fin ρ → K), Algebra.trdeg k K ≤ (ρ + m : ℕ) ∧
    (∀ i, n i ∈ monomials (pullback F.X F.π) z ∧ n' i ∈ monomials (pullback F.X F.π) z ∧ u i ∈ z ∧ u' i ∈ z ∧
      HasUnitCoeff z ((expansionOfList l).τ (u i)) ∧ HasUnitCoeff z ((expansionOfList l).τ (u' i))) ∧
    ReductionsAlgebraicallyIndependent z (fun i => C (n i)⁻¹ * (expansionOfList l).τ (n i * u i)) (fun i => C (n' i)⁻¹ * (expansionOfList l).τ (n' i * u' i))

noncomputable def rename {σ σ' : Type} (e : σ → σ') (F : MvPowerSeries σ K) : MvPowerSeries σ' K :=
  fun d => by classical exact if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = d then coeff h.choose F else 0
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def CodimLEImpliesRankCondition : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V (c : PresentationChain F V) W',
  F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V →
  (W' = V ∨ ∃ J, IsStable c V J ∧ IsCosupportedIn V J (pullback F.X F.π) ∧ W' = normalizedBlowup V J) →
  ∀ w ∈ F.tube V, ∀ z ∈ W', w.HasCenter z → ∀ m, c.CodimLE W' w m → CodimLEAt c z m

def RankConditionImpliesCodimLE : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V (c : PresentationChain F V) W',
  F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V →
  (W' = V ∨ ∃ J, IsStable c V J ∧ IsCosupportedIn V J (pullback F.X F.π) ∧ W' = normalizedBlowup V J) →
  ∀ w ∈ F.tube V, ∀ z ∈ W', w.HasCenter z → ∀ m, CodimLEAt c z m → c.CodimLE W' w m

def CodimLEIffRankAtAllPoints : Prop := ∀ (A : CubeTowers.LocalizedFrame vk) (m : ℕ), A.CodimLE m ↔ ∀ z ∈ A.variety, CodimLEAt A.c z m

def RankConditionMap : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type} (φ : K →ₐ[k] K')
  (z : Subalgebra vk.integer K) (z' : Subalgebra vk.integer K'), Dominates z' (z.map φ) → CommutativeAlgebra.IsLocalSubalgebra z' → ∀ {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K),
  ReductionsAlgebraicallyIndependent z F G → ReductionsAlgebraicallyIndependent z' (fun i => MvPowerSeries.map φ.toRingHom (F i)) (fun i => MvPowerSeries.map φ.toRingHom (G i))

def RankConditionAddVariables : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} (z : Subalgebra vk.integer K) (e : σ → σ') {s : ℕ}
  (e' : Fin s → σ'), Function.Injective e → Function.Injective e' → (∀ x a, e x ≠ e' a) → CommutativeAlgebra.IsLocalSubalgebra z →
  ∀ {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K), ReductionsAlgebraicallyIndependent z F G →
  ReductionsAlgebraicallyIndependent z (Fin.append (fun i => rename e (F i)) (fun a => 1 + X (e' a))) (Fin.append (fun i => rename e (G i)) (fun _ => 1))

def CubeWordsExtend : Prop := ∀ (A B : CubeTowers.LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  CubeTowers.IsCube A B i v N → ∀ z' ∈ B.variety, ∀ R ∈ A.variety, Dominates z' (R.map (i.restrictScalars vk.integer)) → ∀ l, A.c.IsPresentationWordAt R l →
  ∃ l', B.c.IsPresentationWordAt z' l' ∧ ∃ (e : (expansionOfList l).σ → (expansionOfList l').σ) (e' : ι → (expansionOfList l').σ), Function.Injective e ∧
    Function.Injective e' ∧ (∀ x a, e x ≠ e' a) ∧
    (∀ f, (expansionOfList l').τ (i f) = rename e (MvPowerSeries.map i.toRingHom ((expansionOfList l).τ f))) ∧
    ∀ a, (expansionOfList l').τ (v a) = C (v a) * (1 + X (e' a))
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
