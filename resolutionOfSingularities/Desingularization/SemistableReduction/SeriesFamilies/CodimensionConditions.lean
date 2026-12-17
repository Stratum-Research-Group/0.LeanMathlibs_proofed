import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def HasUnitCoeff {σ : Type} (z : Subalgebra k K) (F : MvPowerSeries σ K) : Prop := ∃ d, Desingularization.LogRegularModels.IsUnitIn z (coeff d F)

noncomputable def homogeneousForm {σ : Type} {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K) :
    MvPowerSeries σ K :=
  ∑ α ∈ q.support, C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i)

def RatiosAlgIndependentAt {σ : Type} (z : Subalgebra k K) {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) : Prop :=
  (∀ i, HasCoeffsIn z (F i) ∧ HasCoeffsIn z (G i) ∧ HasUnitCoeff z (G i)) ∧
  ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) K), (∀ α, q.coeff α ∈ z) → (∃ α, Desingularization.LogRegularModels.IsUnitIn z (q.coeff α)) →
    (∀ i, q.degreeOf i ≤ D) → HasUnitCoeff z (homogeneousForm q D F G)

def CodimLEAt {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) (z : Subalgebra k K) (m : ℕ) : Prop :=
  ∃ l, c.IsPresentationWordAt z l ∧ ∃ (ρ : ℕ) (n u n' u' : Fin ρ → K), Algebra.trdeg k K ≤ (ρ + m : ℕ) ∧
    (∀ i, n i ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z ∧ n' i ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z ∧ u i ∈ z ∧ u' i ∈ z ∧
      HasUnitCoeff z ((composeList l).τ (u i)) ∧ HasUnitCoeff z ((composeList l).τ (u' i))) ∧
    RatiosAlgIndependentAt z (fun i => C (n i)⁻¹ * (composeList l).τ (n i * u i)) (fun i => C (n' i)⁻¹ * (composeList l).τ (n' i * u' i))

noncomputable def rename {σ σ' : Type} (e : σ → σ') (F : MvPowerSeries σ K) : MvPowerSeries σ' K :=
  fun d => by classical exact if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = d then coeff h.choose F else 0
end

variable (k : Type u) [Field k]

def CodAtOfCodimLE : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V (c : PresentationChain F V) W',
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V →
  (W' = V ∨ ∃ J, IsStable c V J ∧ Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback F.X F.π) ∧ W' = Desingularization.LogRegularModels.normalizedBlowup V J) →
  ∀ w ∈ F.tube V, ∀ z ∈ W', w.HasCenter z → ∀ m, c.CodimLE W' w m → CodimLEAt c z m

def CodimLEOfCodAt : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V (c : PresentationChain F V) W',
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V →
  (W' = V ∨ ∃ J, IsStable c V J ∧ Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback F.X F.π) ∧ W' = Desingularization.LogRegularModels.normalizedBlowup V J) →
  ∀ w ∈ F.tube V, ∀ z ∈ W', w.HasCenter z → ∀ m, CodimLEAt c z m → c.CodimLE W' w m

def CodIffCodAtEveryPoint : Prop := ∀ (A : Cubes.LocalizedFrame k) (m : ℕ), A.CodimLE m ↔ ∀ z ∈ A.space, CodimLEAt A.c z m

def RankInMap : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type} (φ : K →ₐ[k] K')
  (z : Subalgebra k K) (z' : Subalgebra k K'), Desingularization.LogRegularModels.Dominates z' (z.map φ) → BirationalAlgebra.IsLocalSubalgebra z' → ∀ {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K),
  RatiosAlgIndependentAt z F G → RatiosAlgIndependentAt z' (fun i => MvPowerSeries.map φ.toRingHom (F i)) (fun i => MvPowerSeries.map φ.toRingHom (G i))

def RankInRenameAddVariables : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} (z : Subalgebra k K) (e : σ → σ') {s : ℕ}
  (e' : Fin s → σ'), Function.Injective e → Function.Injective e' → (∀ x a, e x ≠ e' a) → BirationalAlgebra.IsLocalSubalgebra z →
  ∀ {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K), RatiosAlgIndependentAt z F G →
  RatiosAlgIndependentAt z (Fin.append (fun i => rename e (F i)) (fun a => 1 + X (e' a))) (Fin.append (fun i => rename e (G i)) (fun _ => 1))

def CubeWordsLift : Prop := ∀ (A B : Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  Cubes.IsCube A B i v N → ∀ z' ∈ B.space, ∀ R ∈ A.space, Desingularization.LogRegularModels.Dominates z' (R.map i) → ∀ l, A.c.IsPresentationWordAt R l →
  ∃ l', B.c.IsPresentationWordAt z' l' ∧ ∃ (e : (composeList l).σ → (composeList l').σ) (e' : ι → (composeList l').σ), Function.Injective e ∧
    Function.Injective e' ∧ (∀ x a, e x ≠ e' a) ∧
    (∀ f, (composeList l').τ (i f) = rename e (MvPowerSeries.map i.toRingHom ((composeList l).τ f))) ∧
    ∀ a, (composeList l').τ (v a) = C (v a) * (1 + X (e' a))
end Desingularization.SemistableReduction.BallFamilies
