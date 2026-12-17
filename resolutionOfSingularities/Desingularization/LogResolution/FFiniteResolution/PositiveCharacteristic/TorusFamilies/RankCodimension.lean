import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeFamily
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def HasUnitCoeff {σ : Type} (z : Subalgebra k K) (F : MvPowerSeries σ K) : Prop := ∃ d, IsUnitIn z (coeff d F)
noncomputable def homogenizedSum {σ : Type} {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K) :
    MvPowerSeries σ K :=
  ∑ α ∈ q.support, C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i)
def RatiosAlgIndependent {σ : Type} (z : Subalgebra k K) {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) : Prop :=
  (∀ i, HasCoeffsIn z (F i) ∧ HasCoeffsIn z (G i) ∧ HasUnitCoeff z (G i)) ∧
  ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) K), (∀ α, q.coeff α ∈ z) → (∃ α, IsUnitIn z (q.coeff α)) →
    (∀ i, q.degreeOf i ≤ D) → HasUnitCoeff z (homogenizedSum q D F G)
def RankCodimAt {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) (z : Subalgebra k K) (m : ℕ) : Prop :=
  c.HasUnitRadiusAt z ∨ ∃ l, c.IsPresentationWordAt z l ∧ ∃ (ρ : ℕ) (n u n' u' : Fin ρ → K), Algebra.trdeg k K ≤ (ρ + m : ℕ) ∧
    (∀ i, n i ∈ monomials (pullback F.X F.π) z ∧ n' i ∈ monomials (pullback F.X F.π) z ∧ u i ∈ z ∧ u' i ∈ z ∧
      HasUnitCoeff z ((wordExpansion l).τ (u i)) ∧ HasUnitCoeff z ((wordExpansion l).τ (u' i))) ∧
    RatiosAlgIndependent z (fun i => C (n i)⁻¹ * (wordExpansion l).τ (n i * u i)) (fun i => C (n' i)⁻¹ * (wordExpansion l).τ (n' i * u' i))
noncomputable def renameVars {σ σ' : Type} (e : σ → σ') (F : MvPowerSeries σ K) : MvPowerSeries σ' K :=
  fun d => by classical exact if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = d then coeff h.choose F else 0
end

variable (k : Type u) [Field k]
def RankCodimOfCodimLE : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V (c : PresentationChain F V) W',
  F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V →
  (W' = V ∨ ∃ J, IsStable c V J ∧ IsCosupportedIn V J (pullback F.X F.π) ∧ W' = normalizedBlowup V J) →
  ∀ w ∈ F.tube V, ∀ z ∈ W', w.HasCenterOn z → ∀ m, c.HasCodimLE W' w m → RankCodimAt c z m
def CodimLEOfRankCodim : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V (c : PresentationChain F V) W',
  F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V →
  (W' = V ∨ ∃ J, IsStable c V J ∧ IsCosupportedIn V J (pullback F.X F.π) ∧ W' = normalizedBlowup V J) →
  ∀ w ∈ F.tube V, ∀ z ∈ W', w.HasCenterOn z → ∀ m, RankCodimAt c z m → c.HasCodimLE W' w m
def CodimLEIffRankEverywhere : Prop := ∀ (A : BallAppending.LocalizedFrame k) (m : ℕ), A.HasCodimLE m ↔ ∀ z ∈ A.space, RankCodimAt A.c z m
def RatiosAlgIndependentMap : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type} (φ : K →ₐ[k] K')
  (z : Subalgebra k K) (z' : Subalgebra k K'), Dominates z' (z.map φ) → BirationalSubalgebras.IsLocalSubalgebra z' → ∀ {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K),
  RatiosAlgIndependent z F G → RatiosAlgIndependent z' (fun i => MvPowerSeries.map φ.toRingHom (F i)) (fun i => MvPowerSeries.map φ.toRingHom (G i))
def RatiosAlgIndependentAppendVariables : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} (z : Subalgebra k K) (e : σ → σ') {s : ℕ}
  (e' : Fin s → σ'), Function.Injective e → Function.Injective e' → (∀ x a, e x ≠ e' a) → BirationalSubalgebras.IsLocalSubalgebra z →
  ∀ {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K), RatiosAlgIndependent z F G →
  RatiosAlgIndependent z (Fin.append (fun i => renameVars e (F i)) (fun a => 1 + X (e' a))) (Fin.append (fun i => renameVars e (G i)) (fun _ => 1))
def CubeWordsExist : Prop := ∀ (A B : BallAppending.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  BallAppending.IsCube A B i v N → ∀ z' ∈ B.space, ∀ R ∈ A.space, Dominates z' (R.map i) → ∀ l, A.c.IsPresentationWordAt R l →
  ∃ l', B.c.IsPresentationWordAt z' l' ∧ ∃ (e : (wordExpansion l).σ → (wordExpansion l').σ) (e' : ι → (wordExpansion l').σ), Function.Injective e ∧
    Function.Injective e' ∧ (∀ x a, e x ≠ e' a) ∧
    (∀ f, (wordExpansion l').τ (i f) = renameVars e (MvPowerSeries.map i.toRingHom ((wordExpansion l).τ f))) ∧
    ∀ a, (wordExpansion l').τ (v a) = C (v a) * (1 + X (e' a))
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
