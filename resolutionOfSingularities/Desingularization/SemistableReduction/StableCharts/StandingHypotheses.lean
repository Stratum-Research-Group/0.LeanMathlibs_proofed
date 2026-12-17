import Desingularization.SemistableReduction.StableCharts.PushedEmbeddings
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.EquivariantFamilies.LargeCompleteField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ProductChartPushforward

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

structure StandingHypotheses {p : ℕ} (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {j : ℕ} (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) {N n nA : ℕ}
    (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a)
    (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedEmbedding X) : Prop where
  inf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ
  ess : Algebra.EssFiniteType k K₀
  ai : AlgebraicIndependent K₀ T
  elu : HasLocalMonomializationAtAllEmbeddings (normValuation _) K₀
  vff : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T))
  full : IsFullValuation (normValuation _) (adjoinTuple K₀ T)
  ga : IsGaussTuple (normValuation _) (adjoinTuple K₀ T).val a 1
  tor : ∀ i, ∃ t, (FF t).IsTorus K₀ T i
  e_pos : 1 ≤ X.e
  cap : IsGroupLawCompatible X
  preserves_center_lowers_corank : PushedEmbeddingSpec Y
  moves_points_over_valuation : PushedEmbeddingMovesWithPoint Y

variable {p : ℕ} {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA}

def IsCompatibleGroupFamily (Y : PushedEmbedding X) (t : Fin n) (Φ₁ : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Φ₁.g Y.u = Y.u ∧
  (∀ (S : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)), (S : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = localHenselization (normValuation _) (productChartRing X.C₂ a) → ∀ π, IsCentredPoint S X.C₂.x π →
    (∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : S), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ X.C₂.R → (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = f' → π f' = Y.Q f) →
    (∀ i (f' : S), (f' : Desingularization.AbsorbingWords.RealHahnSeries κ) = a i → π f' = a i) →
    ∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ X.C₁.R → ∀ f' : S,
      ((f' : Desingularization.AbsorbingWords.RealHahnSeries κ) = (FF t).g f → Φ₁.g (Y.Q f) = π f') ∧ ((f' : Desingularization.AbsorbingWords.RealHahnSeries κ) = (FF t).g.symm f → Φ₁.g.symm (Y.Q f) = π f')) ∧
  (∀ (Qa : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ),
    (∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = f' → Qa f' = Y.Q f) →
    (∀ i (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f' : Desingularization.AbsorbingWords.RealHahnSeries κ) = a i → Qa f' = a i) →
    ∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (h : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ adjoinTuple K₀ T →
      (FF t).g f = h → Φ₁.g (Y.Q f) = Qa h) ∧
  Φ₁.IsGroupLaw

def IsTransportFamily (Y : PushedEmbedding X) (Θp : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Θp.g Y.u = Y.u ∧
  (∀ (π : chartSubring X.C₂ →+* Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ (b : chartSubring X.C₂) (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = ((b : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ) → π b = Y.Q f) →
    ∀ (b : chartSubring X.C₁) (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = ((b : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ) →
      Θp.g (Y.Q f) = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₂ * (Y.c i / Y.u)) b ∧
      Θp.g.symm (Y.Q f) = X.T₂ false (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₂ * (Y.c i / Y.u)) b) ∧
  Θp.IsGroupLaw

def IsTorusOfUnit (Y : PushedEmbedding X) (τ : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  ((∀ f : adjoinTuple (adjoinTuple K₀ T) ![Y.u], (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ adjoinTuple K₀ T → τ.g (Y.Q f) = Y.Q f) ∧
    ∃ l, τ.g Y.u = Y.u * (1 + Fin.append a Y.c l)) ∧ τ.IsGroupLaw

end
end ProductChartPushforward
end Desingularization.SemistableReduction.FormalFlows
