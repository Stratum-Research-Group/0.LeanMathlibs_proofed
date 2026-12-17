import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedFamilies

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}

structure StandingHypotheses {p : ℕ} (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {j : ℕ} (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) {N n nA : ℕ}
    (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a)
    (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTower p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedValuation X) : Prop where
  inf : Cardinal.aleph0 < Cardinal.mk κ
  ess : IsSmallFiniteTypeOverGround κg K₀
  ai : AlgebraicIndependent K₀ T
  elu : HasLocalMonomializationAtThick κg (normValuation _) K₀
  vff : IsValuedFunctionFieldOverGround κg (adjoinTuple K₀ T)
  full : IsFull (normValuation _) (adjoinTuple K₀ T)
  ga : IsGaussTuple (normValuation _) (adjoinTuple K₀ T).val a 1
  tor : ∀ i, ∃ t, (FF t).IsTorusAction K₀ T i
  e_pos : 1 ≤ X.e
  cap : GroupLawCompatible X
  preserves_center_lowers_corank : PushedHasSmallerCorank Y
  moves_points_over_valuation : PushedTransportsPoints Y

variable {p : ℕ} {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

def IsCompatibleFamily (Y : PushedValuation X) (t : Fin n) (Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Φ₁.g Y.u = Y.u ∧
  (∀ (S : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)), (S : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = localHenselization κg (normValuation _) (centerSubalgebraSupAdjoin X.C₂ a) → ∀ π, IsCentredPoint S X.C₂.x π →
    (∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : S), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ X.C₂.R → (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = f' → π f' = Y.Q f) →
    (∀ i (f' : S), (f' : Desingularization.AbsorbingWords.RealHahnSeries κ) = a i → π f' = a i) →
    ∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ X.C₁.R → ∀ f' : S,
      ((f' : Desingularization.AbsorbingWords.RealHahnSeries κ) = (FF t).g f → Φ₁.g (Y.Q f) = π f') ∧ ((f' : Desingularization.AbsorbingWords.RealHahnSeries κ) = (FF t).g.symm f → Φ₁.g.symm (Y.Q f) = π f')) ∧
  (∀ (Qa : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ),
    (∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = f' → Qa f' = Y.Q f) →
    (∀ i (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f' : Desingularization.AbsorbingWords.RealHahnSeries κ) = a i → Qa f' = a i) →
    ∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (h : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ adjoinTuple K₀ T →
      (FF t).g f = h → Φ₁.g (Y.Q f) = Qa h) ∧
  Φ₁.HasGroupLaw

def FixesParameterActsByTransition (Y : PushedValuation X) (Θp : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Θp.g Y.u = Y.u ∧
  (∀ (π : centerSubring X.C₂ →+* Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ (b : centerSubring X.C₂) (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = ((b : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ) → π b = Y.Q f) →
    ∀ (b : centerSubring X.C₁) (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = ((b : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ) →
      Θp.g (Y.Q f) = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₂ * (Y.c i / Y.u)) b ∧
      Θp.g.symm (Y.Q f) = X.T₂ false (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₂ * (Y.c i / Y.u)) b) ∧
  Θp.HasGroupLaw

def IsTorusForParameter (Y : PushedValuation X) (τ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  ((∀ f : adjoinTuple (adjoinTuple K₀ T) ![Y.u], (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ adjoinTuple K₀ T → τ.g (Y.Q f) = Y.Q f) ∧
    ∃ l, τ.g Y.u = Y.u * (1 + Fin.append a Y.c l)) ∧ τ.HasGroupLaw

end
end PushedFamilies
end Desingularization.LogResolution.PushedBall
