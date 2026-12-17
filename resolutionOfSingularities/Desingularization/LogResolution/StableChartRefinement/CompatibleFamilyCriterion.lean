import Desingularization.LogResolution.StableChartRefinement.PushforwardHypotheses
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedFamilies

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {p : ℕ} {K : IntermediateField k Ω} {N n nA : ℕ}
  {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

def IsPointOfImage (Y : PushedValuation X) (S : Subalgebra k (Ω)) (π : S →ₐ[k] Ω) : Prop :=
  IsCentredPoint S X.C₂.x π ∧
  (∀ (f : adjoinTuple (K) ![Y.u]) (f' : S), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → π f' = Y.Q f) ∧
  (∀ i (f' : S), (f' : Ω) = a i → π f' = a i)

def ExistsUniquePoint (Y : PushedValuation X) : Prop := ∀ (S : Subalgebra k (Ω)), (S : Set (Ω)) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) →
  (∃ π, IsPointOfImage Y S π) ∧ ∀ π π', IsPointOfImage Y S π → IsPointOfImage Y S π' → π = π'

def FixesParameterAndMatchesPoints (Y : PushedValuation X) (t : Fin n) (Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Φ₁.g Y.u = Y.u ∧
  (∀ (S : Subalgebra k (Ω)), (S : Set (Ω)) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) → ∀ π, IsCentredPoint S X.C₂.x π →
    (∀ (f : adjoinTuple (K) ![Y.u]) (f' : S), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → π f' = Y.Q f) →
    (∀ i (f' : S), (f' : Ω) = a i → π f' = a i) →
    ∀ (f : adjoinTuple (K) ![Y.u]), (f : Ω) ∈ X.C₁.R → ∀ f' : S,
      ((f' : Ω) = (FF t).g f → Φ₁.g (Y.Q f) = π f') ∧ ((f' : Ω) = (FF t).g.symm f → Φ₁.g.symm (Y.Q f) = π f')) ∧
  (∀ (Qa : adjoinTuple (adjoinTuple (K) ![Y.u]) a →ₐ[k] Ω),
    (∀ (f : adjoinTuple (K) ![Y.u]) (f' : adjoinTuple (adjoinTuple (K) ![Y.u]) a), (f : Ω) = f' → Qa f' = Y.Q f) →
    (∀ i (f' : adjoinTuple (adjoinTuple (K) ![Y.u]) a), (f' : Ω) = a i → Qa f' = a i) →
    ∀ (f : adjoinTuple (K) ![Y.u]) (h : adjoinTuple (adjoinTuple (K) ![Y.u]) a), (f : Ω) ∈ K →
      (FF t).g f = h → Φ₁.g (Y.Q f) = Qa h)

end

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {p : ℕ} {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem isCompatibleFamily_of_fixesParameterAndMatchesPoints {Y : PushedValuation X} {t : Fin n} {Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)} (h : FixesParameterAndMatchesPoints Y t Φ₁)
    (hg : Φ₁.HasGroupLaw) : IsCompatibleFamily Y t Φ₁ := ⟨h.1, h.2.1, h.2.2, hg⟩
end
end PushedFamilies
end Desingularization.LogResolution.PushedBall
