import Desingularization.SemistableReduction.StableCharts.StandingHypotheses
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ProductChartPushforward

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {p : ℕ} {K : IntermediateField k Ω} {N n nA : ℕ}
  {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

def IsPointOfHenselization (Y : PushedEmbedding X) (S : Subalgebra k (Ω)) (π : S →ₐ[k] Ω) : Prop :=
  IsCentredPoint S X.C₂.x π ∧
  (∀ (f : adjoinTuple (K) ![Y.u]) (f' : S), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → π f' = Y.Q f) ∧
  (∀ i (f' : S), (f' : Ω) = a i → π f' = a i)

def ExistsUniquePoint (Y : PushedEmbedding X) : Prop := ∀ (S : Subalgebra k (Ω)), (S : Set (Ω)) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) →
  (∃ π, IsPointOfHenselization Y S π) ∧ ∀ π π', IsPointOfHenselization Y S π → IsPointOfHenselization Y S π' → π = π'

def IsCompatibleFamily (Y : PushedEmbedding X) (t : Fin n) (Φ₁ : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Φ₁.g Y.u = Y.u ∧
  (∀ (S : Subalgebra k (Ω)), (S : Set (Ω)) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) → ∀ π, IsCentredPoint S X.C₂.x π →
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
variable {p : ℕ} {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA}

theorem isCompatibleGroupFamily_of_isCompatibleFamily {Y : PushedEmbedding X} {t : Fin n} {Φ₁ : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c)} (h : IsCompatibleFamily Y t Φ₁)
    (hg : Φ₁.IsGroupLaw) : IsCompatibleGroupFamily Y t Φ₁ := ⟨h.1, h.2.1, h.2.2, hg⟩
end
end ProductChartPushforward
end Desingularization.SemistableReduction.FormalFlows
