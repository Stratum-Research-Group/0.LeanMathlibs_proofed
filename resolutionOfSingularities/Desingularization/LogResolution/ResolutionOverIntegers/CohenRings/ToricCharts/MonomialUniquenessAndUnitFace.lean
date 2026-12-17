import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CotangentSpaceToKaehler
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogRegularWeightFiltration
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

def LogRegularMonomialUnique : Prop :=
  ∀ (k K : Type u) [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) [IsLocalRing R] [IsNoetherianRing R]
    {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (y : Fin c → K),
    IsToric Q → (∀ a ∈ Q, unitMonomial e a ∈ R) → (∀ i, y i ∈ R) →
    nonUnitsIn R = spanIn R ({f | ∃ a ∈ Q, a ≠ 0 ∧ f = unitMonomial e a} ∪ Set.range y) →
    ringKrullDim (R ⧸ nonUnitMonomialIdeal R e Q) = (c : WithBot ℕ∞) →
    ringKrullDim R = ((r + c : ℕ) : WithBot ℕ∞) →
    (∀ a₀ ∈ Q, (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) → ∀ m ∈ R, m ≠ 0 → unitMonomial e a₀ ∈ radicalIn R {m} →
      ∃ a ∈ Q, ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e a) ∧
    (∀ a ∈ Q, ∀ b ∈ Q, ∀ u, IsUnitIn R u → unitMonomial e a = u * unitMonomial e b → a = b)

universe w

def ToricChartOfUnitFaceQuotient : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {r rb f c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (pb : (Fin r → ℤ) →+ (Fin rb → ℤ))
    (γ : (Fin r → ℤ) →+ (Fin f → ℤ)) (α : Fin r → ℤ) (S : Type w) [CommRing S] (Tb : ToricChart p (Q.map pb) (f + c) S)
    (u : Fin f → S) (hu : ∀ i, IsUnit (u i)),
    IsToric Q → IsInterior Q α → Function.Bijective (fun x => (pb x, γ x)) →
    (∀ x, pb x = 0 → ∃ a ∈ Q, ∃ b ∈ Q, pb a = 0 ∧ pb b = 0 ∧ x = a - b) →
    (Tb.α : Fin rb → ℤ) = pb α → (∀ i, Tb.y (Fin.castAdd c i) = u i) →
    ∃ T : ToricChart p Q c S, (T.α : Fin r → ℤ) = α ∧
      (∀ q : Q, T.χ (Multiplicative.ofAdd q) =
        Tb.χ (Multiplicative.ofAdd ⟨pb q, AddSubmonoid.mem_map_of_mem pb q.2⟩) *
          ∏ i, (((hu i).unit ^ (γ q i) : Sˣ) : S)) ∧
      (∀ j, T.y j = Tb.y (Fin.natAdd f j)) ∧ T.definingElement = Tb.definingElement

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
