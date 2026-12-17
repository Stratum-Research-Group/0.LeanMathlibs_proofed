import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
open scoped NNReal TensorProduct
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

variable (k : Type u) [Field k] (p : ℕ)

def InitialDatum : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsValuedFunctionFieldOverGround k v → IsBroad k v →
  ∀ (n : ℕ) (t : Fin n → K), IsSeparatingBasis k t →
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], LargeAction k P →
  ∀ η : K →ₐ[k] P, (∀ g, ‖η g‖ = v g) →
    (∃ Φ : K →ₐ[k] MvPowerSeries (Fin n) P, IsValuationCompatible p η Φ) ∧
    ∀ Φ : K →ₐ[k] MvPowerSeries (Fin n) P, IsValuationCompatible p η Φ →
      (∀ Q : K →ₐ[k] P, IsNear η Q → ∃! a : Fin n → P, (∀ m, ‖a m‖ < 1) ∧ ∀ h, Q h = evalAt a (Φ h)) ∧
      ∀ a : Fin n → P, (∀ m, ‖a m‖ < 1) → ∃ (Q : K →ₐ[k] P) (Φ' : K →ₐ[k] MvPowerSeries (Fin n) P),
        (∀ h, Q h = evalAt a (Φ h)) ∧ IsNear η Q ∧ IsValuationCompatible p Q Φ' ∧
        ∀ h (b : Fin n → P), (∀ m, ‖b m‖ < 1) → evalAt b (Φ' h) = evalAt (a + b) (Φ h)

def GradedExistence : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsValuedFunctionFieldOverGround k v →
    ∃ (n s : ℕ) (t : Fin n → K), IsSeparatingBasis k t ∧ gradedBasis v p t s ∧ s ≤ rationalRank k v + residueTranscendenceDegree k v

noncomputable def differential {M : Type u} [NormedField M] (a : M) (E : Subfield M) : ℝ := ⨅ c : E, ‖a - c‖

def WindowCondition : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] [CharP M p] (K' K1 : Subfield M),
    Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K' → (∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ K', y ^ p ^ e = x) →
  ∀ (j e : ℕ) (u : Fin j → K') (s : Fin e → M) (θ : M) (g : Polynomial M), IsOrthogonalBasis p u →
    (∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖) →
    IsOrthogonalBasis p (Sum.elim (fun a => (u a : M)) s) → g.Monic →
    (∀ i, g.coeff i ∈ K' ⊔ Subfield.closure (Set.range s) ∧ ‖g.coeff i‖ ≤ 1) → g.eval θ = 0 →
    ‖(Polynomial.derivative g).eval θ‖ = 1 →
    (K1 : Set M) = closure ((K' ⊔ Subfield.closure (insert θ (Set.range s)) : Subfield M) : Set M) →
    (∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) →
  ∀ (N c : ℕ) (d : Fin N → ℕ) (α : Fin N → ℕ → Fin c → M),
    (∀ l i b, α l i b ∈ K1 ∧ ‖α l i b‖ ≤ 1) →
    (∀ x : Fin N → M, ∀ l₀, ∃ b, ‖x l₀‖ ^ p ^ d l₀ ≤ ‖∑ l, α l (d l) b * x l ^ p ^ d l‖) →
  ∀ ξ : Fin N → M, (∀ l, differential (ξ l) K1 ≤ 1) →
    (∀ b, differential (∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * ξ l ^ p ^ i) K1 < 1) →
    ∀ l, differential (ξ l) K1 < 1

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
