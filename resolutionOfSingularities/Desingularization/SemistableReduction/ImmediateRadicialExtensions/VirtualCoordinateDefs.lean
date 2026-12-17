import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyDefs

open scoped NNReal TensorProduct
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

variable (k : Type u) [Field k] (p : ℕ)

def ExistsVirtualCoordinates : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Desingularization.IsRankOneFunctionFieldValuation k v → HasBoundedDerivations k v →
  ∀ (n : ℕ) (t : Fin n → K), IsSeparatingTranscendenceBasis k t →
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
  ∀ η : K →ₐ[k] P, (∀ g, ‖η g‖ = v g) →
    (∃ Φ : K →ₐ[k] MvPowerSeries (Fin n) P, Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) ∧
    ∀ Φ : K →ₐ[k] MvPowerSeries (Fin n) P, Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ →
      (∀ Q : K →ₐ[k] P, Desingularization.NonarchimedeanAnalysis.DistLtOne η Q → ∃! a : Fin n → P, (∀ m, ‖a m‖ < 1) ∧ ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h)) ∧
      ∀ a : Fin n → P, (∀ m, ‖a m‖ < 1) → ∃ (Q : K →ₐ[k] P) (Φ' : K →ₐ[k] MvPowerSeries (Fin n) P),
        (∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h)) ∧ Desingularization.NonarchimedeanAnalysis.DistLtOne η Q ∧ Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p Q Φ' ∧
        ∀ h (b : Fin n → P), (∀ m, ‖b m‖ < 1) → Desingularization.NonarchimedeanAnalysis.evalTsum b (Φ' h) = Desingularization.NonarchimedeanAnalysis.evalTsum (a + b) (Φ h)

def ExistsGradedPBasis : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Desingularization.IsRankOneFunctionFieldValuation k v →
    ∃ (n s : ℕ) (t : Fin n → K), IsSeparatingTranscendenceBasis k t ∧ Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s ∧ s ≤ Desingularization.rationalRank v + Desingularization.residueTrdeg k v

noncomputable def distToSubfield {M : Type u} [NormedField M] (a : M) (E : Subfield M) : ℝ := ⨅ c : E, ‖a - c‖

def AdditivePolynomialDistReduction : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] [CharP M p] (K' K1 : Subfield M),
    Desingularization.AbsorbingWords.SphericallyComplete K' → (∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ K', y ^ p ^ e = x) →
  ∀ (j e : ℕ) (u : Fin j → K') (s : Fin e → M) (θ : M) (g : Polynomial M), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u →
    (∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u a : M)) s) → g.Monic →
    (∀ i, g.coeff i ∈ K' ⊔ Subfield.closure (Set.range s) ∧ ‖g.coeff i‖ ≤ 1) → g.eval θ = 0 →
    ‖(Polynomial.derivative g).eval θ‖ = 1 →
    (K1 : Set M) = closure ((K' ⊔ Subfield.closure (insert θ (Set.range s)) : Subfield M) : Set M) →
    (∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) →
  ∀ (N c : ℕ) (d : Fin N → ℕ) (α : Fin N → ℕ → Fin c → M),
    (∀ l i b, α l i b ∈ K1 ∧ ‖α l i b‖ ≤ 1) →
    (∀ x : Fin N → M, ∀ l₀, ∃ b, ‖x l₀‖ ^ p ^ d l₀ ≤ ‖∑ l, α l (d l) b * x l ^ p ^ d l‖) →
  ∀ ξ : Fin N → M, (∀ l, distToSubfield (ξ l) K1 ≤ 1) →
    (∀ b, distToSubfield (∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * ξ l ^ p ^ i) K1 < 1) →
    ∀ l, distToSubfield (ξ l) K1 < 1

end Desingularization.SemistableReduction.AlgClosedValuedFields
