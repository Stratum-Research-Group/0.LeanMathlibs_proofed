import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AdditivePolynomialDistanceReduction
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CompleteAlgClosedConnectedness

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
variable (p : ℕ)

def IsDenseOrthonormalFamily {M : Type u} [NormedField M] (K' K1 : Subfield M) {e r : ℕ} (s : Fin e → M)
    (β : Fin r → M) : Prop :=
  (∀ i, β i ∈ K1 ∧ ‖β i‖ ≤ 1) ∧
  (∀ a : Fin r → MvPolynomial (Fin e) K', ∀ i I,
    ‖(((a i).coeff I : K') : M)‖ ≤ ‖∑ i', β i' * MvPolynomial.aeval s (a i')‖) ∧
  ∀ x ∈ K1, ∀ ε : ℝ, 0 < ε → ∃ (a : Fin r → MvPolynomial (Fin e) K') (h : MvPolynomial (Fin e) K'),
    ‖MvPolynomial.aeval s h‖ = 1 ∧
    ‖x - ∑ i, β i * MvPolynomial.aeval s (a i) / MvPolynomial.aeval s h‖ < ε

def ExistsDenseOrthonormalFamilyOfSimpleRoot : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] (K' K1 : Subfield M) (e : ℕ) (s : Fin e → M)
    (θ : M) (g : Polynomial M),
    (∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖) →
    (∀ i, ‖s i‖ ≤ 1) → g.Monic →
    (∀ i, g.coeff i ∈ K' ⊔ Subfield.closure (Set.range s) ∧ ‖g.coeff i‖ ≤ 1) → g.eval θ = 0 →
    ‖(Polynomial.derivative g).eval θ‖ = 1 →
    (K1 : Set M) = closure ((K' ⊔ Subfield.closure (insert θ (Set.range s)) : Subfield M) : Set M) →
    ∃ (r : ℕ) (β : Fin r → M), IsDenseOrthonormalFamily K' K1 s β

def ExistsBestApproximation : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] (K' : Subfield M), Desingularization.AbsorbingWords.SphericallyComplete K' →
    ∀ (N t : ℕ) (v : Fin t → Fin N → M) (ξ : Fin N → M), ∃ c : Fin t → K',
      ∀ c' : Fin t → K', ‖ξ - ∑ i, (c i : M) • v i‖ ≤ ‖ξ - ∑ i, (c' i : M) • v i‖

def AdditivePolynomialDistReductionOfOrthonormal : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] [CharP M p] (K' K1 : Subfield M),
    Desingularization.AbsorbingWords.SphericallyComplete K' → (∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) → K' ≤ K1 →
  ∀ (j e r : ℕ) (u : Fin j → K') (s : Fin e → M) (β : Fin r → M), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u →
    (∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖) →
    (∀ i, s i ∈ K1 ∧ ‖s i‖ ≤ 1) → IsDenseOrthonormalFamily K' K1 s β →
    (∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) →
  ∀ (N c : ℕ) (d : ℕ) (α : Fin N → ℕ → Fin c → M),
    (∀ l i b, α l i b ∈ K1 ∧ ‖α l i b‖ ≤ 1) →
    (∀ x : Fin N → M, ∀ l₀, ∃ b, ‖x l₀‖ ^ p ^ d ≤ ‖∑ l, α l d b * x l ^ p ^ d‖) →
  ∀ ξ : Fin N → M, (∀ l, distToSubfield (ξ l) K1 ≤ 1) →
    (∀ b, distToSubfield (∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * ξ l ^ p ^ i) K1 < 1) →
    ∀ l, distToSubfield (ξ l) K1 < 1

def ConnAtOfSimpleAlgebraic : Prop :=
  ∀ (C N : Type u) [NormedField C] [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N] (a : N),
    IsCompleteAlgClosedBase p C → (Desingularization.AbsorbingWords.SphericallyComplete C ∨ ∀ x : N, x ≠ 0 → ∃ c : C, ‖x - algebraMap C N c‖ < ‖x‖) →
    (∀ x : N, IsAlgebraic (IntermediateField.adjoin C {a}) x) → IsConnectedTensorSpectrum C N

def ExistsMaximalImmediateExtension : Prop :=
  ∀ (C : Type u) [NormedField C] [IsUltrametricDist C], ∃ (M : Type u) (_ : NormedField M)
    (_ : IsUltrametricDist M) (_ : NormedAlgebra C M), Desingularization.AbsorbingWords.SphericallyComplete M ∧
    ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - algebraMap C M c‖ < ‖x‖

end Desingularization.SemistableReduction.AlgClosedValuedFields
