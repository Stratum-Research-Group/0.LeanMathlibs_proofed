import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
variable (p : ℕ)

def AdditivePolynomialDistReductionEqualDegree : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] [CharP M p] (K' K1 : Subfield M),
    Desingularization.AbsorbingWords.SphericallyComplete K' → (∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ K', y ^ p ^ e = x) →
  ∀ (j e : ℕ) (u : Fin j → K') (s : Fin e → M) (θ : M) (g : Polynomial M), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u →
    (∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u a : M)) s) → g.Monic →
    (∀ i, g.coeff i ∈ K' ⊔ Subfield.closure (Set.range s) ∧ ‖g.coeff i‖ ≤ 1) → g.eval θ = 0 →
    ‖(Polynomial.derivative g).eval θ‖ = 1 →
    (K1 : Set M) = closure ((K' ⊔ Subfield.closure (insert θ (Set.range s)) : Subfield M) : Set M) →
    (∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) →
  ∀ (N c : ℕ) (d : ℕ) (α : Fin N → ℕ → Fin c → M),
    (∀ l i b, α l i b ∈ K1 ∧ ‖α l i b‖ ≤ 1) →
    (∀ x : Fin N → M, ∀ l₀, ∃ b, ‖x l₀‖ ^ p ^ d ≤ ‖∑ l, α l d b * x l ^ p ^ d‖) →
  ∀ ξ : Fin N → M, (∀ l, distToSubfield (ξ l) K1 ≤ 1) →
    (∀ b, distToSubfield (∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * ξ l ^ p ^ i) K1 < 1) →
    ∀ l, distToSubfield (ξ l) K1 < 1

def PolynomialSolutionLatticeFG : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (j : ℕ) (u : Fin j → κ),
    (∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, basisMonomial u I * c I ^ p) →
    (∀ c : (Fin j → Fin p) → κ, ∑ I, basisMonomial u I * c I ^ p = 0 → c = 0) →
  ∀ (e N M d : ℕ) (F : Type u) [Field F] [Algebra (MvPolynomial (Fin e) κ) F]
    [IsFractionRing (MvPolynomial (Fin e) κ) F] (A : Fin N → Fin M → F),
    (∀ y : Fin N → F, (∀ b, ∑ a, A a b * y a ^ p ^ d = 0) → y = 0) →
    ∃ (Δ : MvPolynomial (Fin e) κ) (C t : ℕ) (lam : Fin t → Fin N → MvPolynomial (Fin e) κ)
      (lev : Fin t → ℕ) (π : Fin t → Fin M → MvPolynomial (Fin e) κ), Δ ≠ 0 ∧
      (∀ i b, ∑ a, A a b * (algebraMap _ F (lam i a) / algebraMap _ F Δ) ^ p ^ d = algebraMap _ F (π i b) ∧
        (π i b).totalDegree ≤ p ^ d * lev i) ∧
      (∀ i a, (lam i a).totalDegree ≤ lev i + C) ∧
      ∀ (m : ℕ) (y : Fin N → F) (z : Fin M → MvPolynomial (Fin e) κ),
        (∀ b, ∑ a, A a b * y a ^ p ^ d = algebraMap _ F (z b)) → (∀ b, (z b).totalDegree ≤ p ^ d * m) →
        ∃ f : Fin t → MvPolynomial (Fin e) κ, (∀ i, f i ≠ 0 → (f i).totalDegree + lev i ≤ m) ∧
          ∀ a, y a = ∑ i, algebraMap _ F (f i) * (algebraMap _ F (lam i a) / algebraMap _ F Δ)

end Desingularization.SemistableReduction.AlgClosedValuedFields
