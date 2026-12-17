import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseOrthonormalFamilies

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
variable (p : ℕ)

def IntegralCoordinateDegreeBound : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (j : ℕ) (u : Fin j → κ),
    (∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, basisMonomial u I * c I ^ p) →
    (∀ c : (Fin j → Fin p) → κ, ∑ I, basisMonomial u I * c I ^ p = 0 → c = 0) →
  ∀ (e f : ℕ) (L : Type u) [Field L] [Algebra (MvPolynomial (Fin e) κ) L] (b : Fin f → L),
    Function.Injective (algebraMap (MvPolynomial (Fin e) κ) L) →
    LinearIndependent (MvPolynomial (Fin e) κ) b →
    (∀ x : L, ∃ (d : MvPolynomial (Fin e) κ) (c : Fin f → MvPolynomial (Fin e) κ), d ≠ 0 ∧
      d • x = ∑ i, c i • b i) →
    ∃ (Δ : MvPolynomial (Fin e) κ) (C : ℕ), Δ ≠ 0 ∧ ∀ (m : ℕ) (x : L) (g : Polynomial (MvPolynomial (Fin e) κ)),
      g.Monic → Polynomial.aeval x g = 0 → (∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * m) →
      ∃ c : Fin f → MvPolynomial (Fin e) κ, (∀ i, (c i).totalDegree ≤ m + C) ∧ Δ • x = ∑ i, c i • b i

def ExistsDenseOrthonormalFamilyOfSeparable : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] [CharP M p] (K' F K1 : Subfield M),
    Desingularization.AbsorbingWords.SphericallyComplete K' → (∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) →
  ∀ (j e : ℕ) (u : Fin j → K') (s : Fin e → M) (θ : M), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u →
    (∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖) →
    (∀ i, ‖s i‖ ≤ 1) → IsSeparable (K' ⊔ Subfield.closure (Set.range s) : Subfield M) θ →
    F = K' ⊔ Subfield.closure (insert θ (Set.range s)) → (K1 : Set M) = closure (F : Set M) →
    ∃ (r : ℕ) (β : Fin r → M), (∀ i, β i ∈ F) ∧ IsDenseOrthonormalFamily K' K1 s β

end Desingularization.SemistableReduction.AlgClosedValuedFields
