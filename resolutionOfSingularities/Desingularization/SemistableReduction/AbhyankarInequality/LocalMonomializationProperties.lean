import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions
open Desingularization.SemistableReduction.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def TypeFourPointApprox : Prop :=
  ∀ (C : IntermediateField k Ω) (T : Ω), IsAlgClosed C → IsTypeFourPoint w C T →
    (∀ s : ℝ≥0, LocalMonomialization.infDist w T C < s → ∃ c ∈ C, w (T - c) < s) ∧
    (∀ G : Polynomial Ω, G ≠ 0 → (∀ i, G.coeff i ∈ C) → ∃ s : ℝ≥0, LocalMonomialization.infDist w T C < s ∧
      ∀ c ∈ C, w (T - c) < s → w (G.eval c - G.eval T) < w (G.eval T)) ∧
    (∀ a ∈ Desingularization.henselization w (C ⊔ k⟮T⟯), ∀ ε : ℝ≥0, 0 < ε → ∃ G : Polynomial Ω, (∀ i, G.coeff i ∈ C) ∧
      w (a - G.eval T) < ε) ∧
    (∀ a ∈ Desingularization.henselization w (C ⊔ k⟮T⟯), a ≠ 0 → ∃ c ∈ C, w (a - c) < w a)

def ArtinSchreierReductionAtCenter : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharP C p] (P : Polynomial C),
    ∃ (N J : ℕ) (b : ℕ → C → C) (B : ℕ → Polynomial C),
      (∀ i c, b i c ^ p ^ J = (B i).eval c) ∧ (∀ i c, (p ∣ i ∨ N < i) → b i c = 0) ∧
      (∀ c, ∃ R : Polynomial C,
        P = (∑ i ∈ Finset.range (N + 1), Polynomial.C (b i c) * (X - Polynomial.C c) ^ i) + R ^ p - R) ∧
      ∀ c c', ∃ ρ : ℕ → C, b 1 c' = ∑ j ∈ Finset.range (J + 1), ρ j ∧ ∀ j, ρ j ^ p ^ j =
        (hasseDeriv (p ^ j)
          (∑ i ∈ Finset.range (N + 1), Polynomial.C (b i c) * (X - Polynomial.C c) ^ i)).eval c'

def SeparableExtTypeFourClosed : Prop :=
  ∀ (C F : IntermediateField k Ω) (T : Ω) (s : Finset Ω), IsAlgClosed C → IsTypeFourPoint w C T →
    (F : Set Ω) = Desingularization.henselization w (C ⊔ k⟮T⟯) → (∀ a ∈ s, IsSeparable F a) →
    ∃ T₁ : Ω, IsTypeFourPoint w C T₁ ∧
      ((F ⊔ adjoin k (↑s : Set Ω) : IntermediateField k Ω) : Set Ω) = Desingularization.henselization w (C ⊔ k⟮T₁⟯)

def ExistsTraceOneIsometricGalois : Prop :=
  ∀ (C H M : IntermediateField k Ω) (S : Finset Ω), IsAlgClosed C → IsConjugateIsometric w H → M = H ⊔ C →
    (∀ a ∈ C, IsSeparable (C ⊓ H : IntermediateField k Ω) a) → (∀ a ∈ C ⊓ H, ∃ b ∈ C ⊓ H, b ^ p = a) →
    (↑S : Set Ω) ⊆ M →
    ∃ (n : ℕ) (σ : Fin n → (M ≃ₐ[k] M)), (∀ i (a : M), (a : Ω) ∈ H → σ i a = a) ∧
      (∀ i (a : M), w (σ i a : Ω) = w (a : Ω)) ∧ (∀ i (a : M), (σ i a : Ω) ∈ C ↔ (a : Ω) ∈ C) ∧
      ∀ η : ℝ≥0, 1 < η → ∃ α : M, (α : Ω) ∈ C ∧ w (α : Ω) ≤ η ∧ ∑ i, σ i α = 1 ∧
        ∀ a : M, (a : Ω) ∈ S → ((∑ i, σ i (α * a) : M) : Ω) ∈ H

variable {k Ω} in
def IsTermSystem (κ : IntermediateField k Ω) (T : Set Ω) : Prop :=
  (∀ c ∈ κ, c ≠ 0 → w c = 1 ∧ c ∈ T) ∧ (0 : Ω) ∉ T ∧ (∀ s ∈ T, ∀ t ∈ T, s * t ∈ T) ∧
    (∀ t ∈ T, t⁻¹ ∈ T) ∧ ∀ t ∈ T, w t = 1 → t ∈ κ

variable {k Ω} in
def HasLeadingTerms (T : Set Ω) (L : IntermediateField k Ω) : Prop := ∀ a ∈ L, a ≠ 0 → ∃ t ∈ T, w (a - t) < w a

def BestApproxInTermSpan : Prop :=
  ∀ (κ₀ κ L : IntermediateField k Ω) (T₀ T : Set Ω), IsTermSystem w κ₀ T₀ → IsTermSystem w κ T → T₀ ⊆ T →
    T₀ ⊆ (L : Set Ω) → HasLeadingTerms w T₀ L → ∀ a ∈ Submodule.span L T,
      ∃ l ∈ L, a = l ∨ ∃ t ∈ T, t ∉ T₀ ∧ w (a - l - t) < w t

def TermSumsDense : Prop :=
  ∀ (κ E : IntermediateField k Ω) (T : Set Ω), IsTermSystem w κ T → (E : Set Ω) = Desingularization.henselization w (adjoin k T) →
    HasLeadingTerms w T E ∧ ∀ a ∈ E, ∀ ε : ℝ≥0, 0 < ε → ∃ s : Finset Ω, (↑s : Set Ω) ⊆ T ∧
      (∀ t ∈ s, ∀ t' ∈ s, w t = w t' → t = t') ∧ w (a - ∑ t ∈ s, t) < ε

def NoImmediateArtinSchreierExt : Prop :=
  ∀ (κ E L : IntermediateField k Ω) (T : Set Ω) (δ : ℝ≥0 → ℕ), IsTermSystem w κ T →
    (E : Set Ω) = Desingularization.henselization w (adjoin k T) → (∀ c ∈ κ, ∃ d ∈ κ, d ^ p - d = c) →
    (∀ t ∈ T, w t ≠ 1 → δ (w t) < δ (w t ^ p)) → E ≤ L → HasLeadingTerms w T L →
    ∀ y ∈ L, y ^ p - y ∈ E → y ∈ E

variable {k Ω} in
def monomialTerms (κ : IntermediateField k Ω) {r : ℕ} (x : Fin r → Ω) : Set Ω :=
  {t | ∃ c ∈ κ, c ≠ 0 ∧ ∃ a : Fin r → ℤ, t = c * ∏ i, x i ^ a i}

def CorankZeroCoeffFieldValueBasis : Prop :=
  ∀ K : IntermediateField k Ω, Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w K) → ¬ HasPosCorank w K →
    ∃ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω), (∀ i, x i ∈ K) ∧ Desingularization.MultiplicativelyIndependentValues w x ∧ (∀ l, W l ∈ K) ∧
      θ ∈ Desingularization.henselization w K ∧ IsSeparable (adjoin k (Set.range W)) θ ∧
      (∀ c ∈ adjoin k (insert θ (Set.range W)), c ≠ 0 → w c = 1) ∧
      HasLeadingTerms w (monomialTerms (adjoin k (insert θ (Set.range W))) x) K ∧
      ∀ a ∈ K, IsIntegral (adjoin k (Set.range x ∪ Set.range W)) a

def NoImmediateSeparableExt : Prop :=
  ∀ (κ₀ F L : IntermediateField k Ω) (r : ℕ) (x : Fin r → Ω), Desingularization.MultiplicativelyIndependentValues w x → (∀ c ∈ κ₀, c ≠ 0 → w c = 1) →
    (F : Set Ω) = Desingularization.henselization w (κ₀ ⊔ adjoin k (Set.range x)) → F ≤ L → HasLeadingTerms w (monomialTerms κ₀ x) L →
    (∀ a ∈ L, IsSeparable F a) → L = F

def NoImmediatePurelyInseparableExt : Prop :=
  ∀ (κ₀ F L : IntermediateField k Ω) (r : ℕ) (x : Fin r → Ω), Desingularization.MultiplicativelyIndependentValues w x → (∀ c ∈ κ₀, c ≠ 0 → w c = 1) →
    (F : Set Ω) = Desingularization.henselization w (κ₀ ⊔ adjoin k (Set.range x)) → F ≤ L → HasLeadingTerms w (monomialTerms κ₀ x) L →
    ∀ z ∈ L, z ^ p ∈ F → z ∈ F

def LocalMonomializationMonomialValuation : Prop :=
  ∀ (κ₀ : IntermediateField k Ω) (r : ℕ) (x : Fin r → Ω), Desingularization.MultiplicativelyIndependentValues w x → (∀ c ∈ κ₀, c ≠ 0 → w c = 1) →
    Algebra.EssFiniteType k κ₀ → HasLocalMonomialization w (κ₀ ⊔ adjoin k (Set.range x))

end Desingularization.SemistableReduction.ImmediateExtensions
