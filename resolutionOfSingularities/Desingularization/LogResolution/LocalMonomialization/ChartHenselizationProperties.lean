import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalMonomialization

def PerronPositiveBasis : Prop :=
  ∀ (r : ℕ) (g : Fin r → ℝ), LinearIndependent ℤ g → ∀ S : Finset (Fin r → ℤ),
    (∀ a ∈ S, 0 < ∑ i, (a i : ℝ) * g i) →
    ∃ b : Module.Basis (Fin r) ℤ (Fin r → ℤ), (∀ j, 0 < ∑ i, (b j i : ℝ) * g i) ∧
      ∀ a ∈ S, ∀ j, 0 < b.repr a j

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def HasAffineModel (κ : Subfield Ω) (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) : Prop := ∃ A, IsAffineModel κ w K A

def HasPDegree (K : IntermediateField k Ω) (n : ℕ) : Prop := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) K n

def IsResidueIntegral (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) (R : Subalgebra k Ω) : Prop :=
  ∀ f ∈ K, w f ≤ 1 → ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval f) < 1

def IsCompleteValuation {F : Type u} [Field F] (v : Valuation F ℝ≥0) : Prop :=
  ∀ a : ℕ → F, (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, v (a m - a n) < ε) →
    ∃ x : F, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, v (a n - x) < ε
end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def AbhyankarInequality : Prop :=
  ∀ K : IntermediateField k Ω, Algebra.EssFiniteType k K → (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) →
    BddAbove {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x} ∧
    BddAbove {m | ∃ W : Fin m → K, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) W} ∧
    ((Desingularization.rationalRank (Desingularization.restrict w K) + Desingularization.residueTrdeg k (Desingularization.restrict w K) : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg k K

def ChartNormalMonomialProperties : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K),
    (∀ f ∈ K, IsIntegral C.R f → f ∈ C.R) ∧
    (∀ a : Fin C.r → ℤ, (∏ i, C.x i ^ a i) ∈ C.R → ∀ i, 0 ≤ a i) ∧
    (∀ f ∈ C.R, ∀ g ∈ C.R, C.IsMonomial (f * g) → C.IsMonomial f) ∧ ∃ d, C.IsDualDerivations d

def LocalMonomializationOneModelDirected : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω), (∀ A₀, IsAffineModel κ w K A₀ →
    (∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) → ∃ C : ValuationChart w K, C.HasMonomialDenominators A₀ ∧ ∀ ψ ∈ Ψ, C.IsMonomial ψ) → HasLocalMonomialization κ w K) ∧
  (HasLocalMonomialization κ w K → ∀ C₁ C₂ : ValuationChart w K, C₁.IsCenterOfFiniteType κ → C₂.IsCenterOfFiniteType κ → ∃ C : ValuationChart w K, C.IsCenterOfFiniteType κ ∧ C₁.IsDominatedBy C ∧ C₂.IsDominatedBy C)

def GaussExtLocalMonomialization : Prop := ∀ κg : Subfield Ω,
  ∀ (K : IntermediateField k Ω) (a : Ω), HasAffineModel κg w K → IsGaussVariable w K a → HasLocalMonomialization κg w K →
    HasLocalMonomialization κg w (K ⊔ k⟮a⟯) ∧ (IsFull w K → IsFull w (K ⊔ k⟮a⟯))

def GaussExtGroundMonomializationFull : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (a : Ω), HasAffineModel κ w K → IsGaussVariable w K a →
  HasAffineModel κ w (K ⊔ k⟮a⟯) ∧ (HasLocalMonomialization κ w K → HasLocalMonomialization κ w (K ⊔ k⟮a⟯)) ∧ (IsFull w K ↔ IsFull w (K ⊔ k⟮a⟯))

def PowerApproximationOfStableDiscs : Prop :=
  ∀ (E : IntermediateField k Ω) (T τ : Ω), HasIsometricConjugates w E → IsIntegral E τ →
    (∀ τ', aeval τ' (minpoly E τ) = 0 → w (T - τ') < valDist w T E) →
    ∃ j : ℕ, 0 < j ∧ p ^ j ≤ (minpoly E τ).natDegree ∧ ∃ a ∈ E, w (T ^ p ^ j - a) < valDist w T E ^ p ^ j

def PurelyInsepDistBound : Prop :=
  ∀ (E : IntermediateField k Ω) (z τ : Ω), z ^ p ∈ E → z ∉ E → IsIntegral E τ →
    (minpoly E τ).natDegree < p →
    valDist w z E ≤ w (z - τ) ∧ ((∀ c ∈ E, w (z - c) ≠ valDist w z E) → valDist w z E < w (z - τ))

end Desingularization.LogResolution.LocalMonomialization
