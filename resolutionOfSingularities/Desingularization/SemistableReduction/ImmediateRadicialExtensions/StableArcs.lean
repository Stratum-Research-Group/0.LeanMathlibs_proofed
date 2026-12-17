import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyDefs
import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs

open scoped NNReal
open Filter

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

noncomputable def arcPoint (φ : K →ₐ[k] PowerSeries P) (b : P) (g : K) : P :=
  ∑' m : ℕ, PowerSeries.coeff m (φ g) * b ^ m

structure IsConvergentArc (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ) : Prop where
  pos : 0 < Λ
  const : ∀ g, PowerSeries.coeff 0 (φ g) = η g
  conv : ∀ g, Tendsto (fun m => ‖PowerSeries.coeff m (φ g)‖ * Λ ^ m) atTop (nhds 0)
  coeff_mul_pow_degree_lt : ∀ g, g ≠ 0 → ∀ m, 0 < m → ‖PowerSeries.coeff m (φ g)‖ * Λ ^ m < ‖η g‖

def IsNonNullArc (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ) : Prop :=
  ∃ b : P, ‖b‖ ≤ Λ ∧ ¬ Desingularization.NonarchimedeanAnalysis.DistLtOne (fun g => η g) (arcPoint φ b)

def IsGaussPair (η : K →ₐ[k] P) (Λ : ℝ) (b b'' : P) : Prop :=
  ‖b‖ = Λ ∧ ‖b''‖ = Λ ∧ ∀ (N : ℕ) (a : Fin N → Fin N → K) (m l : Fin N),
    ‖η (a m l)‖ * Λ ^ ((m : ℕ) + l) ≤ ‖∑ m', ∑ l', η (a m' l') * b ^ (m' : ℕ) * b'' ^ (l' : ℕ)‖

def HasGroupLawAtGenericPair (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ) : Prop :=
  ∃ (b b'' : P) (g : P ≃ₐ[k] P), IsGaussPair η Λ b b'' ∧ (∀ x, ‖g x‖ = ‖x‖) ∧
    (∀ h, g (η h) = arcPoint φ b h) ∧
    Desingularization.NonarchimedeanAnalysis.DistLtOne (arcPoint φ (b + b'')) (fun h => g (arcPoint φ (g.symm b'') h))

def ArcCoeffsNear (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ) (M : Set P) : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ g m, 0 < m → ∃ a ∈ M, ‖PowerSeries.coeff m (φ g) - a‖ * Λ ^ m ≤ c * ‖η g‖

def IsIsometryFixing (M : Set P) (h : P ≃ₐ[k] P) : Prop := (∀ x, ‖h x‖ = ‖x‖) ∧ ∀ x ∈ M, h x = x

def ArcCoeffsMovedLe (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ) (h : P ≃ₐ[k] P) (c : ℝ) : Prop :=
  ∀ g m, ‖h (PowerSeries.coeff m (φ g)) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c * ‖η g‖
end

def HasTensorNorm {E : Type u} [NormedField E] (A M N : Subfield E) : Prop :=
  ∀ (r : ℕ) (x y : Fin r → E), (∀ s, x s ∈ M) → (∀ s, y s ∈ N) → ∀ c : ℝ, 1 < c →
    ∃ (r' : ℕ) (y' : Fin r' → E) (a : Fin r → Fin r' → E), (∀ s, y' s ∈ N) ∧ (∀ s s', a s s' ∈ A) ∧
      (∀ s, ‖y s - ∑ s', a s s' * y' s'‖ * ‖x s‖ ≤ c * ‖∑ s, x s * y s‖) ∧
      ∀ s', ‖∑ s, a s s' * x s‖ * ‖y' s'‖ ≤ c * ‖∑ s, x s * y s‖

def iterateFrobeniusImage {E : Type u} [Field E] (p N : ℕ) [Fact p.Prime] [CharP E p] (M : Subfield E) : Subfield E :=
  M.map (iterateFrobenius E p N)

variable (k : Type u) [Field k] (p : ℕ)

def ExistsFamilyOfArc : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Desingularization.IsRankOneFunctionFieldValuation k v → HasBoundedDerivations k v →
    ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    ∀ (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ), (∀ g, ‖η g‖ = v g) → IsConvergentArc η φ Λ →
      ArcCoeffsNear η φ Λ (Set.range η) → IsNonNullArc η φ Λ → HasGroupLawAtGenericPair η φ Λ → HasPolynomialFamily k v

def AlmostInvariantNearPerfectClosure : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    ∀ (M : IntermediateField k P) (τ : P) (r r' : ℝ), r < r' →
      (∀ h : P ≃ₐ[k] P, IsIsometryFixing (M : Set P) h → ‖h τ - τ‖ ≤ r) →
      ∃ (a : P) (e : ℕ), a ^ p ^ e ∈ M ∧ ‖τ - a‖ ≤ r'

def DistPerfectClosureTensorEq : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Fact p.Prime] [CharP P p]
    (L F N : Subfield P) (a : ℕ), L ≤ F → F ≤ N → iterateFrobeniusImage p a F ≤ L →
    (∀ D, HasTensorNorm (iterateFrobeniusImage p D F) F (iterateFrobeniusImage p D N)) →
    ∀ (c y : P) (e : ℕ) (r r' : ℝ), c ^ p ^ e ∈ F → y ∈ L ⊔ iterateFrobeniusImage p a N → ‖c - y‖ ≤ r → r < r' →
      ∃ x ∈ L, ‖c - x‖ ≤ r'

def HasUncountableResidueTranscendence {k P : Type u} [Field k] [NormedField P] [Algebra k P] (M : Set P) : Prop :=
  ∃ S : Set P, ¬ S.Countable ∧ ∀ (r : ℕ) (z : Fin r → P), Function.Injective z → (∀ s, z s ∈ S) →
    ∀ G : MvPolynomial (Fin r) P, (∀ I, G.coeff I ∈ IntermediateField.adjoin k M) →
      ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval z G‖

end Desingularization.SemistableReduction.AlgClosedValuedFields
