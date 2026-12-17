import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes

def IndexDecreaseOfBoxPoint : Prop := ∀ (r : ℕ) (ρ : Finset (RatVec r)) (Nn : AddSubgroup (RatVec r)) (θ : RatVec r → ℚ) (b μ : RatVec r),
  IsLinearIndep ρ → intSpan ρ ≤ Nn → (∀ p ∈ Nn, p ∈ ratSpan ρ) → (intSpan ρ).relIndex Nn ≠ 0 →
  (∀ a, 0 ≤ θ a ∧ θ a < 1) → b ∈ ρ → 0 < θ b → μ = ∑ a ∈ ρ, θ a • a → μ ∈ Nn →
  μ ∉ ρ.erase b ∧ IsLinearIndep (insert μ (ρ.erase b)) ∧ ratSpan (insert μ (ρ.erase b)) = ratSpan ρ ∧
    (intSpan (insert μ (ρ.erase b))).relIndex Nn ≠ 0 ∧
    (intSpan (insert μ (ρ.erase b))).relIndex Nn < (intSpan ρ).relIndex Nn

def sumSqDiff (N : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ t' ∈ Finset.range (N + 1), ∑ t ∈ Finset.range t', (s t' - s t) ^ 2

def MidpointQuadraticDecrease : Prop := ∀ (N : ℕ) (s s' : ℕ → ℤ),
  (∀ t, (s t + s' t) / 2 + (s t + s' t + 1) / 2 = s t + s' t) ∧
  ((∃ t ≤ N, ∃ t' ≤ N, 2 ≤ |(s' t' - s t') - (s' t - s t)|) →
    sumSqDiff N (fun t => (s t + s' t) / 2) + sumSqDiff N (fun t => (s t + s' t + 1) / 2) < sumSqDiff N s + sumSqDiff N s')

end Desingularization.SemistableReduction.RationalConeComplexes
