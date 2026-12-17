import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.CycleRationalEquivalenceDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowersDefs
noncomputable section

section

universe u

open MvPolynomial IsLocalRing

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.powSuccSupSpanMulPow {O : Type u} [CommRing O] {c : ℕ} (I : Ideal O) (H : Fin c → O) (e : Fin c → ℕ) (n : ℕ) :
    Ideal O :=
  I ^ (n + 1) ⊔ ⨆ t, Ideal.span {H t} * I ^ (n - e t)

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.ParameterSystemIsQuasiRegular : Prop :=
  ∀ (O : Type u) [CommRing O] [IsRegularLocalRing O] (c : ℕ) (γ : Fin c → O),
    ringKrullDim O = c → (∀ i, γ i ∈ maximalIdeal O) →
    (∃ N : ℕ, maximalIdeal O ^ N ≤ Ideal.span (Set.range γ)) →
    ∀ (n : ℕ) (F : MvPolynomial (Fin c) O), F.IsHomogeneous n →
      eval γ F ∈ Ideal.span (Set.range γ) ^ (n + 1) → ∀ d, coeff d F ∈ Ideal.span (Set.range γ)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowersDefs
