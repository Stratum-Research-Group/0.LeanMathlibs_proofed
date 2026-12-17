import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AdicAmbientComparison.AmbientRing
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift

def ConstantIndependentOfTau : Prop :=
  ∀ (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω)
    (C : LocalUniformization.MonomialChart w K), AlgebraicIndependent k C.parameter → AlgebraicIndependent k (tauConstant w C)

def IsometricValuationRingHomMem : Prop :=
  ∀ (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0), Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselLemma k Ω w →
    ∀ (Lf LL' KK : IntermediateField k Ω) (Cf : LocalUniformization.MonomialChart w Lf) (θf : Ω) (Gf : Polynomial Ω), IsStandard w Cf θf Gf →
      IsClosed w KK → ∀ φ : valuationRing w Lf →ₐ[LocalUniformization.valuationRing k w] valuationRing w LL', (∀ x, w (φ x : Ω) = w (x : Ω)) →
        (∀ x, w ((φ x : Ω) - x) < 1) → (∀ (i : Cf.Index) (t : valuationRing w Lf), (t : Ω) = tauConstant w Cf i → (φ t : Ω) ∈ KK) →
        (∃ θ₀ ∈ KK, w (θ₀ - θf) < 1) → ∀ x, (φ x : Ω) ∈ KK

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift
