import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def IsClosedForValuation (S : Set Ω) : Prop := ∀ f, (∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ S, w (f - g) < ε) → f ∈ S

noncomputable def infDist (a : Ω) (S : Set Ω) : ℝ≥0 := ⨅ c : S, w (a - c)

def IsTriviallyValued (κ : Subfield Ω) : Prop := ∀ a : κ, (a : Ω) ≠ 0 → w a = 1

def SameRatRankResTrdeg {κ κ' : Subfield Ω} (L : IntermediateField κ Ω) (l : IntermediateField κ' Ω) : Prop :=
  Desingularization.rationalRank (Desingularization.restrict w l) = Desingularization.rationalRank (Desingularization.restrict w L) ∧ Desingularization.residueTrdeg κ' (Desingularization.restrict w l) = Desingularization.residueTrdeg κ (Desingularization.restrict w L)
end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

noncomputable def powerSeriesCoeff (θ : K →+* PowerSeries K) (m : ℕ) (g : K) : K := PowerSeries.coeff m (θ g)

noncomputable def gaussNorm (θ : K →+* PowerSeries K) (ρ : ℝ≥0) (g : K) : ℝ≥0 := ⨆ m, v (powerSeriesCoeff θ m g) * ρ ^ m

def IsConstantTermDominant (θ : K →+* PowerSeries K) (ρ : ℝ≥0) (g : K) : Prop :=
  g ≠ 0 ∧ ∀ m, 0 < m → v (powerSeriesCoeff θ m g) * ρ ^ m < v g

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
