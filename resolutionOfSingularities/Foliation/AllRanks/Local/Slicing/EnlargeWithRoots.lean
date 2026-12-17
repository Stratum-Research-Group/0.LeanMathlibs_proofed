import Foliation.AllRanks.Local.Slicing.Defs

universe u

namespace Foliation.AllRanks.Local.Slicing

open Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsEnlargementWithRoots : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ), D.IsValidWithoutDensity n ρ → D.StandingConventions →
  ∀ C : RationalChart D, C.IsOfRationalType → C.IsFreeStronglyGood →
  ∀ (N : ℕ), 0 < N → ∀ (s : Finset E), (∀ w ∈ s, IsUnitIn C.R w) →
    ∃ C₂ : RationalChart D, IsFiniteResidueEnlargement C C₂ ∧ C₂.IsOfRationalType ∧ C₂.IsFreeStronglyGood ∧ ∀ w ∈ s, ∀ z : E, z ^ N = w → z ∈ C₂.R

end Foliation.AllRanks.Local.Slicing
