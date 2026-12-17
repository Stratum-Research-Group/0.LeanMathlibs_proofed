import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable (Λ : Type u) [CommRing Λ]

def ExistsSmallerZariskiChart : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] (p : ℕ) [Fact p.Prime] (π : IdealSheaf Λ K) (U : PointSpace Λ K)
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (R : Subalgebra Λ K) (T : Set K), R ∈ spec c.A → T.Finite → T ⊆ R →
    ∃ c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U, R ∈ spec c'.A ∧ T ⊆ c'.A

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
