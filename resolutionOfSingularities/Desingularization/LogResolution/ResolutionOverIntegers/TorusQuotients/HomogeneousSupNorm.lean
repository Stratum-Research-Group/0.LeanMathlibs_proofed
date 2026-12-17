import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupOverMovesIndependence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u
variable (k : Type u) [CommRing k]

def ExistsAdmissibleIdealNormEqMaxHomogeneous : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j),
  ∀ R ∈ F.X, ∀ x ∈ R, (∃ d, x ∈ F.G.pc d) → ∀ m : ℕ, 0 < m →
    ∃ J, F.IsAdmissibleIdeal F.X J ∧ ∀ w : LocalSeminorm k K, w.IsCentredAt R → idealNorm F.X J w = max (w.v x) (idealNorm F.X F.π w ^ m)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupOverMovesIndependence
