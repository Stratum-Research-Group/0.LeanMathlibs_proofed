import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocallyToricChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricFormPreservation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

variable (k : Type u) [CommRing k]

def BaseChangedToricChartIsLocallyToric : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (A : Subalgebra k K) (p : ℕ)
  {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A Q e α →
  ∀ (l : ℕ) (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] [FaithfulSMul k K'] (t : Fin l → K'ˣ),
  AlgebraicIndependent K (fun i => (t i : K')) → IntermediateField.adjoin K (Set.range fun i => (t i : K')) = ⊤ →
  ∀ Q' : AddSubmonoid (Fin (r + l) → ℤ), IsToric Q' → (∀ q ∈ Q, Fin.append q 0 ∈ Q') →
  IsInterior Q' (Fin.append α 0) →
  ∀ e' : Fin (r + l) → K'ˣ, e' = Fin.append (fun i => Units.map (algebraMap K K' : K →* K') (e i)) t →
  ∀ A' : Subalgebra k K', A' = Algebra.adjoin k ((mapToExtensionField (K' := K') A : Set K') ∪ {f | ∃ q ∈ Q', f = unitMonomial e' q}) →
  ∀ (π' : IdealSheaf k K') (R₀ : Subalgebra k K) (R' : Subalgebra k K'), R₀ ∈ spec A → R' ∈ spec A' →
    (∀ x ∈ R₀, algebraMap K K' x ∈ R') → π' R' = spanIn R' {unitMonomial e' (Fin.append α 0)} →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm (R₀.map (IsScalarTower.toAlgHom k K K')) (Set.range fun i => (e' i : K')) π' R'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm
