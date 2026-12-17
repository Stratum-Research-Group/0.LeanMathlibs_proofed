import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorsorBlowupHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def laurentMonomials (G : Set K) : Set K := {x | ∃ n ∈ Submonoid.closure G, ∃ d ∈ Submonoid.closure G, d ≠ 0 ∧ x = n / d}

def adjoinLaurentMonomials (B₀ : Subalgebra Λ K) (G : Set K) (R' : Subalgebra Λ K) : Subalgebra Λ K :=
  Algebra.adjoin Λ ((B₀ : Set K) ∪ (laurentMonomials G ∩ (R' : Set K)))

def IsLocalToricForm (B₀ : Subalgebra Λ K) (G : Set K) (π' : IdealSheaf Λ K) (R' : Subalgebra Λ K) : Prop :=
  (∀ f ∈ R', ∃ s ∈ adjoinLaurentMonomials B₀ G R', ∃ t ∈ adjoinLaurentMonomials B₀ G R', IsUnitIn R' t ∧ f = s / t) ∧
  (∀ m ∈ boundaryMonoid π' R', ∃ u χ, IsUnitIn R' u ∧ χ ∈ laurentMonomials G ∧ m = u * χ)
end

variable (k : Type u) [CommRing k]

def WeightIdealMonomialOfMonomialsOfLe : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (G : TorusGrading k K j) (G' : TorusGrading k K' (j + 1)) (T : K')
  (π' : IdealSheaf k K') (R₀ : Subalgebra k K) (R' : Subalgebra k K') (Gh : Set K),
  Transcendental K T → IntermediateField.adjoin K {T} = ⊤ →
  (∀ d f, f ∈ G.pc d → algebraMap K K' f ∈ G'.pc (Fin.snoc d 0)) → T ∈ G'.pc (Fin.snoc 0 1) →
  IsChartPoint R' → (∀ h ∈ Gh, (∃ d, h ∈ G.pc d) ∧ algebraMap K K' h ∈ boundaryMonoid π' R') → T ∈ boundaryMonoid π' R' →
  mapToExtensionField (K' := K') R₀ ≤ R' →
  IsLocalToricForm (mapToExtensionField (K' := K') R₀) ((algebraMap K K') '' Gh ∪ {T}) π' R' →
  ∀ l : ℤ, IsMonomialIdealAt π' (weightIdeal G' l) R'

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
