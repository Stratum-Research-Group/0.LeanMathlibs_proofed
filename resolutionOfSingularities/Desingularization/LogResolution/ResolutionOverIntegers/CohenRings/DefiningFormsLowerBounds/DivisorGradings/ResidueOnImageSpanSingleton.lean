import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceGeneralizationOfRegularLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueOnImage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryMonoidUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealImageAsSpan
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ChartUnitsSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L') {x : Subalgebra Λ L} (hx : x ≤ η)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage_mem_spanIn_singleton {u v : x} (h : (u : L) ∈ spanIn x {(v : L)}) :
    ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage η ρ hx u : imageInResidueField η ρ x) : L') ∈ spanIn (imageInResidueField η ρ x) {((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage η ρ hx v : imageInResidueField η ρ x) : L')} := by
  obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton_iff.1 h
  have e : u = ⟨r, hr⟩ * v := Subtype.ext hre
  rw [e, map_mul]
  exact mem_spanIn_singleton_iff.2 ⟨_, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage η ρ hx ⟨r, hr⟩).2, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
