import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SncCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImagePointLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward

open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L') {x : Subalgebra Λ L} (hx : x ≤ η)
include hx

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage : x →ₐ[Λ] imageInResidueField η ρ x :=
  (ρ.comp (Subalgebra.inclusion hx)).codRestrict (imageInResidueField η ρ x)
    (fun z => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.mem_imageInResidueField η ρ).2 ⟨⟨z, hx z.2⟩, z.2, rfl⟩)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.coe_residueOnImage (z : x) : ((residueOnImage η ρ hx z : imageInResidueField η ρ x) : L') = ρ ⟨z, hx z.2⟩ := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage_surjective : Function.Surjective (residueOnImage η ρ hx) := by
  rintro ⟨y, hy⟩
  obtain ⟨a, ha, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.mem_imageInResidueField η ρ).1 hy
  exact ⟨⟨a, ha⟩, Subtype.ext rfl⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.isLocalRing_imageInResidueField [IsLocalRing x] : IsLocalRing (imageInResidueField η ρ x) :=
  IsLocalRing.of_surjective' (residueOnImage η ρ hx).toRingHom (residueOnImage_surjective η ρ hx)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.isNoetherianRing_imageInResidueField [IsNoetherianRing x] : IsNoetherianRing (imageInResidueField η ρ x) :=
  isNoetherianRing_of_surjective x _ (residueOnImage η ρ hx).toRingHom (residueOnImage_surjective η ρ hx)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residue_mem_spanIn_imageInResidueField {S : Set L} (hS : S ⊆ x) {z : L} (hz : z ∈ spanIn x S) :
    ∃ h : z ∈ η, ρ ⟨z, h⟩ ∈ spanIn (imageInResidueField η ρ x) {w | ∃ a : η, (a : L) ∈ S ∧ w = ρ a} := by
  unfold spanIn at hz ⊢
  induction hz using Submodule.span_induction with
  | mem s hs => exact ⟨hx (hS hs), Submodule.subset_span ⟨⟨s, hx (hS hs)⟩, hs, rfl⟩⟩
  | zero => exact ⟨zero_mem _, by rw [show (⟨0, zero_mem _⟩ : η) = 0 from rfl, map_zero]; exact zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨ha', ha''⟩ := ha
    obtain ⟨hb', hb''⟩ := hb
    refine ⟨add_mem ha' hb', ?_⟩
    rw [show (⟨a + b, add_mem ha' hb'⟩ : η) = ⟨a, ha'⟩ + ⟨b, hb'⟩ from rfl, map_add]
    exact add_mem ha'' hb''
  | smul r a _ ha =>
    obtain ⟨ha', ha''⟩ := ha
    have hr : ((r : x) : L) ∈ η := hx r.2
    refine ⟨?_, ?_⟩
    · rw [Subalgebra.smul_def]; exact mul_mem hr ha'
    · have e : (⟨r • a, by rw [Subalgebra.smul_def]; exact mul_mem hr ha'⟩ : η) = ⟨r, hr⟩ * ⟨a, ha'⟩ := by
        apply Subtype.ext; simp [Subalgebra.smul_def]
      rw [e, map_mul]
      have := Submodule.smul_mem _ (residueOnImage η ρ hx r) ha''
      rwa [Subalgebra.smul_def, coe_residueOnImage] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
