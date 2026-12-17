import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationAndImageLifts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImageIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationOfStructures
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (imageIdeal)
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ne mt : ℕ} {s : Fin ne → Λ} {t : Fin mt → Λ} {φ : Λ →+* Λ}
variable {K KY : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
  {F : EquivariantBoundaryVariety Λ K 0} {FY : EquivariantBoundaryVariety Λ KY 0}

theorem residueMap_image_spanIn (e : ClosedEmbedding F FY) {RY : Subalgebra Λ KY} (hle : RY ≤ e.η) {SY : Set KY} (hS : SY ⊆ RY) :
    {g | ∃ x : e.η, (x : KY) ∈ spanIn RY SY ∧ e.ρ x = g} =
      spanIn (imageSubalgebra e RY) {g | ∃ x : e.η, (x : KY) ∈ SY ∧ e.ρ x = g} := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    have key : ∀ y, y ∈ Submodule.span RY SY → ∀ h : y ∈ e.η,
        e.ρ ⟨y, h⟩ ∈ Submodule.span (imageSubalgebra e RY) {g | ∃ x : e.η, (x : KY) ∈ SY ∧ e.ρ x = g} := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => intro h; exact Submodule.subset_span ⟨⟨y, h⟩, hy, rfl⟩
      | zero => intro h; rw [show (⟨0, h⟩ : e.η) = 0 from rfl, map_zero]; exact zero_mem _
      | add y z hy hz ihy ihz =>
        intro h
        have hy' : y ∈ e.η := hle (spanIn_subset hS hy)
        have hz' : z ∈ e.η := hle (spanIn_subset hS hz)
        rw [show (⟨y + z, h⟩ : e.η) = ⟨y, hy'⟩ + ⟨z, hz'⟩ from rfl, map_add]
        exact add_mem (ihy hy') (ihz hz')
      | smul r y hy ihy =>
        intro h
        have hy' : y ∈ e.η := hle (spanIn_subset hS hy)
        rw [show (⟨r • y, h⟩ : e.η) = ⟨(r : KY), hle r.2⟩ * ⟨y, hy'⟩ from
          Subtype.ext (by show r • y = (r : KY) * y; rw [Subalgebra.smul_def, smul_eq_mul]), map_mul]
        have := Submodule.smul_mem _ (⟨e.ρ ⟨(r : KY), hle r.2⟩, residueMap_mem_imageSubalgebra e _ r.2⟩ : imageSubalgebra e RY) (ihy hy')
        rwa [Subalgebra.smul_def, smul_eq_mul] at this
    exact key _ hx x.2
  · intro hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, hx, rfl⟩ := hg
      exact ⟨x, Submodule.subset_span hx, rfl⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add g1 g2 _ _ ih1 ih2 =>
      obtain ⟨x1, h1, rfl⟩ := ih1
      obtain ⟨x2, h2, rfl⟩ := ih2
      exact ⟨x1 + x2, add_mem h1 h2, map_add _ _ _⟩
    | smul r g _ ih =>
      obtain ⟨a, ha, har⟩ := (mem_imageSubalgebra e).1 r.2
      obtain ⟨x, hx, rfl⟩ := ih
      refine ⟨a * x, ?_, ?_⟩
      · have := Submodule.smul_mem _ (⟨(a : KY), ha⟩ : RY) hx
        rw [Subalgebra.smul_def, smul_eq_mul] at this
        exact this
      · rw [map_mul, har, Subalgebra.smul_def, smul_eq_mul]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
