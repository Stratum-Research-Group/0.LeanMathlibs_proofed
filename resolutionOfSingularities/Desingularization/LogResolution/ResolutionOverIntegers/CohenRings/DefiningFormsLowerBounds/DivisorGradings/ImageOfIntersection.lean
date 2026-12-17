import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominatedPointInNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageSubalgebraAdjoinDiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericLocalRingUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormalizedStrictTransformOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormSphereTopologyOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueMapImageSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationAndImageLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageIdealLiftTopology
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointOverUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialPointsOverTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialVarietyAndBlowupFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizedStrictTransformOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms  Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.mem_of_isIntegral_of_mem_spec_normalization {A R : Subalgebra k L} (h : R ∈ spec (normalization A)) : ∀ x : L, IsIntegral R x → x ∈ R := by
  obtain ⟨p, hp, rfl⟩ := h
  refine mem_localizationAt_of_isIntegral hp fun x hx => mem_normalization.2 ?_
  letI : Algebra A (normalization A) :=
    (Subalgebra.inclusion fun y hy => mem_normalization.2 (isIntegral_algebraMap (R := A) (x := ⟨y, hy⟩))).toRingHom.toAlgebra
  haveI : IsScalarTower A (normalization A) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral A (normalization A) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := L)).1 (mem_normalization.1 y.2)⟩
  exact isIntegral_trans x hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.le_of_mem_spec_of_isUnitIn {N R S : Subalgebra k L} (hR : R ∈ spec N) (hNS : N ≤ S)
    (hu : ∀ d ∈ N, IsUnitIn R d → IsUnitIn S d) : R ≤ S := by
  intro z hz
  obtain ⟨a, ha, b, hb, hub, rfl⟩ := (NormalAffineChart.mem_spec_iff.1 hR).2.2 z hz
  rw [div_eq_mul_inv]
  exact mul_mem (hNS ha) (hu b hb hub).2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.isUnitIn_of_dominates {R S : Subalgebra k L} (h : Dominates S R) {y : L} (hy : y ∈ R) (hU : IsUnitIn S y) : IsUnitIn R y := by
  by_contra hn
  exact (h.2 ⟨hy, hn⟩).2 hU

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.le_of_dominates_of_isNormalVariety (hVr : VarietyProperties k) {V : PointSpace k L} (hV : IsNormalVariety V) {RY R0 T : Subalgebra k L} (hRY : RY ∈ V)
    (hR0 : R0 ∈ V) (hT : IsLocalSubalgebra T) (hle : RY ≤ T) (hdom : Dominates T R0) : RY ≤ R0 := by
  obtain ⟨R2, ⟨hR2, hdom2⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hT hle
  have h2 := (hVr.gen hV hRY).1 hR2
  rw [← hVr.dom_eq hV h2.1 hR0 hT hdom2 hdom]
  exact h2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.spanIn_subset_spanIn_of_le {R S : Subalgebra k L} (h : R ≤ S) {T : Set L} : spanIn R T ⊆ spanIn S T := by
  intro x hx
  rw [← spanIn_spanIn_of_le h T]
  exact Submodule.subset_span hx
end

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]
variable {L M : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field M] [Algebra Λ M] [FaithfulSMul Λ M]
  {ξ : Subalgebra Λ L}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.imageOfInter (ρ : ξ →ₐ[Λ] M) (T : Subalgebra Λ L) : Subalgebra Λ M := (T.comap ξ.val).map ρ
def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.preimageOfSubalgebra (ρ : ξ →ₐ[Λ] M) (S : Subalgebra Λ M) : Subalgebra Λ L := (S.comap ρ).map ξ.val

variable (ρ : ξ →ₐ[Λ] M)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.mem_imageOfInter_iff {T : Subalgebra Λ L} {y : M} : y ∈ imageOfInter ρ T ↔ ∃ x : ξ, (x : L) ∈ T ∧ ρ x = y := by
  simp only [imageOfInter, Subalgebra.mem_map, Subalgebra.mem_comap]; rfl
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.apply_mem_imageOfInter {T : Subalgebra Λ L} (x : ξ) (hx : (x : L) ∈ T) : ρ x ∈ imageOfInter ρ T := (mem_imageOfInter_iff ρ).2 ⟨x, hx, rfl⟩
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.imageOfInter_mono {T T' : Subalgebra Λ L} (h : T ≤ T') : imageOfInter ρ T ≤ imageOfInter ρ T' := by
  intro y hy; obtain ⟨x, hx, rfl⟩ := (mem_imageOfInter_iff ρ).1 hy; exact apply_mem_imageOfInter ρ x (h hx)
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.mem_preimageOfSubalgebra_iff {S : Subalgebra Λ M} {z : L} : z ∈ preimageOfSubalgebra ρ S ↔ ∃ x : ξ, ρ x ∈ S ∧ (x : L) = z := by
  simp only [preimageOfSubalgebra, Subalgebra.mem_map, Subalgebra.mem_comap]; rfl
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.preimageOfSubalgebra_le (S : Subalgebra Λ M) : preimageOfSubalgebra ρ S ≤ ξ := by
  intro z hz; obtain ⟨x, -, rfl⟩ := (mem_preimageOfSubalgebra_iff ρ).1 hz; exact x.2
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.mem_of_mem_preimageOfSubalgebra {S : Subalgebra Λ M} {x : ξ} (h : (x : L) ∈ preimageOfSubalgebra ρ S) : ρ x ∈ S := by
  obtain ⟨x', hx', e'⟩ := (mem_preimageOfSubalgebra_iff ρ).1 h
  rwa [show x = x' from Subtype.ext e'.symm]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.imageOfInter_preimageOfSubalgebra_le (S : Subalgebra Λ M) : imageOfInter ρ (preimageOfSubalgebra ρ S) ≤ S := by
  intro y hy; obtain ⟨x, hx, rfl⟩ := (mem_imageOfInter_iff ρ).1 hy; exact mem_of_mem_preimageOfSubalgebra ρ hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.apply_inv {x : ξ} (hu : IsUnitIn ξ (x : L)) : ρ ⟨(x : L)⁻¹, hu.2.2⟩ = (ρ x)⁻¹ := by
  have h1 : x * ⟨(x : L)⁻¹, hu.2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hu.2.1)
  have h2 := congrArg ρ h1
  rw [map_mul, map_one] at h2
  exact eq_inv_of_mul_eq_one_right h2

section
variable {ρ} (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L))
include hker

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.apply_ne_zero {x : ξ} (hu : IsUnitIn ξ (x : L)) : ρ x ≠ 0 := fun h => (hker x).1 h hu
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.isUnitIn_of_ne_zero {x : ξ} (h : ρ x ≠ 0) : IsUnitIn ξ (x : L) := by by_contra h'; exact h ((hker x).2 h')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.apply_div (x j : ξ) (hj : IsUnitIn ξ (j : L)) (h : (x : L) / j ∈ ξ) : ρ ⟨(x : L) / j, h⟩ = ρ x / ρ j := by
  have h1 : (⟨(x : L) / j, h⟩ : ξ) * j = x := Subtype.ext (by simp [div_mul_cancel₀ _ hj.2.1])
  have h2 := congrArg ρ h1
  rw [map_mul] at h2
  exact eq_div_of_mul_eq (apply_ne_zero hker hj) h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.isUnitIn_preimageOfSubalgebra {S : Subalgebra Λ M} {x : ξ} (h : IsUnitIn S (ρ x)) : IsUnitIn (preimageOfSubalgebra ρ S) (x : L) := by
  have hu := isUnitIn_of_ne_zero hker h.2.1
  refine ⟨(mem_preimageOfSubalgebra_iff ρ).2 ⟨x, h.1, rfl⟩, hu.2.1, (mem_preimageOfSubalgebra_iff ρ).2 ⟨⟨(x : L)⁻¹, hu.2.2⟩, ?_, rfl⟩⟩
  rw [apply_inv ρ hu]; exact h.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.isUnitIn_of_preimageOfSubalgebra {S : Subalgebra Λ M} {x : ξ} (h : IsUnitIn (preimageOfSubalgebra ρ S) (x : L)) : IsUnitIn S (ρ x) := by
  have hi : (x : L)⁻¹ ∈ ξ := preimageOfSubalgebra_le ρ S h.2.2
  have hu : IsUnitIn ξ (x : L) := ⟨x.2, h.2.1, hi⟩
  refine ⟨mem_of_mem_preimageOfSubalgebra ρ h.1, apply_ne_zero hker hu, ?_⟩
  rw [← apply_inv ρ hu]
  exact mem_of_mem_preimageOfSubalgebra ρ (x := ⟨_, hi⟩) h.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup.isLocalSubalgebra_preimageOfSubalgebra {S : Subalgebra Λ M} (hS : IsLocalSubalgebra S) : IsLocalSubalgebra (preimageOfSubalgebra ρ S) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_preimageOfSubalgebra_iff ρ).1 hz
  rcases hS _ hx with h | h
  · exact Or.inl (isUnitIn_preimageOfSubalgebra hker h)
  · right
    have : IsUnitIn S (ρ (1 - x)) := by rwa [map_sub, map_one]
    simpa using isUnitIn_preimageOfSubalgebra hker this
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformEqBlowup
