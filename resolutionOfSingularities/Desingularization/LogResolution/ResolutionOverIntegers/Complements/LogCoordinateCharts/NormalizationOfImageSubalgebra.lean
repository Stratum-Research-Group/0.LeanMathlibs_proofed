import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormalizedStrictTransformOpen
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImageIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationOfStructures
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapLocalSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L]

private theorem mem_norm' {C : Subalgebra k L} {x : L} : x ∈ normalization C ↔ IsIntegral C x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := C) (x := algebraMap k C r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem le_normalization (C : Subalgebra k L) : C ≤ normalization C := fun y hy =>
  mem_norm'.2 (isIntegral_algebraMap (R := C) (A := L) (x := (⟨y, hy⟩ : C)))

theorem normalization_mono {C C' : Subalgebra k L} (h : C ≤ C') : normalization C ≤ normalization C' := by
  intro x hx
  obtain ⟨p, hm, hp⟩ := mem_norm'.1 hx
  refine mem_norm'.2 ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]; exact hp

theorem normalization_le_of_integrallyClosed {C R : Subalgebra k L} (hCR : C ≤ R) (hR : ∀ x : L, IsIntegral R x → x ∈ R) :
    normalization C ≤ R := by
  intro x hx
  obtain ⟨p, hm, hp⟩ := mem_norm'.1 hx
  refine hR x ⟨p.map (Subalgebra.inclusion hCR).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]; exact hp
end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage
