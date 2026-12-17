import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SncCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SeminormPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
universe u

section
variable {Λ : Type u} [CommRing Λ] {L : Type u} [Field L] [Algebra Λ L] in
lemma oneAddIsUnitOfNonUnit_of_isLocalSubalgebra {R : Subalgebra Λ L} (h : IsLocalSubalgebra R) : OneAddIsUnitOfNonUnit R := by
  intro n hn hnu
  rcases h (-n) (neg_mem hn) with h1 | h1
  · refine absurd ⟨hn, fun h0 => h1.2.1 (by rw [h0, neg_zero]), ?_⟩ hnu
    have := neg_mem h1.2.2
    rwa [inv_neg, neg_neg] at this
  · rwa [sub_neg_eq_add] at h1

section
variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L') {x : Subalgebra Λ L} (hx : x ≤ η)
include hx

def toImage : x →ₐ[Λ] imagePoint η ρ x :=
  (ρ.comp (Subalgebra.inclusion hx)).codRestrict (imagePoint η ρ x)
    (fun z => (mem_imagePoint η ρ).2 ⟨⟨z, hx z.2⟩, z.2, rfl⟩)

lemma coe_toImage (z : x) : ((toImage η ρ hx z : imagePoint η ρ x) : L') = ρ ⟨z, hx z.2⟩ := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
