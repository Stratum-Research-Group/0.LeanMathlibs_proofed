import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem coe_mem_spanIn_iff_mem_span (R : Subalgebra k K) {X : Set K} (hX : X ⊆ R) (x : R) :
    (x : K) ∈ spanIn R X ↔ x ∈ Ideal.span {r : R | (r : K) ∈ X} := by
  obtain ⟨X', hX'def⟩ : ∃ X' : Set R, X' = {r : R | (r : K) ∈ X} := ⟨_, rfl⟩
  rw [← hX'def]
  have hX' : X = (Algebra.linearMap R K) '' X' := by
    ext y; constructor
    · intro hy; exact ⟨⟨y, hX hy⟩, by rw [hX'def]; exact hy, rfl⟩
    · rintro ⟨r, hr, rfl⟩; rw [hX'def] at hr; exact hr
  unfold spanIn
  rw [hX', ← Submodule.map_span, SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rw [← this]; exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
