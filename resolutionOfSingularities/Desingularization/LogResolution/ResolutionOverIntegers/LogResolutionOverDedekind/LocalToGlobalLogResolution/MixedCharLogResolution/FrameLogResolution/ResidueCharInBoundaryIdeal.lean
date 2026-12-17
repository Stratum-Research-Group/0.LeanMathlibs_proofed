import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogResolutionExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueCharacteristicBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

theorem algebraMap_mem_pullback_boundaryIdeal_of_dominates {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j m : ℕ} (F : EquivariantBoundaryVariety Λ K j) {t : Fin m → Λ}
    (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) {R' : Subalgebra Λ K} (h : ∃ R ∈ F.X, Dominates R' R) (i : Fin m) :
    algebraMap Λ K (t i) ∈ pullback F.X F.π R' := by
  obtain ⟨R, hR, hd⟩ := h
  exact Submodule.subset_span ⟨R, hR, hd, hS R hR i⟩

theorem algebraMap_mem_pullback_boundaryIdeal_of_ne_zero {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j m : ℕ} (F : EquivariantBoundaryVariety Λ K j) {t : Fin m → Λ}
    (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) {R' : Subalgebra Λ K} {x : K} (hx : x ∈ pullback F.X F.π R') (hx0 : x ≠ 0) (i : Fin m) :
    algebraMap Λ K (t i) ∈ pullback F.X F.π R' := by
  by_cases h : ∃ R ∈ F.X, Dominates R' R
  · exact algebraMap_mem_pullback_boundaryIdeal_of_dominates F hS h i
  · exfalso
    apply hx0
    have he : {f | ∃ R ∈ F.X, Dominates R' R ∧ f ∈ F.π R} = (∅ : Set K) := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R, hR, hd, -⟩
      exact h ⟨R, hR, hd⟩
    unfold pullback spanIn at hx
    rw [he, Submodule.span_empty] at hx
    simpa using hx

theorem residueChar_cast_ne_zero (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] : ((p.p : ℕ) : K) ≠ 0 := by
  intro h
  have h1 : algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K ((p.p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) =
      algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0 := by
    rw [map_natCast, map_zero]
    exact h
  have h2 := FaithfulSMul.algebraMap_injective (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K h1
  exact p.hp.out.ne_zero (Nat.cast_eq_zero.1 h2)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueCharacteristicBoundary
