import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.FractionSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ClopenPreimages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.spec_map_quotEquivOfEq_rfl {R : Type u} [CommRing R] (I : Ideal R) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (rfl : I = I)).toRingHom) = 𝟙 _ := by
  have h : (Ideal.quotEquivOfEq (rfl : I = I)).toRingHom = RingHom.id _ := by
    ext x
    rfl
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.preimage_eq_top_of_isClopen {R : Type u} [CommRing R] [IsDomain R] {Y : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ Y)
    (U : Y.Opens) (hU : IsClopen (U : Set Y)) (hz : ∃ z, f.base z ∈ U) : f ⁻¹ᵁ U = ⊤ := by
  obtain ⟨z, hz⟩ := hz
  have hcl : IsClopen (f.base ⁻¹' (U : Set Y)) := hU.preimage f.base.hom.continuous
  have hpc : _root_.IsPreconnected (Set.univ : Set (Spec (CommRingCat.of R))) :=
    (IsIrreducible.isConnected (IrreducibleSpace.isIrreducible_univ _)).isPreconnected
  have hsub := hpc.subset_isClopen hcl ⟨z, Set.mem_univ _, hz⟩
  exact eq_top_iff.2 (fun x _ => hsub (Set.mem_univ x))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ClopenPreimages
