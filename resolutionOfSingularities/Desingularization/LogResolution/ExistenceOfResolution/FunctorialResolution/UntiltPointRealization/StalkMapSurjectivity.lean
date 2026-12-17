import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ClopenPreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOffSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ValuationRingAtGenericPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.StalkMapSurjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.spec_map_ringEquiv_surjective {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Function.Surjective (Spec.map (CommRingCat.ofHom e.toRingHom)).base := by
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (RingEquiv.toCommRingCatIso e).isIso_hom
  intro z
  refine ⟨(inv (Spec.map (CommRingCat.ofHom e.toRingHom))).base z, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.stalkMap_surjective_of_isIso_restrict {V Bb : Scheme.{u}} (ρ : V ⟶ Bb) (U : Bb.Opens) (hiso : IsIso (ρ ∣_ U)) (UB : Bb.Opens)
    (y : (ρ ⁻¹ᵁ UB : Scheme.{u})) (hy : ρ.base y.1 ∈ U) : Function.Surjective ((ρ ∣_ UB).stalkMap y).hom := by
  have h1 : IsIso ((ρ ∣_ U).stalkMap ⟨y.1, hy⟩) := ((isIso_iff_isIso_stalkMap _).1 hiso).2 _
  have h2 : IsIso (ρ.stalkMap y.1) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap ρ U ⟨y.1, hy⟩)).1 h1
  have h3 : IsIso ((ρ ∣_ UB).stalkMap y) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap ρ UB y)).2 h2
  exact (ConcreteCategory.bijective_of_isIso _).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.localRing_eq_of_stalkMap_surjective {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S S' : Scheme.{u}}
    [IsIntegral S] [IsIntegral S'] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (M' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S' k K) (f : S' ⟶ S) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M' f)
    (x' : S') (hs : Function.Surjective (f.stalkMap x').hom) : M'.point x' = M.point (f.base x') := by
  ext z
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.mem_point, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.mem_point]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨a, rfl⟩ := hs w
    exact ⟨a, (hc x' a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, hc x' a⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.StalkMapSurjectivity
