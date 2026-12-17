import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.GermRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.IntegralityOfBirational
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isIntegral_of_normal_birational {X T : Scheme.{u}} [IsIntegral X] [Nonempty T] (f : T ⟶ X) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme T)
    (V1 : X.Opens) (hV1 : Dense (V1 : Set X)) [IsIso (f ∣_ V1)] (hpre : Dense ((f ⁻¹ᵁ V1 : T.Opens) : Set T)) :
    IsIntegral T := by
  haveI : IsReduced T := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hN
  have hirrV1 : IsIrreducible (V1 : Set X) :=
    ⟨hV1.nonempty,
      (IrreducibleSpace.isIrreducible_univ X).isPreirreducible.open_subset V1.isOpen (Set.subset_univ _)⟩
  haveI : IrreducibleSpace V1.toScheme := Subtype.irreducibleSpace hirrV1
  have hsurj : ∀ z : (f ⁻¹ᵁ V1).toScheme, z ∈ Set.range (inv (f ∣_ V1)).base := fun z =>
    ⟨(f ∣_ V1).base z, Scheme.hom_inv_apply (asIso (f ∣_ V1)) z⟩
  have hirr1 : IsIrreducible (Set.univ : Set (f ⁻¹ᵁ V1).toScheme) := by
    have h := (IrreducibleSpace.isIrreducible_univ V1.toScheme).image (inv (f ∣_ V1)).base
      (inv (f ∣_ V1)).base.hom.continuous.continuousOn
    rwa [Set.image_univ, Set.eq_univ_of_forall hsurj] at h
  have hirr2 : IsIrreducible ((f ⁻¹ᵁ V1 : T.Opens) : Set T) := by
    have h := hirr1.image (f ⁻¹ᵁ V1).ι.base (f ⁻¹ᵁ V1).ι.base.hom.continuous.continuousOn
    rwa [Set.image_univ, Scheme.Opens.range_ι] at h
  have hu : IsIrreducible (Set.univ : Set T) := by
    rw [← hpre.closure_eq]
    exact hirr2.closure
  haveI : IrreducibleSpace T := (irreducibleSpace_def T).2 hu
  exact isIntegral_of_irreducibleSpace_of_isReduced T

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.IntegralityOfBirational
