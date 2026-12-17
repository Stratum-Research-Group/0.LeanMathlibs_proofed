import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BaseDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IrreducibleComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalIdealOffSupport.AffineGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupModelDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FlatSeparatedModel
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.DenseRestrictions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIso_restrict_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U V : Y.Opens) (h : IsIso (f ∣_ V)) :
    IsIso ((f ∣_ U) ∣_ (U.ι ⁻¹ᵁ V)) := by
  have h2 : IsIso (f ∣_ (U ⊓ V)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalIdealOffSupport.isIso_restrict_of_le f inf_le_right h
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = U ⊓ V := by
    simp [Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V) ≪≫ morphismRestrictEq f e)).mpr h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.dense_restrict_preimage {Y : Scheme.{u}} (U V : Y.Opens) (h : Dense (V : Set Y)) :
    Dense ((U.ι ⁻¹ᵁ V : U.toScheme.Opens) : Set U.toScheme) :=
  h.preimage U.2.isOpenMap_subtype_val

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.DenseRestrictions
