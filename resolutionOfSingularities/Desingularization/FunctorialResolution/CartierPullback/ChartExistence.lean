import Desingularization.FunctorialResolution.CartierPullback.AffineGeneratorLocus
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.CartierPullback

theorem exists_charts_of_isNormalizedBlowup {X W : Scheme.{u}} [IsNoetherian X] (π : W ⟶ X) (I : X.IdealSheafData)
    (hN : Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π I) (U : X.affineOpens) :
    ∃ (G : Finset Γ(X, U.1)) (O : Γ(X, U.1) → W.Opens),
      IsPrincipalCover (π ⁻¹ᵁ U.1) (π.app U.1).hom (I.ideal U) G O := by
  have hL := Desingularization.FunctorialResolution.Composition.isEffectiveCartier_comap_of_isNormalizedBlowup hN
  obtain ⟨B, b, ν, hb, rfl, hfin, -, -⟩ := hN
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨G, hG⟩ := (I.ideal U).fg_of_isNoetherianRing
  refine ⟨G, _, isPrincipalCover_generatorLocus hL
    (fun V h => comap_ideal_eq_map (ν ≫ b) I U V h) hG (fun a ha => ?_)⟩
  exact isAffineOpen_generatorLocus U ν b I hb hL (hG ▸ Ideal.subset_span ha)

end Desingularization.FunctorialResolution.CartierPullback
