import Desingularization.FunctorialResolution.LocalBaseChange.PrincipalGeneratorsAfterLocalization
import Desingularization.FunctorialResolution.Ingredients.CartierNormalizationProperties
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution

theorem isEffectiveCartier_of_stalks : Desingularization.FunctorialResolution.Ingredients.IsEffectiveCartierOfStalkwisePrincipal.{u} := by
  intro X _ I hI x
  obtain ⟨U, hxU, t, ht, hmap⟩ := hI x
  haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  haveI := U.2.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨s, hs, g, -, hg⟩ :=
    LocalBaseChange.exists_basicOpen_principal_of_localization_principal (I.ideal U)
      (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal (X.presheaf.stalk x) t ht hmap
  letI : Algebra Γ(X, U) Γ(X, X.basicOpen s) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
  haveI := U.2.isLocalization_basicOpen s
  obtain ⟨h1, h2⟩ := hg Γ(X, X.basicOpen s)
  refine ⟨X.affineBasicOpen s, algebraMap Γ(X, U) Γ(X, X.basicOpen s) g, ?_, h2, ?_⟩
  · show x ∈ X.basicOpen s
    rw [Scheme.mem_basicOpen X s x hxU]
    exact IsLocalization.map_units (X.presheaf.stalk x)
      (⟨s, hs⟩ : (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
  · rw [← I.map_ideal_basicOpen]
    exact h1

end Desingularization.FunctorialResolution
