import Foliation.Curves.GaloisCharts.ZariskiModelOfSchemeAffineCover

open AlgebraicGeometry CategoryTheory Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

namespace Foliation.Curves.GaloisCharts

variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {K : Type u} [Field K] [Algebra k K]
  (M : FunctionFieldModel X k K)

theorem smooth_chart_of_affineOpen_of_smooth (h : Smooth M.s) {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) :
    Algebra.Smooth k (AffineCharts.chartSubalgebra M U hη) := by
  have H := HasRingHomProperty.appLE (P := @Smooth) M.s h ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hs : (AffineCharts.baseFieldToSections M U).Smooth :=
    RingHom.Smooth.comp (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)) H
  let _ : Algebra k Γ(X, U) := (AffineCharts.baseFieldToSections M U).toAlgebra
  have : Algebra.Smooth k Γ(X, U) := hs
  let ψk : Γ(X, U) →ₐ[k] K := { AffineCharts.sectionsToField M U hη with commutes' := AffineCharts.sectionsToField_baseFieldToSections M U hη }
  have hA : ψk.range = AffineCharts.chartSubalgebra M U hη := by
    ext z; exact Iff.rfl
  exact Algebra.Smooth.of_equiv
    ((AlgEquiv.ofInjective ψk (AffineCharts.sectionsToField_injective M U hη)).trans (Subalgebra.equivOfEq _ _ hA))

theorem smooth_affineCoverPiecesOfScheme_of_smooth (h : Smooth M.s) (j : Fin (affineCoverCentersOfScheme M).card) :
    Algebra.Smooth k (affineCoverPiecesOfScheme M j) :=
  smooth_chart_of_affineOpen_of_smooth M h (AffineCharts.isAffineOpen_affineOpenNhd _) _

end Foliation.Curves.GaloisCharts
