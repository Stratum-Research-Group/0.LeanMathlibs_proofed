import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.GeneratingLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.TransportConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.GeometricSetup
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.geometric_setup (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (N : ℕ) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ E.EE) (hOv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataOverRootedSetup E N X ρ)
    (x : X.V) (hx : x ∈ (X.π.support : Set X.V)) :
    ∃ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ''.C)
      (ψ : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p})),
      χ.IsStrictForRootedSetup E ∧ IsOpenImmersion χ.c ∧ (∃ Tl : χ.S, χ.IsLiftOfSection E.boundaryFunction Tl ∧ ∃ k ∈ χ.C.xs, ∃ (r : ℕ) (v : χ.S), IsUnit v ∧ Tl = χ.C.coord k ^ r * v) ∧
      IsOpenImmersion χ''.c ∧ x ∈ Set.range χ''.c.base ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ'' X.π ∧
      ψ.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
      χ''.c ≫ ρ = Spec.map (CommRingCat.ofHom ψ) ≫ χ.c := by
  have hπ : X.π = E.boundaryIdeal.comap ρ := hOv.2.1
  have hy : ρ.base x ∈ E.EE.zeroLocus (U := ⊤) {E.T'} := by
    have h1 : x ∈ ((E.boundaryIdeal.comap ρ).support : Set X.V) := hπ ▸ hx
    rw [Scheme.IdealSheafData.support_comap] at h1
    have h2 : ρ.base x ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E).support : Set E.EE) := h1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.support_rootedIdeal_eq] at h2
    exact h2
  obtain ⟨χ, hoi, hyr, hst, -, hTA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart_through_zero_of_boundary E (ρ.base x) hy
  have := hoi
  let U₀ : X.V.Opens := ρ ⁻¹ᵁ χ.c.opensRange
  have hxU : x ∈ U₀ := hyr
  obtain ⟨χ₀, -, hoi₀, ⟨w₀, hw₀⟩, hsub, -, -, -, hπ₀, -, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart p X.V X.str X.π X.B X.crs U₀ x hxU hx
  have := hoi₀
  have hrange : Set.range (χ₀.c ≫ ρ).base ⊆ Set.range χ.c.base := by
    rintro _ ⟨z, rfl⟩
    exact hsub ⟨z, rfl⟩
  set l := IsOpenImmersion.lift χ.c (χ₀.c ≫ ρ) hrange with hl
  have hfac : l ≫ χ.c = χ₀.c ≫ ρ := IsOpenImmersion.lift_fac _ _ _
  set φ := (Spec.preimage l).hom with hφdef
  have hφ : Spec.map (CommRingCat.ofHom φ) = l := by
    rw [hφdef, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hspan0 : Ideal.span {φ (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ l, χ₀.C.coord l ^ χ₀.C.α l)} := by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq φ (E.boundaryIdeal.comap χ.c) _ hst.1
    rw [← Scheme.IdealSheafData.comap_comp, hφ, hfac, Scheme.IdealSheafData.comap_comp, ← hπ] at h1
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.π.comap χ₀.c) = _ := hπ₀
    rw [h2] at h1
    exact SetLike.coe_injective h1.symm
  have hw₀' : χ₀.c.base w₀ ∈ (X.π.support : Set X.V) := hw₀ ▸ hx
  obtain ⟨χ'', hPi, φ₀, Φ, h6, hOI0, ⟨w'', hw''⟩, hcomm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.exists_generating_logLift X χ₀ hπ₀ χ.C φ hspan0 w₀ hw₀'
  have hoi'' : IsOpenImmersion χ''.c := by
    rw [h6]; exact @IsOpenImmersion.comp _ _ _ _ _ hOI0 hoi₀
  refine ⟨χ, χ'', Φ, φ₀.comp φ, hst, hoi, hTA, hoi'', ⟨w'', ?_⟩, hPi, hcomm, ?_⟩
  · rw [h6]
    change χ₀.c.base ((Spec.map (CommRingCat.ofHom φ₀)).base w'') = x
    rw [hw'', hw₀]
  · rw [h6, Category.assoc, ← hfac, ← hφ, ← Category.assoc, ← Spec.map_comp]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.GeometricSetup
