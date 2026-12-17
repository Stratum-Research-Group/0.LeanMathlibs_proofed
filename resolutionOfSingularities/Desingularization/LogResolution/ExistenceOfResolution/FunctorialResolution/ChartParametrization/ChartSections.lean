import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.AlgebraParametrization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.Specialization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ChartSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImageChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.ChartSections
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf]
  [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) (hoi : IsOpenImmersion χ.c)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chartSection (x : χ.S) : Γ((Uc : Scheme.{u}), Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) :=
  (Uc.ι.app (χ.c ''ᵁ ⊤)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.chartSection χ hoi x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.germ_eq_sheafMap (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) (x : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen x = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M _ hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chartSection χ hoi x) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.app_bijective (hsub : χ.c ''ᵁ ⊤ ≤ Uc) : Function.Bijective (Uc.ι.app (χ.c ''ᵁ ⊤)).hom := by
  have : IsIso (Uc.ι.app (χ.c ''ᵁ ⊤)) :=
    Scheme.Hom.isIso_app _ _ (by rw [Scheme.Opens.opensRange_ι]; exact hsub)
  exact ConcreteCategory.bijective_of_isIso _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.sections_bijective : Function.Bijective (fun y : χ.S ⧸ Ideal.span {χ.C.equation p} =>
    (χ.c.appIso ⊤).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom y)) :=
  (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chartSection_eq_zero (hsub : χ.c ''ᵁ ⊤ ≤ Uc) {x : χ.S} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chartSection (Uc := Uc) χ hoi x = 0) :
    x ∈ Ideal.span {χ.C.equation p} := by
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.chartSection χ hoi x = 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.app_bijective χ hoi hsub).1 (by rw [map_zero]; exact h)
  have h2 : (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) x) = 0 :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.sections_bijective χ hoi).1 (by simp only [map_zero]; exact h1)
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chartSection_surjective (hsub : χ.c ''ᵁ ⊤ ≤ Uc) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chartSection (Uc := Uc) χ hoi) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.app_bijective χ hoi hsub).2.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.sections_bijective χ hoi).2.comp Ideal.Quotient.mk_surjective)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.germ_prime_eq_zero (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen (χ.C.equation p) = 0 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.preimage_chartImage_isAffineOpen (hsub : χ.c ''ᵁ ⊤ ≤ Uc) : IsAffineOpen (Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) :=
  ((isAffineOpen_top _).image_of_isOpenImmersion χ.c).preimage_of_isOpenImmersion Uc.ι
    (by rw [Scheme.Opens.opensRange_ι]; exact hsub)

end

section
variable {p : ℕ} [Fact p.Prime] {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf]
  [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.mem_of_sheafAlgebra_le {U : (Uc : Scheme.{u}).Opens} (hU : IsAffineOpen U) (hη : genericPoint Uc ∈ U)
    (y : (Uc : Scheme.{u})) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsImage M U hη ≤ M.point y) : y ∈ U := by
  obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isLocalSubalgebra_point M y) h
  obtain ⟨z, hz, hzR⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.exists_point_eq_of_mem_spec M hU hη hR0
  have hsp : y ⤳ z := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.specializes_of_modelPoint_le M (hzR ▸ hdom.1)
  exact hsp.mem_open U.isOpen hz

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.ChartSections
