import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ChartSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.chartSection {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (hoi : IsOpenImmersion χ.c) (x : χ.S) :
    Γ(V, χ.c ''ᵁ ⊤) :=
  (χ.c.appIso ⊤).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom
    (Ideal.Quotient.mk _ x))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) (hoi : IsOpenImmersion χ.c)
    (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) : χ.S →+* Kf :=
  M.φ.comp (((Uc : Scheme.{u}).presheaf.germ (Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) (genericPoint Uc) hgen).hom.comp
    ((Uc.ι.app (χ.c ''ᵁ ⊤)).hom.comp ((χ.c.appIso ⊤).inv.hom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom.comp (Ideal.Quotient.mk _)))))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ChartSections
