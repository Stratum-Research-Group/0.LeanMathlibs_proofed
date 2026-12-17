import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ChartExistenceCondition
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.StrictChartCoresExist (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B →
  ∀ (U : V.Opens) (z : V), z ∈ U → z ∈ (π.support : Set V) →
  ∃ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (L : ι → Finset (Fin χ.n)),
    IsOpenImmersion χ.c ∧ z ∈ Set.range χ.c.base ∧ Set.range χ.c.base ⊆ (U : Set V) ∧
    IsDomain (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) ∧ IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) ∧
    (∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ.S, f.FiniteType) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _) ∧
    (∀ n, L n ⊆ χ.C.xs ∧
      χ.c ⁻¹' B n = ⋃ l ∈ L n, χ.Domain.zeroLocus (U := ⊤)
        {(Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv (Ideal.Quotient.mk _ (χ.C.coord l))}) ∧
    (∀ l ∈ χ.C.xs, Prime (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.coord l))) ∧
    (∀ l ∈ χ.C.xs, ∀ m ∈ χ.C.xs, l ≠ m →
      ¬ Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.coord l) ∣ Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.coord m))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ChartExistenceCondition
