import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateDefinitions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.chartSection {W : Scheme.{u}} {p : ℕ} [Fact p.Prime] (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p)
    (N : (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).Opens) (s : χ.S) :
    Γ(Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})), N) :=
  ((Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.map (homOfLE le_top).op).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom (Ideal.Quotient.mk _ s))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateLocallyUnitMultiple (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (W : Scheme.{u}) (sW : W ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (πW : W.IdealSheafData) (s' : ℕ)
    (BW : Fin s' → Set W), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p sW πW BW →
  ∀ χW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p, χW.IsStrict πW (fun _ : Unit => (πW.support : Set W)) →
  ∀ (z : Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))) (l : Fin χW.n), l ∈ χW.C.xs →
    Ideal.Quotient.mk _ (χW.C.coord l) ∈ z.asIdeal →
  ∃ (U : W.Opens) (f : Γ(W, U)) (N : (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).Opens)
    (hNU : N ≤ χW.c ⁻¹ᵁ U) (a b : χW.S), z ∈ N ∧
    Ideal.Quotient.mk _ a ∉ z.asIdeal ∧ Ideal.Quotient.mk _ b ∉ z.asIdeal ∧
    (∀ x' : W, x' ⤳ χW.c.base z → x' ∉ W.basicOpen f → x' ∈ (πW.support : Set W)) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.chartSection χW N (χW.C.coord l) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.chartSection χW N b =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.chartSection χW N a * ((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.map (homOfLE hNU).op).hom
        ((χW.c.app U).hom f)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateDefinitions
