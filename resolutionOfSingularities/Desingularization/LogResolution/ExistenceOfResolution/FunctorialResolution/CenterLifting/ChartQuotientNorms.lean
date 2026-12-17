import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.LiftToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.UniquenessOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.ChartQuotientNorms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkClosedPointTo_congr {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} {f1 f2 : Spec (CommRingCat.of R) ⟶ X}
    (h : f1 = f2) (U : X.Opens) (h1 : f1.base (IsLocalRing.closedPoint (CommRingCat.of R)) ∈ U)
    (h2 : f2.base (IsLocalRing.closedPoint (CommRingCat.of R)) ∈ U) (s : Γ(X, U)) :
    (Scheme.stalkClosedPointTo f1).hom ((X.presheaf.germ U _ h1).hom s) =
      (Scheme.stalkClosedPointTo f2).hom ((X.presheaf.germ U _ h2).hom s) := by
  subst h
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkClosedPointTo_comp_germ {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}} (A : Spec (CommRingCat.of R) ⟶ X)
    (c : X ⟶ Y) (U : Y.Opens) (h1 : (A ≫ c).base (IsLocalRing.closedPoint (CommRingCat.of R)) ∈ U) (s : Γ(Y, U)) :
    (Scheme.stalkClosedPointTo (A ≫ c)).hom ((Y.presheaf.germ U _ h1).hom s) =
      (Scheme.stalkClosedPointTo A).hom ((X.presheaf.germ (c ⁻¹ᵁ U) _ h1).hom ((c.app U).hom s)) := by
  rw [Scheme.stalkClosedPointTo_comp]
  exact congrArg (Scheme.stalkClosedPointTo A).hom (Scheme.Hom.germ_stalkMap_apply c U _ h1 s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkClosedPointTo_specMap_germ_top {R0 R : Type u} [CommRing R0] [CommRing R] [IsLocalRing R]
    (φ : CommRingCat.of R0 ⟶ CommRingCat.of R) (r : R0) :
    (Scheme.stalkClosedPointTo (Spec.map φ)).hom (((Spec (CommRingCat.of R0)).presheaf.germ ⊤ _ trivial).hom
      ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom r)) = φ.hom r := by
  have : IsLocalRing (CommRingCat.of R) := inferInstanceAs (IsLocalRing R)
  have k := Scheme.germ_stalkClosedPointTo_Spec (R := CommRingCat.of R0) (S := CommRingCat.of R) φ
  have k2 := congrArg (fun ψ => (CommRingCat.Hom.hom ψ) ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom r)) k
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at k2
  rw [k2]
  exact congrArg φ.hom (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of R0)) r)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.uNorm_congr (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  rw [show ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) = insert (WittVector.teichmuller p c) {ξ} from rfl,
    show ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) = insert (WittVector.teichmuller p c) {ξ'} from rfl,
    Ideal.span_insert, Ideal.span_insert, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_mul (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (x * y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ y := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normC_algebraMap Vp hξ, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normC_algebraMap Vp hξ, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normC_algebraMap Vp hξ, map_mul]
  exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) ξ hξ).2.2.1 _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_of_isUnit (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ} (hy : IsUnit y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ y = 1 :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_le_one Vp hξ y) (not_lt.mp fun h => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_lt_one_iff Vp hξ y).mp h hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isUnit_chartQuotientMap {W : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (j : χ.S →+* WittVector p O)
    [IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})]
    (z : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))
    (hz : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j))).base
      (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) = z)
    (s : χ.S ⧸ Ideal.span {χ.C.equation p}) (hs : s ∉ z.asIdeal) : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j s) := by
  subst hz
  by_contra hn
  apply hs
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j s ∈ IsLocalRing.maximalIdeal _
  exact hn

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.ChartQuotientNorms
