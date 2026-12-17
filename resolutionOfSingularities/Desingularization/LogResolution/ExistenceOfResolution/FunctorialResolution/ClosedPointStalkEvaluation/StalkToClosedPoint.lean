import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.StalkToClosedPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.stalkClosedPointTo_congr {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} {f1 f2 : Spec (CommRingCat.of R) ⟶ X}
    (h : f1 = f2) (U : X.Opens) (h1 : f1.base (closedPoint (CommRingCat.of R)) ∈ U)
    (h2 : f2.base (closedPoint (CommRingCat.of R)) ∈ U) (s : Γ(X, U)) :
    (Scheme.stalkClosedPointTo f1).hom ((X.presheaf.germ U _ h1).hom s) =
      (Scheme.stalkClosedPointTo f2).hom ((X.presheaf.germ U _ h2).hom s) := by
  subst h
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.stalkClosedPointTo_comp_germ {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}} (A : Spec (CommRingCat.of R) ⟶ X)
    (c : X ⟶ Y) (U : Y.Opens) (h1 : (A ≫ c).base (closedPoint (CommRingCat.of R)) ∈ U) (s : Γ(Y, U)) :
    (Scheme.stalkClosedPointTo (A ≫ c)).hom ((Y.presheaf.germ U _ h1).hom s) =
      (Scheme.stalkClosedPointTo A).hom ((X.presheaf.germ (c ⁻¹ᵁ U) _ h1).hom ((c.app U).hom s)) := by
  rw [Scheme.stalkClosedPointTo_comp]
  exact congrArg (Scheme.stalkClosedPointTo A).hom (Scheme.Hom.germ_stalkMap_apply c U _ h1 s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.stalkClosedPointTo_spec_top {R0 R : Type u} [CommRing R0] [CommRing R] [IsLocalRing R]
    (φ : CommRingCat.of R0 ⟶ CommRingCat.of R) (r : R0) :
    (Scheme.stalkClosedPointTo (Spec.map φ)).hom (((Spec (CommRingCat.of R0)).presheaf.germ ⊤ _ trivial).hom
      ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom r)) = φ.hom r := by
  have : IsLocalRing (CommRingCat.of R) := inferInstanceAs (IsLocalRing R)
  have k := Scheme.germ_stalkClosedPointTo_Spec (R := CommRingCat.of R0) (S := CommRingCat.of R) φ
  have k2 := congrArg (fun ψ => (CommRingCat.Hom.hom ψ) ((Scheme.ΓSpecIso (CommRingCat.of R0)).inv.hom r)) k
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at k2
  rw [k2]
  exact congrArg φ.hom (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of R0)) r)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.stalkClosedPointTo_comp_stalk {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}} (g : X ⟶ Y) (x : X)
    (ψ : X.presheaf.stalk x ⟶ CommRingCat.of R) [IsLocalHom ψ.hom] (W : Y.Opens) (hc : g.base x ∈ W)
    (h1 : ((Spec.map ψ ≫ X.fromSpecStalk x) ≫ g).base (closedPoint (CommRingCat.of R)) ∈ W) (t : Γ(Y, W)) :
    (Scheme.stalkClosedPointTo ((Spec.map ψ ≫ X.fromSpecStalk x) ≫ g)).hom ((Y.presheaf.germ W _ h1).hom t) =
      ψ.hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk g x W hc t) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.stalkClosedPointTo_comp_germ]
  have k := congrArg (fun φ => φ.hom ((g.app W).hom t))
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk ψ (g ⁻¹ᵁ W) h1)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at k
  refine Eq.trans k ?_
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk
  rw [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Hom.germ_stalkMap_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.stalkClosedPointTo_untiltPoint_chartSection {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {Y : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χ.c] (j : χ.S →+* WittVector p O)
    [IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})]
    (h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base (closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))) ∈ χ.c ''ᵁ ⊤)
    (s : χ.S) :
    (Scheme.stalkClosedPointTo (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j)).hom ((Y.presheaf.germ _ _ h1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.chartSectionMap χ s)) =
      Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) (j s) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint at h1 ⊢
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.stalkClosedPointTo_comp_germ]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.chartSectionMap
  rw [RingHom.comp_apply, RingHom.comp_apply, Scheme.Hom.appIso_inv_app_apply]
  erw [TopCat.Presheaf.germ_res_apply]
  erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.stalkClosedPointTo_spec_top]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.StalkToClosedPoint
