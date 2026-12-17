import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.MovedCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.QuotientEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.ImagePoints
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.spec_map_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom b) = Spec.map (CommRingCat.ofHom (a.comp b)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotEquivOfEq_comp {R : Type u} [CommRing R] {I J K : Ideal R} (h1 : I = J) (h2 : J = K) :
    (Ideal.quotEquivOfEq h2).toRingHom.comp (Ideal.quotEquivOfEq h1).toRingHom =
      (Ideal.quotEquivOfEq (h1.trans h2)).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  ext x
  simp [Ideal.quotEquivOfEq_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotEquivOfEq_refl {R : Type u} [CommRing R] {I : Ideal R} (h : I = I) :
    (Ideal.quotEquivOfEq h).toRingHom = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  ext x
  simp [Ideal.quotEquivOfEq_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.spec_map_quotEquivOfEq_cancel {R : Type u} [CommRing R] {I J : Ideal R} (h : I = J) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) = 𝟙 _ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.spec_map_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotEquivOfEq_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotEquivOfEq_refl, CommRingCat.ofHom_id, Spec.map_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotient_map_eq {S : Type u} [CommRing S] (E : S) (jz : S →+* WittVector p O) (ξ : WittVector p O)
    (h1 : Ideal.span {jz E} = Ideal.span {ξ}) (q : (S ⧸ Ideal.span {E}) →+* (WittVector p O ⧸ Ideal.span {ξ}))
    (h2 : ∀ s, Ideal.Quotient.mk (Ideal.span {ξ}) (jz s) = q (Ideal.Quotient.mk _ s)) :
    (Ideal.quotEquivOfEq h1).toRingHom.comp (Ideal.quotientMap (Ideal.span {jz E}) jz
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) = q := by
  apply Ideal.Quotient.ringHom_ext
  ext s
  simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
  rw [← h2 s]
  exact Ideal.quotEquivOfEq_mk h1 (jz s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.image_point_of_factorization {Y Z : Scheme.{u}} (χz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Z p) (f : Y ⟶ Z)
    (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (ρ : WittVector p O)
    (φ : (χz.S ⧸ Ideal.span {χz.C.equation p}) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (χ.C.equation p))
    (hl : Spec.map (CommRingCat.ofHom φ) ≫ χz.c ≫ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg ρ)
    (ψ : MvPowerSeries (Fin χ.n) (WittVector p O) →+* WittVector p O) (jz : χz.S →+* WittVector p O)
    (h1 : Ideal.span {jz (χz.C.equation p)} = Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p))})
    (h2 : ∀ s, Ideal.Quotient.mk _ (jz s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p)) (φ (Ideal.Quotient.mk _ s))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage f χz jz χ (ψ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ)) := by
  refine ⟨h1, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
  rw [← Category.assoc, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.spec_map_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotient_map_eq _ jz _ h1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ _).comp φ) h2, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.spec_map_comp,
    Category.assoc, Category.assoc, hl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.spec_map_comp]
  congr 2
  congr 1
  apply Ideal.Quotient.ringHom_ext
  ext s
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.image_point_comp {Y X0 Z : Scheme.{u}} (ρX : Y ⟶ X0) (e0 : X0 ⟶ Z) [Mono e0] (χz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p)
    (jz : χz.S →+* WittVector p O) (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X0 p) (jB : χB.S →+* WittVector p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Z p)
    (k : χ.S →+* WittVector p O) (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage (ρX ≫ e0) χz jz χ k) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage e0 χB jB χ k) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρX χz jz χB jB := by
  obtain ⟨a1, e1⟩ := h1
  obtain ⟨a2, e2⟩ := h2
  refine ⟨a1.trans a2.symm, ?_⟩
  rw [← cancel_mono e0]
  have E1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χz jz ≫ ρX ≫ e0 =
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq a1.symm).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ k := by
    rw [← e1, ← Category.assoc (Spec.map _) (Spec.map _), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.spec_map_quotEquivOfEq_cancel, Category.id_comp]
  have E2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB ≫ e0 =
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq a2.symm).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ k := by
    rw [← e2, ← Category.assoc (Spec.map _) (Spec.map _), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.spec_map_quotEquivOfEq_cancel, Category.id_comp]
  rw [Category.assoc, Category.assoc, E1, E2, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.spec_map_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotEquivOfEq_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.ImagePoints
