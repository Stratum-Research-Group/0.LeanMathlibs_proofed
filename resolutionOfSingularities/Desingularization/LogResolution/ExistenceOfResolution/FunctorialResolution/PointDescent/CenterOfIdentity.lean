import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.PointsDescend
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.UntiltPointUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.CenterOfIdentity
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isCenterOfLift_id {V W : Scheme.{u}} (ν : W ⟶ V) {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p} {j : χ.S →+* WittVector p O} {χV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p}
    {jV : χV.S →+* WittVector p O} (hU : ∀ l : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ W,
      l ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ν → l = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ν χ j χV jV) {w : W} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χV jV) w) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift (𝟙 W) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) w := by
  obtain ⟨h, e⟩ := hI
  obtain ⟨P', hP', hcl⟩ := hc
  have hqq : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) = 𝟙 _ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.spec_quotEquivOfEq_comp h h.symm]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.spec_quotEquivOfEq_rfl _
  have hq'q : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom) = 𝟙 _ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.spec_quotEquivOfEq_comp h.symm h]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.spec_quotEquivOfEq_rfl _
  have hl : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom) ≫ P' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
    apply hU
    rw [Category.assoc, hP', ← e, ← Category.assoc, hqq, Category.id_comp]
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j, Category.comp_id _, fun x hx => ?_⟩
  rw [← hl, Scheme.Hom.comp_apply]
  apply hcl
  have k1 : ∀ z, (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom)).base
      ((Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom)).base z) = z := by
    intro z; rw [← Scheme.Hom.comp_apply, hqq]; rfl
  have k2 : ∀ z, (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom)).base
      ((Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom)).base z) = z := by
    intro z; rw [← Scheme.Hom.comp_apply, hq'q]; rfl
  have hset : ({(Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom)).base x} : Set _) =
      (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom)).base ⁻¹' {x} := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro rfl; exact k1 x
    · intro hy; rw [← hy, k2]
  rw [hset]
  exact hx.preimage (Spec.map _).continuous

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.CenterOfIdentity
