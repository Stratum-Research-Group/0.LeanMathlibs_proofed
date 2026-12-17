import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.UntiltNormConstantTerm
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.ClosedPointsUnderEquivalence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.specMap_quotEquivOfEq_comp {a b c : WittVector p O} (h1 : Ideal.span {a} = Ideal.span {b})
    (h2 : Ideal.span {b} = Ideal.span {c}) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h2).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h1).toRingHom) =
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (h1.trans h2)).toRingHom) := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext fun y => rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.eq_closedPoint_of_isClosed {R : Type u} [CommRing R] [IsLocalRing R] (x : Spec (CommRingCat.of R))
    (hx : IsClosed ({x} : Set (Spec (CommRingCat.of R)))) : x = IsLocalRing.closedPoint R := by
  have hm : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.specMap_ringEquiv_closedPoint {R R' : Type u} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    (e : R ≃+* R') :
    (Spec.map (CommRingCat.ofHom e.toRingHom)).base (IsLocalRing.closedPoint R') = IsLocalRing.closedPoint R := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.eq_closedPoint_of_isClosed
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
  change (Ideal.comap e.toRingHom (IsLocalRing.maximalIdeal R')).IsMaximal
  exact Ideal.comap_isMaximal_of_surjective _ e.surjective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isCenter_of_ringEquiv {V W : Scheme.{u}} (ν : W ⟶ V) {R R' : Type u} [CommRing R] [CommRing R'] (e : R ≃+* R')
    (g : Spec (CommRingCat.of R) ⟶ V) (w : W)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ g) w) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν g w := by
  obtain ⟨P', hP', hcl⟩ := h
  refine ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ P', ?_, fun x hx => ?_⟩
  · rw [Category.assoc, hP', ← Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext; ext y; simp
    rw [this, Spec.map_id, Category.id_comp]
  · apply hcl
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
    change (Ideal.comap e.symm.toRingHom x.asIdeal).IsMaximal
    exact Ideal.comap_isMaximal_of_surjective _ e.symm.surjective

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.ClosedPointsUnderEquivalence
