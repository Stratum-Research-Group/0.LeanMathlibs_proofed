import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.AffineWholeSpace
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.RescaledConstants
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.EffectiveCartierComap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.isEffectiveCartier_comap_of_principal {R : Type u} [CommRing R] {Y : Scheme.{u}} (l : Spec (CommRingCat.of R) ⟶ Y)
    (K : Y.IdealSheafData) (r : R) (hr : r ∈ nonZeroDivisors R)
    (hI : ((K.comap l).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R)).comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom = Ideal.span {r}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K.comap l) := by
  set e := Scheme.ΓSpecIso (CommRingCat.of R) with he
  have hhi : ∀ y, e.inv.hom (e.hom.hom y) = y := fun y => by
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  have hih : ∀ y, e.hom.hom (e.inv.hom y) = y := fun y => by
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  have hsurj : Function.Surjective e.inv.hom := fun y => ⟨e.hom.hom y, hhi y⟩
  have key : ∀ J : Ideal Γ(Spec (CommRingCat.of R), ⊤), J.comap e.inv.hom = Ideal.span {r} →
      J = Ideal.span {e.inv.hom r} := by
    intro J hJ
    rw [← Ideal.map_comap_of_surjective _ hsurj J, hJ, Ideal.map_span, Set.image_singleton]
  have nz : e.inv.hom r ∈ nonZeroDivisors Γ(Spec (CommRingCat.of R), ⊤) := by
    rw [mem_nonZeroDivisors_iff] at hr ⊢
    constructor
    · intro y hy
      have h1 : r * e.hom.hom y = 0 := by
        have := congrArg e.hom.hom hy
        rw [map_mul, map_zero, hih] at this
        exact this
      have h3 := congrArg e.inv.hom (hr.1 _ h1)
      rw [map_zero, hhi] at h3
      exact h3
    · intro y hy
      have h1 : e.hom.hom y * r = 0 := by
        have := congrArg e.hom.hom hy
        rw [map_mul, map_zero, hih] at this
        exact this
      have h3 := congrArg e.inv.hom (hr.2 _ h1)
      rw [map_zero, hhi] at h3
      exact h3
  intro x
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R, e.inv.hom r, trivial, nz, key _ hI⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.EffectiveCartierComap
