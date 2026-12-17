import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.FractionPlace
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MixedLaurentHomogeneity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K'] {f : K →+* K'}

def evalRingHom (P : RetractingPlace f) {B : Subalgebra Λ K'} {R : Subalgebra Λ K} (hm : P.MapsTo (B : Set K') (R : Set K)) : B →+* R where
  toFun b := ⟨P.E b, (hm b b.2).2⟩
  map_one' := Subtype.ext (by simpa using P.residueMap_one)
  map_mul' a b := Subtype.ext (P.E_mul (hm a a.2).1 (hm b b.2).1)
  map_zero' := Subtype.ext (by simpa using P.residueMap_zero)
  map_add' a b := Subtype.ext (P.E_add (hm a a.2).1 (hm b b.2).1)

theorem exists_mem_spec_isUnitIn_residueMap (P : RetractingPlace f) {R : Subalgebra Λ K} (hRL : IsLocalSubalgebra R) {B' : Subalgebra Λ K'}
    (hm : P.MapsTo (B' : Set K') (R : Set K)) :
    ∃ R' : Subalgebra Λ K', R' ∈ spec B' ∧ ∀ y, IsUnitIn R' y → y ∈ P.O ∧ IsUnitIn R (P.E y) := by
  have := isLocalRing_of_isLocalSubalgebra hRL
  let q : Ideal B' := (IsLocalRing.maximalIdeal R).comap (evalRingHom P hm)
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  have key : ∀ b : B', b ∉ q → IsUnitIn R (P.E b) := by
    intro b hb
    have hu : IsUnit (evalRingHom P hm b) := by
      by_contra hc
      exact hb (show evalRingHom P hm b ∈ IsLocalRing.maximalIdeal R from (IsLocalRing.mem_maximalIdeal _).2 hc)
    exact (isUnitIn_coe_iff (evalRingHom P hm b)).2 hu
  have hloc : ∀ y ∈ localizationAt B' q, y ∈ P.O ∧ P.E y ∈ R := by
    intro y hy
    obtain ⟨a, s, hs, rfl⟩ := (mem_localizationAt_iff hq).1 hy
    have hsu := key s hs
    have hsO := (hm s s.2).1
    have hsi : (s : K')⁻¹ ∈ P.O := P.inv_mem hsO hsu.2.1
    refine ⟨by rw [div_eq_mul_inv]; exact P.mul_mem (hm a a.2).1 hsi, ?_⟩
    rw [div_eq_mul_inv, P.E_mul (hm a a.2).1 hsi, P.residueMap_inv hsO hsu.2.1]
    exact R.mul_mem (hm a a.2).2 hsu.2.2
  refine ⟨localizationAt B' q, ⟨q, hq, rfl⟩, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hloc y hy.1
  obtain ⟨h3, h4⟩ := hloc y⁻¹ hy.2.2
  have e := P.E_mul h1 h3
  rw [mul_inv_cancel₀ hy.2.1, P.residueMap_one] at e
  have hne : P.E y ≠ 0 := left_ne_zero_of_mul_eq_one e.symm
  refine ⟨h1, h2, hne, ?_⟩
  rw [eq_inv_of_mul_eq_one_right e.symm] at h4
  exact h4
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
