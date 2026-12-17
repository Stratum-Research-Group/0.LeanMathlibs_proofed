import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HomogeneousComponent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.CoefficientSubalgebraIntegral
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}

theorem evalModelRing_mem_monoidTermAlgebra_univ (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (z : ModelRing k r c d) :
    evalModelRing (k := k) e y W z ∈ monoidTermAlgebra (vk := vk) e Set.univ y W := by
  rw [← range_evalModelRing]
  exact (AlgHom.mem_range _).2 ⟨z, rfl⟩

theorem evalModelRing_mem_monoidTermAlgebra_polytopeMonoid (e : Fin r → Kˣ) {m : ℕ} (t : Fin m → Fin r → kˣ) (y : Fin c → K) (W : Fin d → K)
    (z : (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d))) : evalModelRing (k := k) e y W z ∈ monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W := by
  rw [← map_coeffSubalgebra_evalModelRing]
  exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

noncomputable def modelRingEquiv (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (hL : LinearIndependent k (monomial e y W)) :
    ModelRing k r c d ≃+* monoidTermAlgebra (vk := vk) e Set.univ y W :=
  RingEquiv.ofBijective ((evalModelRing (k := k) e y W).toRingHom.codRestrict _ (evalModelRing_mem_monoidTermAlgebra_univ e y W)) (by
    refine ⟨fun a b hab => evalModelRing_injective e y W hL (congrArg Subtype.val hab), fun w => ?_⟩
    have hw' : (w : K) ∈ ((evalModelRing (k := k) e y W).restrictScalars vk.integer).range := by rw [range_evalModelRing]; exact w.2
    obtain ⟨z, hz⟩ := hw'
    exact ⟨z, Subtype.ext hz⟩)

theorem coe_modelRingEquiv_apply (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (hL : LinearIndependent k (monomial e y W))
    (z : ModelRing k r c d) : (modelRingEquiv (vk := vk) e y W hL z : K) = evalModelRing (k := k) e y W z := rfl

noncomputable def coeffSubalgebraEquiv (e : Fin r → Kˣ) {m : ℕ} (t : Fin m → Fin r → kˣ) (y : Fin c → K) (W : Fin d → K)
    (hL : LinearIndependent k (monomial e y W)) : (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)) ≃+* monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W :=
  RingEquiv.ofBijective (((evalModelRing (k := k) e y W).toRingHom.comp
      (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)).val.toRingHom).codRestrict _ (evalModelRing_mem_monoidTermAlgebra_polytopeMonoid e t y W)) (by
    refine ⟨fun a b hab => Subtype.ext (evalModelRing_injective e y W hL (congrArg Subtype.val hab)), fun w => ?_⟩
    have hw' : (w : K) ∈ (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)).map ((evalModelRing (k := k) e y W).restrictScalars vk.integer) := by
      rw [map_coeffSubalgebra_evalModelRing]; exact w.2
    obtain ⟨z, hz, hzw⟩ := Subalgebra.mem_map.1 hw'
    exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩)

theorem coe_coeffSubalgebraEquiv_apply (e : Fin r → Kˣ) {m : ℕ} (t : Fin m → Fin r → kˣ) (y : Fin c → K) (W : Fin d → K)
    (hL : LinearIndependent k (monomial e y W)) (z : (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d))) :
    (coeffSubalgebraEquiv e t y W hL z : K) = evalModelRing (k := k) e y W z := rfl

theorem algebraMap_coeffSubalgebra_apply {m : ℕ} (t : Fin m → Fin r → kˣ) (x : (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d))) :
    algebraMap (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)) (ModelRing k r c d) x = (x : ModelRing k r c d) := rfl

theorem algebraMap_inclusion_apply (A B : Subalgebra vk.integer K) (h : A ≤ B) (p : A) :
    letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
    ((algebraMap A B p : B) : K) = (p : K) := rfl

theorem monoidTermAlgebra_polytopeMonoid_isIntegrallyClosedIn (e : Fin r → Kˣ) {m : ℕ} (t : Fin m → Fin r → kˣ) (y : Fin c → K) (W : Fin d → K)
    (hL : LinearIndependent k (monomial e y W))
    (h : monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W ≤ monoidTermAlgebra (vk := vk) e Set.univ y W) :
    letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
    ∀ w : monoidTermAlgebra (vk := vk) e Set.univ y W, IsIntegral (monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) w → (w : K) ∈ monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W := by
  let _ := (Subalgebra.inclusion h).toRingHom.toAlgebra
  intro w hw
  have : NoZeroDivisors (ModelRing k r c d) :=
    Function.Injective.noZeroDivisors _ (evalModelRing_injective e y W hL) (map_zero _) (map_mul _)
  have hcomp : (algebraMap (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)) (ModelRing k r c d)).comp (coeffSubalgebraEquiv e t y W hL).symm.toRingHom =
      (modelRingEquiv (vk := vk) e y W hL).symm.toRingHom.comp (algebraMap (monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) (monoidTermAlgebra (vk := vk) e Set.univ y W)) := by
    refine RingHom.ext fun p => (modelRingEquiv (vk := vk) e y W hL).injective (Subtype.ext ?_)
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, coe_modelRingEquiv_apply]
    rw [algebraMap_coeffSubalgebra_apply, algebraMap_inclusion_apply, ← coe_coeffSubalgebraEquiv_apply e t y W hL, RingEquiv.apply_symm_apply]
  have key := IsIntegral.map_of_comp_eq (R := monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) (S := monoidTermAlgebra (vk := vk) e Set.univ y W)
    (T := (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d))) (U := ModelRing k r c d) _ _ hcomp hw
  have hm := mem_coeffSubalgebra_of_isIntegral_of_unitFamily key
  have hwz : (w : K) = evalModelRing (k := k) e y W ((modelRingEquiv (vk := vk) e y W hL).symm.toRingHom w) := by
    rw [← coe_modelRingEquiv_apply (vk := vk) e y W hL]; simp
  rw [hwz]
  exact evalModelRing_mem_monoidTermAlgebra_polytopeMonoid e t y W ⟨_, hm⟩
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
