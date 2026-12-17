import Desingularization.SemistableReduction.LogChartAlgebra.HomogeneousComponents
import Desingularization.SemistableReduction.GoodOpenLoci.SaturatedSubalgebra
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem evalAlgHom_mem_monomialSubalgebra_top (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (z : ModelRing k r c d) :
    evalAlgHom (k := k) e y W z ∈ monomialSubalgebra (k := k) e ⊤ y W := by
  rw [← range_evalAlgHom]
  exact AlgHom.mem_range_self _ z

theorem evalAlgHom_mem_monomialSubalgebra (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (z : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) : evalAlgHom (k := k) e y W z ∈ monomialSubalgebra (k := k) e Q' y W := by
  rw [← supportedSubalgebra_map_evalAlgHom]
  exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

noncomputable def modelRingEquiv (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (hL : LinearIndependent k (evalMonomial e y W)) :
    ModelRing k r c d ≃+* monomialSubalgebra (k := k) e ⊤ y W :=
  RingEquiv.ofBijective ((evalAlgHom (k := k) e y W).toRingHom.codRestrict _ (evalAlgHom_mem_monomialSubalgebra_top e y W)) (by
    refine ⟨fun a b hab => evalAlgHom_injective e y W hL (congrArg Subtype.val hab), fun w => ?_⟩
    have hw' : (w : K) ∈ (evalAlgHom (k := k) e y W).range := by rw [range_evalAlgHom]; exact w.2
    obtain ⟨z, hz⟩ := hw'
    exact ⟨z, Subtype.ext hz⟩)

theorem modelRingEquiv_apply_coe (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (hL : LinearIndependent k (evalMonomial e y W))
    (z : ModelRing k r c d) : (modelRingEquiv e y W hL z : K) = evalAlgHom (k := k) e y W z := rfl

noncomputable def supportedSubalgebraEquiv (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hL : LinearIndependent k (evalMonomial e y W)) : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) ≃+* monomialSubalgebra (k := k) e Q' y W :=
  RingEquiv.ofBijective (((evalAlgHom (k := k) e y W).toRingHom.comp
      (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)).val.toRingHom).codRestrict _ (evalAlgHom_mem_monomialSubalgebra e Q' y W)) (by
    refine ⟨fun a b hab => Subtype.ext (evalAlgHom_injective e y W hL (congrArg Subtype.val hab)), fun w => ?_⟩
    have hw' : (w : K) ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)).map (evalAlgHom (k := k) e y W) := by
      rw [supportedSubalgebra_map_evalAlgHom]; exact w.2
    obtain ⟨z, hz, hzw⟩ := Subalgebra.mem_map.1 hw'
    exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩)

theorem supportedSubalgebraEquiv_apply_coe (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hL : LinearIndependent k (evalMonomial e y W)) (z : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) :
    (supportedSubalgebraEquiv e Q' y W hL z : K) = evalAlgHom (k := k) e y W z := rfl

theorem algebraMap_supportedSubalgebra_apply (Q' : AddSubmonoid (Fin r → ℤ)) (x : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) :
    algebraMap (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) (ModelRing k r c d) x = (x : ModelRing k r c d) := rfl

theorem algebraMap_of_le_apply (A B : Subalgebra k K) (h : A ≤ B) (p : A) :
    letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
    ((algebraMap A B p : B) : K) = (p : K) := rfl

theorem monomialSubalgebra_integrallyClosed_of_saturated (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hL : LinearIndependent k (evalMonomial e y W)) (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q' → a ∈ Q')
    (h : monomialSubalgebra (k := k) e Q' y W ≤ monomialSubalgebra e ⊤ y W) :
    letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
    ∀ w : monomialSubalgebra (k := k) e ⊤ y W, IsIntegral (monomialSubalgebra (k := k) e Q' y W) w → (w : K) ∈ monomialSubalgebra (k := k) e Q' y W := by
  let _ := (Subalgebra.inclusion h).toRingHom.toAlgebra
  intro w hw
  have : NoZeroDivisors (ModelRing k r c d) :=
    Function.Injective.noZeroDivisors _ (evalAlgHom_injective e y W hL) (map_zero _) (map_mul _)
  have hcomp : (algebraMap (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) (ModelRing k r c d)).comp (supportedSubalgebraEquiv e Q' y W hL).symm.toRingHom =
      (modelRingEquiv e y W hL).symm.toRingHom.comp (algebraMap (monomialSubalgebra (k := k) e Q' y W) (monomialSubalgebra (k := k) e ⊤ y W)) := by
    refine RingHom.ext fun p => (modelRingEquiv e y W hL).injective (Subtype.ext ?_)
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, modelRingEquiv_apply_coe]
    rw [algebraMap_supportedSubalgebra_apply, algebraMap_of_le_apply, ← supportedSubalgebraEquiv_apply_coe e Q' y W hL, RingEquiv.apply_symm_apply]
  have key := IsIntegral.map_of_comp_eq (R := monomialSubalgebra (k := k) e Q' y W) (S := monomialSubalgebra (k := k) e ⊤ y W)
    (T := (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) (U := ModelRing k r c d) _ _ hcomp hw
  have hm := mem_supportedSubalgebra_of_isIntegral_of_saturated hsat key
  have hwz : (w : K) = evalAlgHom (k := k) e y W ((modelRingEquiv e y W hL).symm.toRingHom w) := by
    rw [← modelRingEquiv_apply_coe e y W hL]
    simp
  rw [hwz]
  exact evalAlgHom_mem_monomialSubalgebra e Q' y W ⟨_, hm⟩
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
