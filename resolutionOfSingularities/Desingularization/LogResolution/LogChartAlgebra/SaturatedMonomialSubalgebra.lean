import Desingularization.LogResolution.LogChartAlgebra.MonomialModelRing
open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem modelRingEval_mem_monomialSubalgebra_top (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (z : ModelRing k r c d) :
    modelRingEval (k := k) e y W z ∈ monomialSubalgebra (k := k) e ⊤ y W := by
  rw [← range_modelRingEval]
  exact AlgHom.mem_range_self _ z

theorem modelRingEval_mem_monomialSubalgebra (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (z : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) : modelRingEval (k := k) e y W z ∈ monomialSubalgebra (k := k) e Q' y W := by
  rw [← map_supportedSubalgebra_modelRingEval]
  exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

noncomputable def modelRingEquiv (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (hL : LinearIndependent k (modelMonomial e y W)) :
    ModelRing k r c d ≃+* monomialSubalgebra (k := k) e ⊤ y W :=
  RingEquiv.ofBijective ((modelRingEval (k := k) e y W).toRingHom.codRestrict _ (modelRingEval_mem_monomialSubalgebra_top e y W)) (by
    refine ⟨fun a b hab => modelRingEval_injective e y W hL (congrArg Subtype.val hab), fun w => ?_⟩
    have hw' : (w : K) ∈ (modelRingEval (k := k) e y W).range := by rw [range_modelRingEval]; exact w.2
    obtain ⟨z, hz⟩ := hw'
    exact ⟨z, Subtype.ext hz⟩)

theorem modelRingEquiv_apply_coe (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (hL : LinearIndependent k (modelMonomial e y W))
    (z : ModelRing k r c d) : (modelRingEquiv e y W hL z : K) = modelRingEval (k := k) e y W z := rfl

noncomputable def supportedSubalgebraEquiv (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hL : LinearIndependent k (modelMonomial e y W)) : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) ≃+* monomialSubalgebra (k := k) e Q' y W :=
  RingEquiv.ofBijective (((modelRingEval (k := k) e y W).toRingHom.comp
      (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)).val.toRingHom).codRestrict _ (modelRingEval_mem_monomialSubalgebra e Q' y W)) (by
    refine ⟨fun a b hab => Subtype.ext (modelRingEval_injective e y W hL (congrArg Subtype.val hab)), fun w => ?_⟩
    have hw' : (w : K) ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)).map (modelRingEval (k := k) e y W) := by
      rw [map_supportedSubalgebra_modelRingEval]; exact w.2
    obtain ⟨z, hz, hzw⟩ := Subalgebra.mem_map.1 hw'
    exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩)

theorem supportedSubalgebraEquiv_apply_coe (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hL : LinearIndependent k (modelMonomial e y W)) (z : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) :
    (supportedSubalgebraEquiv e Q' y W hL z : K) = modelRingEval (k := k) e y W z := rfl

theorem algebraMap_supportedSubalgebra_apply (Q' : AddSubmonoid (Fin r → ℤ)) (x : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) :
    algebraMap (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) (ModelRing k r c d) x = (x : ModelRing k r c d) := rfl

theorem algebraMap_inclusion_apply (A B : Subalgebra k K) (h : A ≤ B) (p : A) :
    letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
    ((algebraMap A B p : B) : K) = (p : K) := rfl

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
