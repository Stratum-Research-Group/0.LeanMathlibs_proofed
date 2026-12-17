import Desingularization.SemistableReduction.LogChartAlgebra.HomogeneousComponents
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
universe u
variable {k : Type u} [Field k] {r c d : ℕ}

theorem mem_supportedSubalgebra_of_isIntegral_of_saturated {Q' : AddSubmonoid (Fin r → ℤ)}
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q' → a ∈ Q') {z : ModelRing k r c d}
    (hz : IsIntegral (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) z) : z ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) := by
  classical
  let ι : ModelRing k r c d →+* ModelRing (AlgebraicClosure k) r c d :=
    AddMonoidAlgebra.mapRingHom (ExponentMonoid r c d) (algebraMap k (AlgebraicClosure k))
  have hsupp : ∀ x t, (ι x).coeff t ≠ 0 ↔ x.coeff t ≠ 0 := fun x t => by
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    exact map_ne_zero_iff _ (algebraMap k (AlgebraicClosure k)).injective
  have hB : ∀ x ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)),
      ι x ∈ (supportedSubalgebra Q' : Subalgebra (AlgebraicClosure k) (ModelRing (AlgebraicClosure k) r c d)) := by
    intro x hx t ht
    exact hx t (Finsupp.mem_support_iff.2 ((hsupp x t).1 (Finsupp.mem_support_iff.1 ht)))
  let f : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) →+*
      (supportedSubalgebra Q' : Subalgebra (AlgebraicClosure k) (ModelRing (AlgebraicClosure k) r c d)) :=
    ι.restrict _ _ (fun x hx => hB x hx)
  have hzL : IsIntegral (supportedSubalgebra Q' : Subalgebra (AlgebraicClosure k) (ModelRing (AlgebraicClosure k) r c d)) (ι z) :=
    IsIntegral.map_of_comp_eq f ι (RingHom.ext fun _ => rfl) hz
  have hm := mem_supportedSubalgebra_of_isIntegral (k := AlgebraicClosure k) hsat hzL
  intro t ht
  exact hm t (Finsupp.mem_support_iff.2 ((hsupp z t).2 (Finsupp.mem_support_iff.1 ht)))

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
