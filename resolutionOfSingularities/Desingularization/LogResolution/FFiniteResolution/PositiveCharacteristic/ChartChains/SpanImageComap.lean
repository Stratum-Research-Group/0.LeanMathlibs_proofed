import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.MonomialGenerator
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem span_image_mul_right (O : Subalgebra k K) (X : Set K) (q : K) :
    Submodule.span O ((fun g => g * q) '' X) = Submodule.span O X * Submodule.span O {q} := by
  rw [← span_products_eq_span_mul_span]
  congr 1
  ext f
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, q, rfl, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact ⟨a, ha, rfl⟩

theorem span_image_span_comap (h : K →ₐ[k] K') (O : Subalgebra k K') (X : Set K) :
    Submodule.span O (h '' (Submodule.span (O.comap h) X : Set K)) = Submodule.span O (h '' X) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (Submodule.subset_span)))
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_span_image_of_mem_span_comap h O hx

theorem span_image_eq_of_span_comap_eq (h : K →ₐ[k] K') (O : Subalgebra k K') {X Y : Set K}
    (e : Submodule.span (O.comap h) X = Submodule.span (O.comap h) Y) :
    Submodule.span O (h '' X) = Submodule.span O (h '' Y) := by
  rw [← span_image_span_comap h O X, e, span_image_span_comap]
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem span_eq_of_integralClosureIdeal_eq (hL : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {R O : Subalgebra k K}
    {I I' : Set K} (hR : spanIn R I = I) (hR' : spanIn R I' = I') (e : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I') (hO : IsValuationSubalgebra O)
    (hRO : R ≤ O) : Submodule.span O I = Submodule.span O I' := by
  have key : ∀ {X Y : Set K}, spanIn R X = X → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R X = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R Y →
      Submodule.span O X ≤ Submodule.span O Y := by
    intro X Y hX eXY
    rw [Submodule.span_le]
    intro x hx
    have h1 : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R X := (hL.icl.span (R := R) (I := X)).2.2.1 (by rw [hX]; exact hx)
    rw [eXY] at h1
    exact (hL.icl.val.1 h1) O hO hRO
  exact le_antisymm (key hR e) (key hR' e.symm)
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
