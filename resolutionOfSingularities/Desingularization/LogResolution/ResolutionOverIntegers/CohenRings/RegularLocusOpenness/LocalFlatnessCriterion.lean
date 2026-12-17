import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatnessOverJacobsonIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
open TensorProduct LinearMap

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity

theorem flatOfFlatModRegularElement : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFlatModRegularElement.{u} := by
  intro R S _ _ _ _ _ x _hxR hxS hxJ hF
  have hIB : (Ideal.span {x}).map (algebraMap R S) ≤ Ideal.jacobson ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact hxJ
  have hF' := LocalFlatnessCriterion.flat_quotient_smul_top_of_flat_quotient_map R S (Ideal.span {x}) hF
  refine LocalFlatnessCriterion.flat_of_le_jacobson_of_flat_quotient R S S (Ideal.span {x}) hIB hF' ?_
  let g : R →ₗ[R] Ideal.span {x} :=
    LinearMap.toSpanSingleton R _ ⟨x, Ideal.mem_span_singleton_self x⟩
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨a, Subtype.ext (by simp [g])⟩
  have hcomp : ∀ w : R ⊗[R] S,
      TensorProduct.lift ((LinearMap.lsmul R S).comp (Ideal.span {x}).subtype) (g.rTensor S w) =
        algebraMap R S x * TensorProduct.lid R S w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul r s => simp [g, Algebra.smul_def, map_mul, mul_comm, mul_left_comm, mul_assoc]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
  intro z1 z2 hz
  obtain ⟨w1, rfl⟩ := LinearMap.rTensor_surjective S hg z1
  obtain ⟨w2, rfl⟩ := LinearMap.rTensor_surjective S hg z2
  rw [hcomp, hcomp] at hz
  have h12 : TensorProduct.lid R S w1 = TensorProduct.lid R S w2 := hxS hz
  rw [(TensorProduct.lid R S).injective h12]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
