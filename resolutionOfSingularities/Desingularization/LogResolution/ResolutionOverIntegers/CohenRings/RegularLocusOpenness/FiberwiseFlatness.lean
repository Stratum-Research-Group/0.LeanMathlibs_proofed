import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatnessOverJacobsonIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
open TensorProduct LinearMap IsLocalRing

universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity

theorem flatOfFlatOverBaseAndFiber : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFlatOverBaseAndClosedFiber.{u,v,w} := by
  intro A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF
  let m : Ideal A := maximalIdeal A
  let IB : Ideal B := m.map (algebraMap A B)
  have hIB : IB.map (algebraMap B C) ≤ maximalIdeal C :=
    (Ideal.map_mono (IsLocalRing.map_maximalIdeal_le (algebraMap A B))).trans
      (IsLocalRing.map_maximalIdeal_le (algebraMap B C))
  have hF' := LocalFlatnessCriterion.flat_quotient_smul_top_of_flat_quotient_map B C IB hF
  refine localFlatnessCriterion B C C IB hIB hF' ?_
  let ι : m →ₗ[A] IB :=
    { toFun := fun a => ⟨algebraMap A B a, Ideal.mem_map_of_mem _ a.2⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun r a => by ext; simp [Algebra.smul_def] }
  let α : m ⊗[A] C →ₗ[A] IB ⊗[B] C :=
    (TensorProduct.mapOfCompatibleSMul B A A IB C) ∘ₗ (ι.rTensor C)
  have hα : Function.Surjective α := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul j c =>
      obtain ⟨j, hj⟩ := j
      have hj' : j ∈ Ideal.span ((algebraMap A B) '' (m : Set A)) := hj
      revert hj c
      induction hj' using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        intro c hj
        exact ⟨(⟨a, ha⟩ : m) ⊗ₜ c, rfl⟩
      | zero =>
        intro c hj
        exact ⟨0, by rw [map_zero]; exact (zero_tmul IB c).symm⟩
      | add y z hy hz ihy ihz =>
        intro c hj
        obtain ⟨w1, h1⟩ := ihy c hy
        obtain ⟨w2, h2⟩ := ihz c hz
        exact ⟨w1 + w2, by rw [map_add, h1, h2, ← add_tmul]; rfl⟩
      | smul b y hy ih =>
        intro c hj
        obtain ⟨w, hw⟩ := ih (b • c) hy
        exact ⟨w, by rw [hw, ← smul_tmul]; rfl⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
  have hA : Function.Injective (TensorProduct.lift ((LinearMap.lsmul A C).comp m.subtype)) :=
    Module.Flat.iff_lift_lsmul_comp_subtype_injective.mp inferInstance
      (IsNoetherian.noetherian m)
  have hcomp : ∀ w : m ⊗[A] C,
      TensorProduct.lift ((LinearMap.lsmul B C).comp IB.subtype) (α w) =
        TensorProduct.lift ((LinearMap.lsmul A C).comp m.subtype) w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp [α, ι, algebraMap_smul]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  intro z1 z2 hz
  obtain ⟨w1, rfl⟩ := hα z1
  obtain ⟨w2, rfl⟩ := hα z2
  rw [hcomp, hcomp] at hz
  rw [hA hz]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
