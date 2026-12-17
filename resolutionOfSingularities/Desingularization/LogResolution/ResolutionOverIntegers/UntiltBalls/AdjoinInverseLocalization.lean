import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseChart
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

noncomputable abbrev adjoinInvAlgebra (A : Subalgebra k K) (f : K) : Algebra A (adjoinInv A f) :=
  (Subalgebra.inclusion (le_adjoinInv A f)).toRingHom.toAlgebra

theorem isLocalization_away_adjoinInv {A : Subalgebra k K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    @IsLocalization.Away A _ ⟨f, hf⟩ (adjoinInv A f) _ (adjoinInvAlgebra A f) := by
  let _ := adjoinInvAlgebra A f
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · obtain ⟨_, n, rfl⟩ := y
    refine ⟨⟨algebraMap A (adjoinInv A f) (⟨f, hf⟩ ^ n), ⟨(f⁻¹) ^ n, pow_mem (inv_mem_adjoinInv A f) n⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      show f ^ n * (f⁻¹) ^ n = 1
      rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
    · apply Subtype.ext
      show (f⁻¹) ^ n * f ^ n = 1
      rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
  · obtain ⟨n, hn⟩ := (mem_adjoinInv_iff hf h0).1 z.2
    refine ⟨(⟨f ^ n * z, hn⟩, ⟨⟨f, hf⟩ ^ n, n, rfl⟩), ?_⟩
    apply Subtype.ext
    show (z : K) * f ^ n = f ^ n * z
    ring
  · have h' : (x : K) = y := congrArg (fun z : adjoinInv A f => (z : K)) h
    simp only [OneMemClass.coe_one, one_mul]
    exact Subtype.ext h'

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
