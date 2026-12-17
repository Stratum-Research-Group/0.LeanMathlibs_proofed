import Foliation.Curves.GlobalStep.TauGeneratorsIntegral
import Foliation.Curves.GlobalStep.ValueInequalitiesFromInclusion
import Foliation.Curves.GlobalStep.TwistedDerivPowerGluedIdeal
import Foliation.Curves.GlobalStep.TwistedDerivPowerComparison
import Foliation.Curves.GlobalStep.KummerRootDerivation
import Foliation.Curves.GlobalStep.ExtensionValuationRings
import Foliation.Curves.GlobalStep.RootChartExistence
import Foliation.Curves.GlobalStep.SpreadingOfDeltaEquation
import Foliation.Curves.GlobalStep.KummerCoverDerivation
import Foliation.Curves.GlobalStep.IntegralClosureOfChart

namespace Foliation.Curves.GlobalStep.GluingBlowupData
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_pow_of_forall_mem {O R : Subalgebra k K} (hRO : R ≤ O) {S : Set K} {g : K}
    (hS : ∀ s ∈ S, s ∈ spanIn O {g}) : ∀ M : ℕ, ∀ z ∈ (Submodule.span R S) ^ M, z ∈ spanIn O {g ^ M}
  | 0, z, hz => by
    rw [pow_zero, Submodule.mem_one] at hz
    obtain ⟨r, rfl⟩ := hz
    rw [pow_zero, mem_spanIn_singleton]
    exact ⟨(r : K), hRO r.2, (mul_one _).symm⟩
  | M + 1, z, hz => by
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · have h1 := mem_spanIn_pow_of_forall_mem hRO hS M a ha
      have h2 : b ∈ spanIn O {g} := by
        induction hb using Submodule.span_induction with
        | mem y hy => exact hS y hy
        | zero => exact Submodule.zero_mem _
        | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
        | smul r y _ hy =>
          rw [mem_spanIn_singleton] at hy ⊢
          obtain ⟨v, hv, rfl⟩ := hy
          exact ⟨r * v, O.mul_mem (hRO r.2) hv, by rw [Subalgebra.smul_def, smul_eq_mul]; ring⟩
      rw [mem_spanIn_singleton] at h1 h2 ⊢
      obtain ⟨u, hu, rfl⟩ := h1
      obtain ⟨v, hv, rfl⟩ := h2
      exact ⟨u * v, O.mul_mem hu hv, by ring⟩
    · exact Submodule.add_mem _ ha hb

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem exists_mem_pow_of_mem_span_pow {A' : Subalgebra k L} (I : Ideal A') (T : Set L) (hT : ∀ y ∈ T, ∃ x ∈ I, (x : L) = y) :
    ∀ n : ℕ, ∀ z ∈ (Submodule.span A' T) ^ n, ∃ x ∈ I ^ n, (x : L) = z
  | 0, z, hz => by
    rw [pow_zero, Submodule.mem_one] at hz
    obtain ⟨a, rfl⟩ := hz
    exact ⟨a, by rw [pow_zero, Ideal.one_eq_top]; trivial, rfl⟩
  | n + 1, z, hz => by
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨x, hx, rfl⟩ := exists_mem_pow_of_mem_span_pow I T hT n a ha
      obtain ⟨y, hy, rfl⟩ := exists_mem_ideal_of_mem_span I hT hb
      exact ⟨x * y, by rw [pow_succ]; exact Ideal.mul_mem_mul hx hy, by rw [Subalgebra.coe_mul]⟩
    · obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact ⟨x + y, Ideal.add_mem _ hx hy, rfl⟩

theorem mem_span_image_pow_of_mem_pow {A' O3 : Subalgebra k L} (hA'O : A' ≤ O3) (N : Submodule A' L) {R : Subalgebra k K}
    (hRO : imageInExtension R ≤ O3) (P : Set K) (hP : ∀ z ∈ N, z ∈ Submodule.span O3 (algebraMap K L '' P)) :
    ∀ M : ℕ, ∀ z ∈ N ^ M,
      z ∈ Submodule.span O3 (algebraMap K L '' (((Submodule.span R P) ^ M : Submodule R K) : Set K))
  | 0, z, hz => by
    rw [pow_zero, Submodule.mem_one] at hz
    obtain ⟨a, rfl⟩ := hz
    have h1 : (1 : K) ∈ (((Submodule.span R P) ^ 0 : Submodule R K) : Set K) := by
      rw [pow_zero, SetLike.mem_coe, Submodule.mem_one]; exact ⟨1, map_one _⟩
    have := Submodule.smul_mem (Submodule.span O3 (algebraMap K L '' (((Submodule.span R P) ^ 0 : Submodule R K) : Set K)))
      (⟨(a : L), hA'O a.2⟩ : O3) (Submodule.subset_span ⟨1, h1, rfl⟩)
    rw [Subalgebra.smul_def, smul_eq_mul, map_one, mul_one] at this
    exact this
  | M + 1, z, hz => by
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun a b ha hb => Submodule.add_mem _ ha hb)
    have h1 := mem_span_image_pow_of_mem_pow hA'O N hRO P hP M a ha
    have h2 := hP b hb
    have hmul := Submodule.mul_mem_mul h1 h2
    rw [Submodule.span_mul_span] at hmul
    refine (Submodule.span_mono ?_) hmul
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨x * y, ?_, map_mul (algebraMap K L) x y⟩
    rw [pow_succ]
    exact Submodule.mul_mem_mul hx (Submodule.subset_span hy)

end

end Foliation.Curves.GlobalStep.GluingBlowupData
