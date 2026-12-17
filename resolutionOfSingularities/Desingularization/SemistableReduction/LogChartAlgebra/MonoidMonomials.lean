import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace ConeMonomials
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 :=
  Units.ne_zero _

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  simp [laurentMonomial]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_add]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => simp [laurentMonomial_zero]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

theorem isU_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem laurentMonomial_mem_nonU_of_ne_zero {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (h0 : a ≠ 0) : laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact Submodule.subset_span (Set.mem_union_left _ ⟨a, ha, h0, rfl⟩)

theorem laurentMonomial_mem_of_mem_cone {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0; rw [laurentMonomial_zero]; exact R.one_mem
  · exact (laurentMonomial_mem_nonU_of_ne_zero C ha h0).1

theorem laurentMonomial_mem_nonU_iff {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R ↔ a ≠ 0 := by
  refine ⟨fun h h0 => ?_, laurentMonomial_mem_nonU_of_ne_zero C ha⟩
  subst h0
  rw [laurentMonomial_zero] at h
  exact h.2 (isU_one R)

theorem subset_rad_laurentMonomial {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hπ : πR ⊆ R) {a : Fin C.r → ℤ}
    (ha : a ∈ C.Q) : πR ⊆ Desingularization.LogRegularModels.radical R {laurentMonomial C.e a} := by
  intro f hf
  obtain ⟨a₀, -, hn, hrad⟩ := C.bdry
  have hf' : f ∈ Desingularization.LogRegularModels.radical R πR := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hf'
  obtain ⟨hfR, n, hfn⟩ := hf'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hfn
  obtain ⟨m, hm⟩ := hn a ha
  have hb : laurentMonomial C.e (m • a₀ - a) ∈ R := laurentMonomial_mem_of_mem_cone C hm
  have hsplit : laurentMonomial C.e (m • a₀) = laurentMonomial C.e a * laurentMonomial C.e (m • a₀ - a) := by
    rw [← laurentMonomial_add]; congr 1; abel
  refine ⟨hfR, n * m, ?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨g ^ m * ⟨_, hb⟩, ?_⟩
  have hg' : (g : K) * laurentMonomial C.e a₀ = f ^ n := by
    rw [← hg]; rfl
  rw [pow_mul, ← hg']
  change ((g : K) ^ m * laurentMonomial C.e (m • a₀ - a)) * laurentMonomial C.e a = _
  rw [mul_pow, ← laurentMonomial_nsmul, hsplit]
  ring

end ConeMonomials

section
variable (k : Type u) [Field k]

theorem laurentMonomial_mem_mono_and_nonU_iff_of_subset : ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
    IsPoint R → π R ⊆ R → ∀ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)), ∀ a ∈ C.Q,
      laurentMonomial C.e a ∈ Desingularization.LogRegularModels.monomials π R ∧ (laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R ↔ a ≠ 0) := by
  intro K _ _ π R _ hπ C a ha
  exact ⟨⟨ConeMonomials.laurentMonomial_mem_of_mem_cone C ha, ConeMonomials.laurentMonomial_ne_zero _ _, ConeMonomials.subset_rad_laurentMonomial C hπ ha⟩, ConeMonomials.laurentMonomial_mem_nonU_iff C ha⟩

theorem monoidMonomialsAreMonomial_of_subalgebraSpectrumProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : MonoidMonomialsAreMonomial k :=
  laurentMonomial_mem_mono_and_nonU_iff_of_subset k

end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
