import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace MonomialNonUnits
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

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem laurentMonomial_mem_nonUnitsIn_of_ne_zero {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (h0 : a ≠ 0) : laurentMonomial C.e a ∈ nonUnitsIn R := by
  rw [C.maxl]
  exact Submodule.subset_span (Set.mem_union_left _ ⟨a, ha, h0, rfl⟩)

theorem laurentMonomial_mem_of_mem_monoid {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0; rw [laurentMonomial_zero]; exact R.one_mem
  · exact (laurentMonomial_mem_nonUnitsIn_of_ne_zero C ha h0).1

theorem laurentMonomial_mem_nonUnitsIn_iff {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    laurentMonomial C.e a ∈ nonUnitsIn R ↔ a ≠ 0 := by
  refine ⟨fun h h0 => ?_, laurentMonomial_mem_nonUnitsIn_of_ne_zero C ha⟩
  subst h0
  rw [laurentMonomial_zero] at h
  exact h.2 (isUnitIn_one R)

theorem subset_radicalIn_laurentMonomial {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hπ : πR ⊆ R) {a : Fin C.r → ℤ}
    (ha : a ∈ C.Q) : πR ⊆ radicalIn R {laurentMonomial C.e a} := by
  intro f hf
  obtain ⟨a₀, -, hn, hrad⟩ := C.bdry
  have hf' : f ∈ radicalIn R πR := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hf'
  obtain ⟨hfR, n, hfn⟩ := hf'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hfn
  obtain ⟨m, hm⟩ := hn a ha
  have hb : laurentMonomial C.e (m • a₀ - a) ∈ R := laurentMonomial_mem_of_mem_monoid C hm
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

end MonomialNonUnits

section
variable (k : Type u) [Field k]

theorem laurentMonomial_mem_monomials_of_subset : ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K),
    IsPoint R → π R ⊆ R → ∀ (C : LogCoordinates R (π R)), ∀ a ∈ C.Q,
      laurentMonomial C.e a ∈ monomials π R ∧ (laurentMonomial C.e a ∈ nonUnitsIn R ↔ a ≠ 0) := by
  intro K _ _ π R _ hπ C a ha
  exact ⟨⟨MonomialNonUnits.laurentMonomial_mem_of_mem_monoid C ha, MonomialNonUnits.laurentMonomial_ne_zero _ _, MonomialNonUnits.subset_radicalIn_laurentMonomial C hπ ha⟩, MonomialNonUnits.laurentMonomial_mem_nonUnitsIn_iff C ha⟩

theorem monomialsMemMono_of_finiteCharPos (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) : MonomialsMemMono k :=
  laurentMonomial_mem_monomials_of_subset k

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
