import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayIntegrality
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

section
variable {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR)

theorem monomial_add (a b : Fin C.r → ℤ) : C.monomial (a + b) = C.monomial a * C.monomial b := by
  simp only [LogCoordinates.monomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem monomial_zero : C.monomial 0 = 1 := by simp [LogCoordinates.monomial]

theorem monomial_nsmul (n : ℕ) (a : Fin C.r → ℤ) : C.monomial (n • a) = C.monomial a ^ n := by
  induction n with
  | zero => simp [monomial_zero]
  | succ n ih => rw [succ_nsmul, monomial_add, ih, pow_succ]

theorem monomial_ne_zero (a : Fin C.r → ℤ) : C.monomial a ≠ 0 := Units.ne_zero _

theorem monomial_sum_nsmul {ι : Type*} (s : Finset ι) (n : ι → ℕ) (v : ι → Fin C.r → ℤ) :
    C.monomial (∑ i ∈ s, n i • v i) = ∏ i ∈ s, C.monomial (v i) ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, monomial_add, monomial_nsmul, ih]

theorem monomial_mem {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : C.monomial a ∈ R := C.mem a ha

theorem spanIn_subset {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

theorem mem_spanIn_singleton_iff {x g : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, Subalgebra.smul_def r g⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, Subalgebra.smul_def _ g⟩

theorem monomial_mem_boundaryMonoid {π : IdealSheaf k K} (D : LogCoordinates R (π R)) (hπ : π R ⊆ R) {a : Fin D.r → ℤ} (ha : a ∈ D.Q) :
    D.monomial a ∈ boundaryMonoid π R := by
  refine ⟨monomial_mem D ha, monomial_ne_zero D a, fun x hx => ?_⟩
  obtain ⟨a₀, -, hA, hrad⟩ := D.bdry
  have hx' : x ∈ radicalIn R (π R) := ⟨hπ hx, 1, by rw [pow_one]; exact Submodule.subset_span hx⟩
  rw [hrad] at hx'
  obtain ⟨hxR, n, hn⟩ := hx'
  obtain ⟨N, hN⟩ := hA a ha
  obtain ⟨r, hr, hrx⟩ := (mem_spanIn_singleton_iff).1 hn
  refine ⟨hxR, n * N, (mem_spanIn_singleton_iff).2 ⟨r ^ N * D.monomial (N • a₀ - a), R.mul_mem (R.pow_mem hr N) (monomial_mem D hN), ?_⟩⟩
  have h1 : D.monomial (N • a₀) = D.monomial (N • a₀ - a) * D.monomial a := by rw [← monomial_add, sub_add_cancel]
  have h2 : D.monomial (N • a₀) = D.monomial a₀ ^ N := monomial_nsmul D N a₀
  change x ^ (n * N) = _
  rw [pow_mul, hrx, mul_pow]
  change r ^ N * D.monomial a₀ ^ N = r ^ N * D.monomial (N • a₀ - a) * D.monomial a
  rw [← h2, h1, mul_assoc]

theorem monomial_mem_maximalIdeal [IsLocalRing R] {a : Fin C.r → ℤ} (ha : a ∈ C.Q) (h0 : a ≠ 0) :
    (⟨C.monomial a, monomial_mem C ha⟩ : R) ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  have hz' : C.monomial a * (z : K) = 1 := by simpa using congrArg (fun w : R => (w : K)) hz
  have hU : IsUnitIn R (C.monomial a) := ⟨monomial_mem C ha, monomial_ne_zero C a, by rw [← eq_inv_of_mul_eq_one_right hz']; exact z.2⟩
  exact h0 (C.inj a ha 0 C.Q.zero_mem (C.monomial a) hU (by simp [LogCoordinates.monomial]))

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents
