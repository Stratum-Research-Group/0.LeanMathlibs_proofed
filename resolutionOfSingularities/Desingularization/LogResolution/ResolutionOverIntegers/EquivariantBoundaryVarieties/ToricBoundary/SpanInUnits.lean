import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem one_mem_spanIn_of_isUnitIn_mem {R : Subalgebra k K} {S : Set K} {b : K} (hb : IsUnitIn R b) (hbS : b ∈ spanIn R S) :
    (1 : K) ∈ spanIn R S := by
  have e1 : (1 : K) = (⟨b⁻¹, hb.2.2⟩ : R) • b := by
    show (1 : K) = b⁻¹ * b
    rw [inv_mul_cancel₀ hb.2.1]
  rw [e1]
  unfold spanIn at hbS ⊢
  rw [SetLike.mem_coe] at hbS ⊢
  exact Submodule.smul_mem _ _ hbS

theorem isUnitIn_of_one_mem_radicalIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) (h : (1 : K) ∈ radicalIn R {m}) : IsUnitIn R m := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow] at hn
  obtain ⟨s, hs, hsm⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 hn
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hsm
    exact one_ne_zero hsm
  refine ⟨hm, hm0, ?_⟩
  have hinv : m⁻¹ = s := (eq_inv_of_mul_eq_one_left hsm.symm).symm
  rw [hinv]
  exact hs

theorem isUnitIn_left_of_mul {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : IsUnitIn R (a * b)) : IsUnitIn R a := by
  have ha0 : a ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
  refine ⟨ha, ha0, ?_⟩
  have hinv : a⁻¹ = b * (a * b)⁻¹ := by
    have hb0 : b ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
    field_simp
  rw [hinv]
  exact R.mul_mem hb h.2.2

theorem one_mem_radicalIn_of_one_mem_spanIn {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ spanIn R I) : (1 : K) ∈ radicalIn R I :=
  ⟨R.one_mem, 1, by rw [pow_one]; exact h⟩

theorem isUnitIn_unitMonomial_of_isUnitIn {R : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {a₀ : Fin r → ℤ}
    (hmem : ∀ a ∈ Q, unitMonomial e a ∈ R) (hord : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hu : IsUnitIn R (unitMonomial e a₀)) : ∀ a, IsUnitIn R (unitMonomial e a) := by
  have hQ : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) := by
    intro a ha
    obtain ⟨n, hn⟩ := hord a ha
    refine isUnitIn_left_of_mul (hmem a ha) (hmem _ hn) ?_
    rw [← unitMonomial_add, add_sub_cancel, unitMonomial_nsmul]
    exact isUnitIn_pow hu n
  intro a
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_eq_sub_of_closure_eq_top hgen a
  rw [unitMonomial_sub]
  exact isUnitIn_div (hQ c₁ hc₁) (hQ c₂ hc₂)

theorem eq_zero_of_mem_monoid_of_one_mem_spanIn {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (h1 : (1 : K) ∈ spanIn R πR) :
    ∀ a ∈ C.Q, a = 0 := by
  obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
  have h1r : (1 : K) ∈ radicalIn R πR := one_mem_radicalIn_of_one_mem_spanIn h1
  rw [hrad] at h1r
  have hu : IsUnitIn R (unitMonomial C.e a₀) := isUnitIn_of_one_mem_radicalIn (C.mem a₀ ha₀) h1r
  intro a ha
  have hU : IsUnitIn R (unitMonomial C.e a) :=
    isUnitIn_unitMonomial_of_isUnitIn (e := C.e) (Q := C.Q) (fun b hb => C.mem b hb) hord C.gen hu a
  exact C.inj a ha 0 C.Q.zero_mem _ hU (by
    show unitMonomial C.e a = unitMonomial C.e a * unitMonomial C.e 0
    rw [unitMonomial_zero, mul_one])

theorem exists_logCoordinates_monomial_of_one_mem_spanIn {π : IdealSheaf k K} {R' : Subalgebra k K} (C' : LogCoordinates R' (π R')) (h1 : (1 : K) ∈ spanIn R' (π R'))
    {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (hU : ∀ a, IsUnitIn R' (unitMonomial e a)) :
    ∃ (C : LogCoordinates R' (π R')) (φ : (Fin r → ℤ) →+ (Fin C.r → ℤ)), C.Q = Q.map φ ∧
      ∀ a, IsUnitIn R' (LocalToricChart.monomial e a / LocalToricChart.monomial C.e (φ a)) := by
  refine ⟨C', 0, ?_, fun a => ?_⟩
  · ext x
    constructor
    · intro hx
      rw [eq_zero_of_mem_monoid_of_one_mem_spanIn C' h1 x hx]
      exact ⟨0, Q.zero_mem, rfl⟩
    · rintro ⟨a, -, rfl⟩
      exact C'.Q.zero_mem
  · show IsUnitIn R' (unitMonomial e a / unitMonomial C'.e 0)
    rw [unitMonomial_zero, div_one]
    exact hU a

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
