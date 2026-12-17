import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ExtendedGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped Pointwise
universe u

namespace ExtendedGrading
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isHomogeneous_of_mem_pow {j : ℕ} {G : TorusGrading k K j} {S : Set K} (hS : ∀ s ∈ S, IsHomogeneous G s) (n : ℕ) :
    ∀ p ∈ S ^ n, IsHomogeneous G p := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero, Set.mem_one] at hp
    subst hp
    exact ⟨0, G.one⟩
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hp
    obtain ⟨l, hl⟩ := ih a ha
    obtain ⟨l', hl'⟩ := hS b hb
    exact ⟨l + l', G.mul _ _ _ _ hl hl'⟩

theorem pow_subset_of_subset {B : Subalgebra k K} {S : Set K} (hS : S ⊆ B) (n : ℕ) : S ^ n ⊆ B := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero, Set.mem_one] at hp
    subst hp
    exact B.one_mem
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hp
    exact B.mul_mem (ih ha) (hS hb)

theorem idealPow_eq_spanIn_pow {J : IdealSheaf k K} {R : Subalgebra k K} {S : Set K} (h : J R = spanIn R S) (n : ℕ) :
    idealPow J n R = spanIn R (S ^ n) := by
  show ((Submodule.span R (J R) ^ n : Submodule R K) : Set K) = (Submodule.span R (S ^ n) : Set K)
  rw [h]
  show ((Submodule.span R (Submodule.span R S : Set K) ^ n : Submodule R K) : Set K) = _
  rw [Submodule.span_span, Submodule.span_pow]

variable [FaithfulSMul k K]

theorem exists_mul_mem_spanIn_of_forall_mem_localizationAt (hb : ChartAxioms k) {B : Subalgebra k K} {U : Set K} (hU1 : (1 : K) ∈ U)
    (hUm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) {P : Set K} {x : K}
    (hx : ∀ Q : Ideal B, Q.IsPrime → (∀ u ∈ U, ∀ h : u ∈ B, (⟨u, h⟩ : B) ∉ Q) → x ∈ spanIn (localizationAt B Q) P) :
    ∃ u ∈ U, u * x ∈ spanIn B P := by
  by_contra hne
  push Not at hne
  let c : Ideal B :=
    { carrier := {β | (β : K) * x ∈ spanIn B P}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : B) : K) * x ∈ Submodule.span B P
        rw [Subalgebra.coe_add, add_mul]
        exact Submodule.add_mem _ ha hb
      zero_mem' := by
        show ((0 : B) : K) * x ∈ Submodule.span B P
        rw [Subalgebra.coe_zero, zero_mul]
        exact Submodule.zero_mem _
      smul_mem' := fun c' {β} hβ => by
        show ((c' • β : B) : K) * x ∈ Submodule.span B P
        rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
        exact Submodule.smul_mem (Submodule.span B P) c' hβ }
  let M : Submonoid B :=
    { carrier := {β | (β : K) ∈ U}
      one_mem' := by
        show ((1 : B) : K) ∈ U
        rw [Subalgebra.coe_one]
        exact hU1
      mul_mem' := fun {a b} ha hb => by
        show ((a * b : B) : K) ∈ U
        rw [Subalgebra.coe_mul]
        exact hUm _ ha _ hb }
  have hdis : Disjoint (c : Set B) M := Set.disjoint_left.2 fun β hc hm => hne _ hm hc
  obtain ⟨Q, hQ, hcQ, hQM⟩ := Ideal.exists_le_prime_disjoint (S := M) (disjoint := hdis)
  have hxQ := hx Q hQ (fun u hu h hmem => Set.disjoint_left.1 hQM hmem (show (⟨u, h⟩ : B) ∈ M from hu))
  have hspec : localizationAt B Q ∈ spec B := ⟨Q, hQ, rfl⟩
  obtain ⟨-, hloc⟩ := hb.spec_iff.1 hspec
  obtain ⟨β, hβB, hβU, hβx⟩ := (hb.span_loc hloc).1 hxQ
  have hβQ : (⟨β, hβB⟩ : B) ∈ Q := hcQ hβx
  exact LaurentAdjoin.not_isUnitIn_localizationAt_of_mem hQ hβQ hβU
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

theorem le_comapBase_localizationAt (hb : ChartAxioms k) {A : Subalgebra k K} {B : Subalgebra k K'} (hAB : ∀ a ∈ A, algebraMap K K' a ∈ B)
    {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ spec A) {Q : Ideal B}
    (hQU : ∀ a ∈ A, IsUnitIn R₀ a → ∀ h : algebraMap K K' a ∈ B, (⟨algebraMap K K' a, h⟩ : B) ∉ Q) :
    R₀ ≤ comapBase (K := K) (localizationAt B Q) := by
  intro x hx
  obtain ⟨-, hlocOf⟩ := hb.spec_iff.1 hR₀
  obtain ⟨a, ha, b, hbA, hbU, rfl⟩ := hlocOf.2 x hx
  show algebraMap K K' (a / b) ∈ localizationAt B Q
  rw [map_div₀, div_eq_mul_inv]
  have hbQ := hQU b hbA hbU (hAB b hbA)
  exact mul_mem (Algebra.subset_adjoin (Or.inl (hAB a ha))) (LaurentAdjoin.isUnitIn_localizationAt_of_not_mem hbQ).2.2
end
end ExtendedGrading
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
