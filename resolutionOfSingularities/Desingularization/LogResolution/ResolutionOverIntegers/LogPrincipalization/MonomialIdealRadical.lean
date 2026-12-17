import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryStratumIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {y f : K} : f ∈ spanIn R {y} ↔ ∃ a ∈ R, f = a * y := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem spanIn_singleton_subset_of_mem {R : Subalgebra k K} {y : K} {T : Set K} (hy : y ∈ spanIn R T) :
    spanIn R {y} ⊆ spanIn R T := by
  unfold spanIn at *
  intro f hf
  exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy)) hf

theorem monomial_add {r : ℕ} (x : Fin r → K) (a b : Fin r → ℕ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial x (a + b) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial x a * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial x b := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial, pow_add, Finset.prod_mul_distrib]

theorem monomial_mem {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R) (a : Fin r → ℕ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial x a ∈ R :=
  Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hx i) _

theorem monomial_one {r : ℕ} (x : Fin r → K) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial x 1 = ∏ i, x i := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial]
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} [IsLocalRing R]
  [IsNoetherianRing R] {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C)
include hS

theorem boundaryStratumIdeal_singleton_subset (i : Fin C.r) : boundaryStratumIdeal R C.boundaryEquation {i} ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation {a | 1 ≤ a i} := by
  unfold boundaryStratumIdeal Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal spanIn
  intro f hf
  refine (Submodule.span_le.mpr ?_) hf
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.subset_span ⟨Pi.single j 1, by simp, ?_⟩
  simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial, Pi.single_apply]

theorem mem_boundaryStratumIdeal_singleton_of_pow_mem {i : Fin C.r} {f : K} (hf : f ∈ R) {n : ℕ} (h : f ^ n ∈ boundaryStratumIdeal R C.boundaryEquation {i}) :
    f ∈ boundaryStratumIdeal R C.boundaryEquation {i} := by
  obtain ⟨h1, hp⟩ := boundaryStratumIdeal_isPrime C hS {i}
  induction n with
  | zero => exact absurd (by simpa using h) h1
  | succ n ih =>
    rw [pow_succ] at h
    rcases hp _ (Subalgebra.pow_mem _ hf n) _ hf h with h2 | h2
    · exact ih h2
    · exact h2

theorem mem_monomialIdeal_forall_of_forall {f : K} (hf : f ∈ R) (hi : ∀ i, f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation {a | 1 ≤ a i}) :
    f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation {a | ∀ i, 1 ≤ a i} := by
  classical
  have key : ∀ s : Finset (Fin C.r), f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation {a | ∀ i ∈ s, 1 ≤ a i} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal spanIn
      have e : f = (⟨f, hf⟩ : R) • Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation 0 := by
        simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial, Subalgebra.smul_def]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
    | insert j s hj ih =>
      have e : {a : Fin C.r → ℕ | ∀ i ∈ insert j s, 1 ≤ a i} = {a | 1 ≤ a j} ∩ {a | ∀ i ∈ s, 1 ≤ a i} := by
        ext a; simp
      rw [e, ← monomialIdeal_inter C hS]
      · exact ⟨hi j, ih⟩
      · intro a ha b hab; exact le_trans ha (hab j)
      · intro a ha b hab i hi'; exact le_trans (ha i hi') (hab i)
  simpa using key Finset.univ

theorem monomialIdeal_subset_spanIn_prod : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation {a | ∀ i, 1 ≤ a i} ⊆ spanIn R {∏ i, C.boundaryEquation i} := by
  have hx := boundaryEquation_mem C hS
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal
  intro f hf
  unfold spanIn at hf ⊢
  refine (Submodule.span_le.mpr ?_) hf
  rintro _ ⟨a, ha, rfl⟩
  have e : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation a = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation (a - 1) * ∏ i, C.boundaryEquation i := by
    rw [← monomial_one, ← monomial_add]
    congr 1; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]; have := ha i; omega
  rw [e]
  show _ ∈ spanIn R {∏ i, C.boundaryEquation i}
  exact (mem_spanIn_singleton_iff (R := R) (y := ∏ i, C.boundaryEquation i)).mpr ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation (a - 1), monomial_mem hx _, rfl⟩

theorem radicalIn_eq_spanIn_prod_boundaryEquation : radicalIn R πR = spanIn R {∏ i, C.boundaryEquation i} := by
  have hx := boundaryEquation_mem C hS
  obtain ⟨a₀, ha₀, hcof, hrad⟩ := C.bdry
  have hnn : ∀ i, 0 ≤ a₀ i := (hS a₀).mp ha₀
  have hpos : ∀ i, 1 ≤ a₀ i := by
    intro i
    obtain ⟨n, hn⟩ := hcof (Pi.single i 1) ((hS _).mpr fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_apply, h])
    have := (hS _).mp hn i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at this
    by_contra h0
    have : a₀ i = 0 := by have := hnn i; omega
    simp_all
  set b : Fin C.r → ℕ := fun i => (a₀ i).toNat with hb
  have hE0 : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation b := by
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, show a₀ i = ((b i : ℕ) : ℤ) by simp [hb, Int.toNat_of_nonneg (hnn i)],
      zpow_natCast]
    rfl
  rw [hrad, hE0]
  ext f
  constructor
  · rintro ⟨hfR, n, hn⟩
    have hi : ∀ i, f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation {a | 1 ≤ a i} := by
      intro i
      refine boundaryStratumIdeal_singleton_subset C hS i (mem_boundaryStratumIdeal_singleton_of_pow_mem C hS hfR (n := n) ?_)
      refine spanIn_singleton_subset_of_mem ?_ hn
      have e : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation b = C.boundaryEquation i * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation (b - Pi.single i 1) := by
        have e1 : b = Pi.single i 1 + (b - Pi.single i 1) := by
          ext j
          by_cases h : j = i
          · subst h; simp [hb]; have := hpos j; omega
          · simp [Pi.single_apply, h]
        conv_lhs => rw [e1]
        rw [monomial_add]
        congr 1
        simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial, Pi.single_apply]
      rw [e, mul_comm]
      have h1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation (b - Pi.single i 1) * C.boundaryEquation i ∈ spanIn R {C.boundaryEquation i} :=
        (mem_spanIn_singleton_iff (R := R) (y := C.boundaryEquation i)).mpr ⟨_, monomial_mem hx _, rfl⟩
      exact spanIn_singleton_subset_of_mem (R := R) (y := C.boundaryEquation i) (T := C.boundaryEquation '' {i}) (Submodule.subset_span ⟨i, Set.mem_singleton i, rfl⟩) h1
    exact monomialIdeal_subset_spanIn_prod C hS (mem_monomialIdeal_forall_of_forall C hS hfR hi)
  · intro hf
    obtain ⟨ρ, hρ, rfl⟩ := (mem_spanIn_singleton_iff (R := R)).mp hf
    have hP : (∏ i, C.boundaryEquation i) ∈ R := Subalgebra.prod_mem _ fun i _ => hx i
    refine ⟨Subalgebra.mul_mem _ hρ hP, ∑ i, b i, ?_⟩
    have e : (ρ * ∏ i, C.boundaryEquation i) ^ (∑ i, b i) =
        (ρ ^ (∑ i, b i) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation (fun i => (∑ j, b j) - b i)) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation b := by
      rw [mul_assoc, ← monomial_add, mul_pow, ← monomial_one, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial]
      congr 1
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul]
      congr 1
      have : b i ≤ ∑ j, b j := Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i)
      simp only [Pi.add_apply, Pi.one_apply]; omega
    rw [e]
    exact (mem_spanIn_singleton_iff (R := R)).mpr ⟨_, Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hρ _)
      (monomial_mem hx _), rfl⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings
