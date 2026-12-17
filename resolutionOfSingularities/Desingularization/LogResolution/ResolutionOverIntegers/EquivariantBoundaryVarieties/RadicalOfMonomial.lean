import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalInSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryStratumIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem monomial_mul {r : ℕ} (x : Fin r → K) (a b : Fin r → ℕ) : monomial x a * monomial x b = monomial x (a + b) := by
  unfold monomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]

theorem monomial_mem {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R) (a : Fin r → ℕ) :
    monomial x a ∈ R :=
  Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hx i) _

theorem monomial_mem_spanIn_monomial_of_le {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R) {a c : Fin r → ℕ}
    (h : c ≤ a) : monomial x a ∈ spanIn R {monomial x c} := by
  rw [OrderLattice.mem_spanIn_singleton]
  refine ⟨⟨monomial x (a - c), monomial_mem hx _⟩, ?_⟩
  show monomial x (a - c) * monomial x c = monomial x a
  rw [monomial_mul, tsub_add_cancel_of_le h]

theorem isUpperSet_setOf_one_le {r : ℕ} (s : Finset (Fin r)) : IsUpperSet {a : Fin r → ℕ | ∀ i ∈ s, 1 ≤ a i} :=
  fun a ha b hab i hi => le_trans (ha i hi) (hab i)

theorem radicalIn_monomial_eq_spanIn_of_one_le (hm0 : MonomialIdealIntersectColonPrime k) {π : IdealSheaf k K} {R : Subalgebra k K} (hR : IsChartPoint R) (C : LogCoordinates R (π R))
    (hS : IsPositiveOrthant C) (b : Fin C.r → ℕ) (hb : ∀ i, 1 ≤ b i) :
    radicalIn R {monomial C.boundaryEquation b} = spanIn R {monomial C.boundaryEquation (fun _ => 1)} := by
  have hx := boundaryEquation_mem C hS
  obtain ⟨M1, -, M3⟩ := hm0 K π R C hR hS
  apply Set.Subset.antisymm
  · rintro f ⟨hf, n, hn⟩
    have hbd : ∀ i, f ∈ boundaryStratumIdeal R C.boundaryEquation {i} := by
      intro i
      have hxb : monomial C.boundaryEquation b ∈ boundaryStratumIdeal R C.boundaryEquation {i} := by
        unfold boundaryStratumIdeal; rw [Set.image_singleton]
        have : monomial C.boundaryEquation (Pi.single i 1) = C.boundaryEquation i := monomial_single C.boundaryEquation i
        rw [← this]; exact monomial_mem_spanIn_monomial_of_le hx (fun j => by
          by_cases h : j = i
          · subst h; simpa using hb j
          · simp [Pi.single_apply, h])
      have hfn : f ^ n ∈ boundaryStratumIdeal R C.boundaryEquation {i} := by
        obtain ⟨c, hc⟩ := OrderLattice.mem_spanIn_singleton.1 hn
        rw [← hc]
        have : (c : K) * monomial C.boundaryEquation b = c • monomial C.boundaryEquation b := (Subalgebra.smul_def c _).symm
        rw [this]
        exact Submodule.smul_mem _ _ hxb
      clear hn
      induction n with
      | zero => exact absurd (by simpa using hfn) (M3 {i}).1
      | succ n ih =>
        rw [pow_succ'] at hfn
        rcases (M3 {i}).2 f hf (f ^ n) (Subalgebra.pow_mem _ hf _) hfn with h | h
        · exact h
        · exact ih h
    have hE : ∀ s : Finset (Fin C.r), f ∈ monomialIdeal R C.boundaryEquation {a | ∀ i ∈ s, 1 ≤ a i} := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : monomial C.boundaryEquation 0 = 1 := by simp [monomial]
        have : f = (⟨f, hf⟩ : R) • monomial C.boundaryEquation 0 := by rw [h0, Subalgebra.smul_def]; simp
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
      | insert j s _ ih =>
        have hj : f ∈ monomialIdeal R C.boundaryEquation {a | ∀ i ∈ ({j} : Finset (Fin C.r)), 1 ≤ a i} := by
          have h1 := hbd j
          unfold boundaryStratumIdeal at h1; rw [Set.image_singleton] at h1
          unfold monomialIdeal
          refine Submodule.span_mono ?_ h1
          rintro _ rfl
          exact ⟨Pi.single j 1, by simp, (monomial_single C.boundaryEquation j).symm⟩
        have := (M1 _ _ (isUpperSet_setOf_one_le s) (isUpperSet_setOf_one_le {j})).le ⟨ih, hj⟩
        convert this using 2
        ext a; simp [Finset.mem_insert]; tauto
    have hf1 := hE Finset.univ
    unfold monomialIdeal at hf1
    refine Submodule.span_le.2 ?_ hf1
    rintro _ ⟨a, ha, rfl⟩
    exact monomial_mem_spanIn_monomial_of_le hx (fun i => ha i (Finset.mem_univ i))
  · rw [← spanIn_radicalIn]
    apply Submodule.span_mono
    rintro _ rfl
    refine ⟨monomial_mem hx _, ∑ i, b i, ?_⟩
    have e : monomial C.boundaryEquation (fun _ => 1) ^ (∑ i, b i) = monomial C.boundaryEquation (fun _ => ∑ i, b i) := by
      unfold monomial; rw [← Finset.prod_pow]; simp [← pow_mul]
    rw [e]
    exact monomial_mem_spanIn_monomial_of_le hx (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i))

theorem exists_radicalIn_eq_spanIn_singleton_of_isSncAt (hm0 : MonomialIdealIntersectColonPrime k) {π : IdealSheaf k K} {R : Subalgebra k K} (hR : IsChartPoint R) (hs : IsSncAt π R) :
    ∃ g, radicalIn R (π R) = spanIn R {g} := by
  obtain ⟨C, hS⟩ := hs
  obtain ⟨a₀, ha₀, hint, hrad⟩ := C.bdry
  have hnn : ∀ i, 0 ≤ a₀ i := (hS a₀).1 ha₀
  have hpos : ∀ i, 1 ≤ a₀ i := by
    intro i
    obtain ⟨n, hn⟩ := hint _ (single_mem_monoid C hS i)
    have := (hS _).1 hn i
    rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul] at this
    by_contra h
    have h0 : a₀ i = 0 := by have := hnn i; omega
    rw [h0] at this; simp at this
  obtain ⟨b, rfl⟩ : ∃ b : Fin C.r → ℕ, a₀ = fun j => ((b j : ℕ) : ℤ) :=
    ⟨fun j => (a₀ j).toNat, funext fun j => (Int.toNat_of_nonneg (hnn j)).symm⟩
  rw [coe_prod_chartUnits_zpow] at hrad
  refine ⟨monomial C.boundaryEquation (fun _ => 1), ?_⟩
  rw [hrad]
  exact radicalIn_monomial_eq_spanIn_of_one_le hm0 hR C hS b (fun i => by have := hpos i; simp only at this; omega)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization
