import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoidContraction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem add_mem_radicalIn_singleton {R : Subalgebra k K} {m f g : K} (hf : f ∈ radicalIn R {m}) (hg : g ∈ radicalIn R {m}) :
    f + g ∈ radicalIn R {m} := by
  obtain ⟨hfR, a, ha⟩ := hf
  obtain ⟨hgR, b, hb⟩ := hg
  refine ⟨R.add_mem hfR hgR, a + b, ?_⟩
  rw [add_pow]
  refine sum_mem fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hia : a ≤ i
  · have e : f ^ i = f ^ (i - a) * f ^ a := by rw [← pow_add, Nat.sub_add_cancel hia]
    rw [e, show f ^ (i - a) * f ^ a * g ^ (a + b - i) * ((a + b).choose i : K) =
      (f ^ (i - a) * g ^ (a + b - i) * ((a + b).choose i : K)) * f ^ a by ring]
    exact mul_mem_spanIn (R.mul_mem (R.mul_mem (R.pow_mem hfR _) (R.pow_mem hgR _)) (R.natCast_mem _)) ha
  · have hb' : b ≤ a + b - i := by omega
    have e : g ^ (a + b - i) = g ^ (a + b - i - b) * g ^ b := by
      rw [← pow_add, Nat.sub_add_cancel hb']
    rw [e, show f ^ i * (g ^ (a + b - i - b) * g ^ b) * ((a + b).choose i : K) =
      (f ^ i * g ^ (a + b - i - b) * ((a + b).choose i : K)) * g ^ b by ring]
    exact mul_mem_spanIn (R.mul_mem (R.mul_mem (R.pow_mem hfR _) (R.pow_mem hgR _)) (R.natCast_mem _)) hb

theorem mul_mem_radicalIn_singleton {R : Subalgebra k K} {m r f : K} (hr : r ∈ R) (hf : f ∈ radicalIn R {m}) :
    r * f ∈ radicalIn R {m} := by
  obtain ⟨hfR, a, ha⟩ := hf
  refine ⟨R.mul_mem hr hfR, a, ?_⟩
  rw [mul_pow]
  exact mul_mem_spanIn (R.pow_mem hr a) ha

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {m : K} {T : Set K} (hT : T ⊆ radicalIn R {m}) :
    spanIn R T ⊆ radicalIn R {m} :=
  spanIn_subset_of_closed hT ⟨R.zero_mem, 1, by simpa using zero_mem_spanIn R {m}⟩
    (fun _ hx _ hy => add_mem_radicalIn_singleton hx hy) (fun _ hr _ hx => mul_mem_radicalIn_singleton hr hx)

theorem mem_radicalIn_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {m f : K} (hf : f ∈ radicalIn R {m}) :
    f ∈ radicalIn R' {m} := by
  obtain ⟨hfR, a, ha⟩ := hf
  exact ⟨hle hfR, a, spanIn_subset_of_le hle _ ha⟩

section
variable {π : IdealSheaf k K} {R : Subalgebra k K}

theorem mul_mem_boundaryMonoid {a b : K} (ha : a ∈ boundaryMonoid π R) (hb : b ∈ boundaryMonoid π R) : a * b ∈ boundaryMonoid π R := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := ha.2.2 hf
  obtain ⟨-, n', hn'⟩ := hb.2.2 hf
  obtain ⟨c, hc, hce⟩ := mem_spanIn_singleton_iff.1 hn
  obtain ⟨d, hd, hde⟩ := mem_spanIn_singleton_iff.1 hn'
  refine ⟨hfR, n + n', mem_spanIn_singleton_iff.2 ⟨c * d, R.mul_mem hc hd, ?_⟩⟩
  rw [pow_add, hce, hde]
  ring

theorem one_mem_boundaryMonoid (hπR : π R ⊆ R) : (1 : K) ∈ boundaryMonoid π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπR hf, 1, mem_spanIn_singleton_iff.2 ⟨f, hπR hf, by simp⟩⟩⟩

theorem monomial_mem_boundaryMonoid_of_forall_mem (hπR : π R ⊆ R) {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ boundaryMonoid π R)
    (a : Fin r → ℕ) : monomial x a ∈ boundaryMonoid π R := by
  unfold monomial
  refine Finset.prod_induction _ (· ∈ boundaryMonoid π R) (fun _ _ => mul_mem_boundaryMonoid) (one_mem_boundaryMonoid hπR) fun i _ => ?_
  induction a i with
  | zero => rw [pow_zero]; exact one_mem_boundaryMonoid hπR
  | succ n ih => rw [pow_succ]; exact mul_mem_boundaryMonoid ih (hx i)

theorem mem_boundaryMonoid_of_le {ξ : Subalgebra k K} (hle : R ≤ ξ) (hπ : π ξ = spanIn ξ (π R)) {m : K}
    (hm : m ∈ boundaryMonoid π R) : m ∈ boundaryMonoid π ξ := by
  refine ⟨hle hm.1, hm.2.1, ?_⟩
  rw [hπ]
  exact spanIn_subset_radicalIn fun f hf => mem_radicalIn_of_le hle (hm.2.2 hf)

theorem spanIn_idem {N X : Set K} (hN : N = spanIn R X) : spanIn R N = N := by
  apply subset_antisymm
  · rw [hN]
    exact spanIn_subset_of_subset_spanIn subset_rfl
  · exact subset_spanIn R N

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
