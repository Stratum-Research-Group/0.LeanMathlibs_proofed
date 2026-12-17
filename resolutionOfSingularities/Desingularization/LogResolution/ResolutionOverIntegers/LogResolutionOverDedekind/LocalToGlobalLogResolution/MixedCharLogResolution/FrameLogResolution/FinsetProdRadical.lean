import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenterGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators Pointwise
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization

universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_radicalIn_iff {R : Subalgebra k K} {Y : Set K} {f : K} (hf : f ∈ R) :
    f ∈ radicalIn R Y ↔ (⟨f, hf⟩ : R) ∈ Ideal.radical (Submodule.comap (Algebra.linearMap R K) (Submodule.span R Y)) := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by simpa [Submodule.mem_comap, spanIn] using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨hf, n, by simpa [Submodule.mem_comap, spanIn] using hn⟩

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {X Y : Set K} (hX : X ⊆ radicalIn R Y) : spanIn R X ⊆ radicalIn R Y := by
  intro x hx
  unfold spanIn at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hX hy
  | zero => exact ⟨R.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    have h := Ideal.add_mem _ ((mem_radicalIn_iff ha.1).1 ha) ((mem_radicalIn_iff hb.1).1 hb)
    exact (mem_radicalIn_iff (R.add_mem ha.1 hb.1)).2 h
  | smul a y _ hy =>
    have h := Ideal.mul_mem_left _ a ((mem_radicalIn_iff hy.1).1 hy)
    exact (mem_radicalIn_iff (R.mul_mem a.2 hy.1)).2 h

theorem mem_radicalIn_of_pow_mem {R : Subalgebra k K} {Y : Set K} {f : K} {n : ℕ} (hf : f ∈ R) (h : f ^ n ∈ radicalIn R Y) :
    f ∈ radicalIn R Y := by
  obtain ⟨-, m, hm⟩ := h
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

theorem spanIn_subset {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) : spanIn R X ⊆ R := by
  intro x hx
  unfold spanIn at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hX hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul a y _ hy => exact R.mul_mem a.2 hy

theorem mul_mem_spanIn_mul {R : Subalgebra k K} {X Y : Set K} {x y : K} (hx : x ∈ spanIn R X) (hy : y ∈ spanIn R Y) :
    x * y ∈ spanIn R (X * Y) := by
  unfold spanIn at *
  rw [SetLike.mem_coe] at *
  rw [← Submodule.span_mul_span]
  exact Submodule.mul_mem_mul hx hy

theorem finite_finset_prod {ι : Type*} (F : Finset ι) (T : ι → Set K) (hT : ∀ i ∈ F, (T i).Finite) :
    (∏ i ∈ F, T i).Finite := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.prod_insert ha]
    exact (hT a (Finset.mem_insert_self a F)).mul (ih fun i hi => hT i (Finset.mem_insert_of_mem hi))

theorem finset_prod_subset {ι : Type*} (F : Finset ι) (T : ι → Set K) (A : Subalgebra k K) (hT : ∀ i ∈ F, T i ⊆ A) :
    (∏ i ∈ F, T i) ⊆ A := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Set.one_subset]; exact A.one_mem
  | insert a F ha ih =>
    rw [Finset.prod_insert ha]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact A.mul_mem (hT a (Finset.mem_insert_self a F) hx) (ih (fun i hi => hT i (Finset.mem_insert_of_mem hi)) hy)

theorem finset_prod_mem_nonUnitsIn {ι : Type*} (F : Finset ι) (T : ι → Set K) (Oi : ι → Subalgebra k K) (R' : Subalgebra k K)
    (hv : ∀ i ∈ F, IsValuationSubalgebra (Oi i)) (hT : ∀ i ∈ F, T i ⊆ R') (hTn : ∀ i ∈ F, T i ⊆ nonUnitsIn (Oi i)) :
    ∀ m ∈ ∏ i ∈ F, T i, ∀ i ∈ F, R' ≤ Oi i → m ∈ nonUnitsIn (Oi i) := by
  classical
  induction F using Finset.induction_on with
  | empty => intro m _ i hi; simp at hi
  | insert a F ha ih =>
    rw [Finset.prod_insert ha]
    rintro _ ⟨x, hx, y, hy, rfl⟩ i hi hle
    have hyR : y ∈ R' := finset_prod_subset F T R' (fun j hj => hT j (Finset.mem_insert_of_mem hj)) hy
    rcases Finset.mem_insert.1 hi with rfl | hi
    · show x * y ∈ _
      rw [mul_comm]
      exact mul_mem_nonUnitsIn (hv _ (Finset.mem_insert_self _ F)) (hle hyR) (hTn _ (Finset.mem_insert_self _ F) hx)
    · show x * y ∈ _
      exact mul_mem_nonUnitsIn (hv i (Finset.mem_insert_of_mem hi)) (hle (hT a (Finset.mem_insert_self a F) hx))
        (ih (fun j hj => hv j (Finset.mem_insert_of_mem hj)) (fun j hj => hT j (Finset.mem_insert_of_mem hj))
          (fun j hj => hTn j (Finset.mem_insert_of_mem hj)) y hy i hi hle)

theorem pow_card_mem_spanIn_finset_prod {ι : Type*} (F : Finset ι) (T : ι → Set K) (R' : Subalgebra k K) {b : K}
    (hb : ∀ i ∈ F, b ∈ spanIn R' (T i)) : b ^ F.card ∈ spanIn R' (∏ i ∈ F, T i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty]
    exact Submodule.subset_span (Set.mem_one.2 rfl)
  | insert a F ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_mem_spanIn_mul (hb a (Finset.mem_insert_self a F)) (ih fun i hi => hb i (Finset.mem_insert_of_mem hi))

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization
