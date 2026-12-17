import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
namespace Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_submodule {A : Subalgebra k K} {N : Submodule A K} {c y : K} (hc : c ∈ A) (hy : y ∈ N) : c * y ∈ N :=
  N.smul_mem (⟨c, hc⟩ : A) hy

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (A : Subalgebra k K) (f : K) : f⁻¹ ∈ away A f := Algebra.subset_adjoin (Or.inr rfl)

theorem away_le_of_inv_mem {A C : Subalgebra k K} {f : K} (h : A ≤ C) (hf : f⁻¹ ∈ C) : away A f ≤ C :=
  Algebra.adjoin_le (Set.union_subset h (Set.singleton_subset_iff.2 hf))

theorem mem_away_iff {A : Subalgebra k K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
      · rw [Set.mem_singleton_iff.1 hx]
        exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact one_mem _⟩
    | algebraMap r => exact ⟨0, by simpa using A.algebraMap_mem r⟩
    | add x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x + y) = f ^ m * (f ^ n * x) + f ^ n * (f ^ m * y) := by ring
      rw [e]
      exact add_mem (mul_mem (pow_mem hf _) hn) (mul_mem (pow_mem hf _) hm)
    | mul x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x * y) = (f ^ n * x) * (f ^ m * y) := by ring
      rw [e]
      exact mul_mem hn hm
  · rintro ⟨n, hn⟩
    have e : x = (f⁻¹) ^ n * (f ^ n * x) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [e]
    exact mul_mem (pow_mem (inv_mem_away A f) _) (le_away A f hn)

theorem spanIn_mono {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn S T := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at *
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem_submodule (h r.2) a

theorem mem_spanIn_away_iff {A : Subalgebra k K} {S : Set K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    x ∈ Desingularization.LogRegularModels.spanIn (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ Desingularization.LogRegularModels.spanIn A S := by
  constructor
  · intro hx
    unfold Desingularization.LogRegularModels.spanIn at *
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨0, by simpa using subset_span hx⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x + y) = f ^ m * (f ^ n * x) + f ^ n * (f ^ m * y) := by ring
      rw [e]
      exact add_mem (mul_mem_submodule (pow_mem hf _) hn) (mul_mem_submodule (pow_mem hf _) hm)
    | smul r x _ a =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨l, hl⟩ := (mem_away_iff hf h0).1 r.2
      refine ⟨l + n, ?_⟩
      show f ^ (l + n) * ((r : K) * x) ∈ _
      have e : f ^ (l + n) * ((r : K) * x) = (f ^ l * r) * (f ^ n * x) := by ring
      rw [e]
      exact mul_mem_submodule hl hn
  · rintro ⟨n, hn⟩
    have e : x = (f⁻¹) ^ n * (f ^ n * x) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [e]
    exact mul_mem_submodule (pow_mem (inv_mem_away A f) _) (spanIn_mono (le_away A f) S hn)

theorem not_isUnitIn_localizationAt_of_mem {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {a : A} (ha : a ∈ p) :
    ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (a : K) := by
  rintro ⟨-, h0, hi⟩
  obtain ⟨c, s, hs, e⟩ := (mem_localizationAt_iff hp).1 hi
  apply hs
  have h1 : (c : K) = (a : K)⁻¹ * s := by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hs)]
  have h2 : s = a * c := Subtype.ext (by
    show (s : K) = a * c
    rw [h1, ← mul_assoc, mul_inv_cancel₀ h0, one_mul])
  rw [h2]
  exact p.mul_mem_right _ ha

theorem isUnitIn_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (a : K) ↔ a ∉ p :=
  ⟨fun h ha => not_isUnitIn_localizationAt_of_mem hp ha h, fun h => isUnitIn_localizationAt h⟩

theorem exists_isUnitIn_subset_away {A R : Subalgebra k K} {T : Set K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hT : T.Finite) (hTR : T ⊆ R) :
    ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ T ⊆ away A f := by
  obtain ⟨p, hp, rfl⟩ := hR
  classical
  obtain ⟨F, rfl⟩ := hT.exists_finset_coe
  clear hT
  have key : ∃ f : A, f ∉ p ∧ ∀ t ∈ (F : Set K), (f : K) * t ∈ A := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, by simp⟩
    | insert a F ha ih =>
      obtain ⟨f, hf, hF⟩ := ih (fun x hx => hTR (by simp [hx]))
      obtain ⟨b, s, hs, e⟩ :=
        (mem_localizationAt_iff hp).1 (hTR (Finset.mem_coe.2 (Finset.mem_insert_self a F)))
      refine ⟨f * s, fun h => (hp.mem_or_mem h).elim hf hs, ?_⟩
      intro t ht
      rw [Finset.coe_insert] at ht
      rcases ht with rfl | ht
      · have e2 : ((f * s : A) : K) * t = f * b := by
          rw [e]; push_cast; field_simp [coe_ne_zero_of_not_mem hs]
        rw [e2]
        exact mul_mem f.2 b.2
      · have e2 : ((f * s : A) : K) * t = s * (f * t) := by push_cast; ring
        rw [e2]
        exact mul_mem s.2 (hF t ht)
  obtain ⟨f, hf, hF⟩ := key
  exact ⟨f, f.2, isUnitIn_localizationAt hf,
    fun t ht => (mem_away_iff f.2 (coe_ne_zero_of_not_mem hf)).2 ⟨1, by rw [pow_one]; exact hF t ht⟩⟩

end Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras
