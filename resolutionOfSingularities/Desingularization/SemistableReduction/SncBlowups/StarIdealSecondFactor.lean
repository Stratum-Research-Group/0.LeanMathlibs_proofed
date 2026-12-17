import Desingularization.SemistableReduction.SncBlowups.NonUnitSpan
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (R := A) (A := K) (x := ⟨x, hx⟩))

theorem spanIn_subset_spanIn_of_le {O R : Subalgebra k K} (h : O ≤ R) {S : Set K} : Desingularization.LogRegularModels.spanIn O S ⊆ Desingularization.LogRegularModels.spanIn R S := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul r x _ hx =>
    have := (Submodule.span R S).smul_mem (⟨r, h r.2⟩ : R) hx
    rw [Subalgebra.smul_def] at this ⊢; exact this

theorem span_spanIn_of_le {O R : Subalgebra k K} (h : O ≤ R) {S : Set K} :
    Submodule.span R (Desingularization.LogRegularModels.spanIn O S) = Submodule.span R S :=
  le_antisymm (Submodule.span_le.2 (spanIn_subset_spanIn_of_le h)) (Submodule.span_mono Submodule.subset_span)

theorem spanIn_subset_submodule_of_le {O R : Subalgebra k K} (h : O ≤ R) {S : Set K} {Q : Submodule R K} (hS : S ⊆ Q) :
    Desingularization.LogRegularModels.spanIn O S ⊆ Q := fun z hz => (Submodule.span_le.2 hS) (spanIn_subset_spanIn_of_le h hz)

theorem spanIn_subset_of_subset {O : Subalgebra k K} {S : Set K} (hS : S ⊆ O) : Desingularization.LogRegularModels.spanIn O S ⊆ O := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact O.zero_mem
  | add x y _ _ a b => exact O.add_mem a b
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact O.mul_mem r.2 hx

def nonUnitAddSpanSingleton {R' ξ : Subalgebra k K} (hRξ : R' ≤ ξ) (hξ : IsLocalSubalgebra ξ) (t : K) : Submodule R' K where
  carrier := {z | ∃ u v, z = u + v ∧ u ∈ R' ∧ u ∈ Desingularization.LogRegularModels.nonUnits ξ ∧ v ∈ Desingularization.LogRegularModels.spanIn R' {t}}
  add_mem' := by
    rintro a b ⟨u, v, rfl, hu, huN, hv⟩ ⟨u', v', rfl, hu', huN', hv'⟩
    exact ⟨u + u', v + v', by ring, R'.add_mem hu hu', add_mem_nonUnits hξ huN huN', Submodule.add_mem _ hv hv'⟩
  zero_mem' := ⟨0, 0, by ring, R'.zero_mem, zero_mem_nonUnits ξ, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro r a ⟨u, v, rfl, hu, huN, hv⟩
    refine ⟨r * u, r • v, ?_, R'.mul_mem r.2 hu, mul_mem_nonUnits (hRξ r.2) huN, Submodule.smul_mem _ r hv⟩
    rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, mul_add]

theorem mem_spanIn_pow_of_mem_span_pow {O R' : Subalgebra k K} (hOR : O ≤ R') {Jset : Set K} {j : K}
    (hJj : ∀ f ∈ Jset, ∃ w ∈ R', f = w * j) :
    ∀ n : ℕ, ∀ z ∈ (Submodule.span O Jset ^ n : Submodule O K), z ∈ Desingularization.LogRegularModels.spanIn R' {j ^ n} := by
  have h1 : ∀ z ∈ Submodule.span O Jset, z ∈ Desingularization.LogRegularModels.spanIn R' {j} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨w, hw, rfl⟩ := hJj x hx; exact mem_spanIn_singleton.2 ⟨w, hw, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ a b => exact Submodule.add_mem _ a b
    | smul r x _ hx =>
      obtain ⟨w, hw, rfl⟩ := mem_spanIn_singleton.1 hx
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact mem_spanIn_singleton.2 ⟨r * w, R'.mul_mem (hOR r.2) hw, by ring⟩
  intro n
  induction n with
  | zero =>
    intro z hz
    rw [pow_zero] at hz
    exact mem_spanIn_singleton.2 ⟨z, hOR (mem_of_mem_one hz), by ring⟩
  | succ n ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y a b => Submodule.add_mem _ a b)
    obtain ⟨w, hw, rfl⟩ := mem_spanIn_singleton.1 (ih a ha)
    obtain ⟨w', hw', rfl⟩ := mem_spanIn_singleton.1 (h1 b hb)
    exact mem_spanIn_singleton.2 ⟨w * w', R'.mul_mem hw hw', by ring⟩

def weightedBlowupSecondFactor (O ξ : Subalgebra k K) (Jset : Set K) {r : ℕ} (x : Fin r → K) (e : ℕ) : Set K :=
  addIdeal (fun _ => Set.range x) (addIdeal (mulIdeal (powIdeal (fun _ => Jset) e) (closureIdeal ξ)) (powIdeal (fun _ => Jset) (e + 2 * e))) O

theorem weightedBlowupIdeal_eq_spanIn_mul_weightedBlowupSecondFactor (O ξ : Subalgebra k K) (Jset : Set K) {r : ℕ} (x : Fin r → K) (e : ℕ) :
    weightedBlowupIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O =
      Desingularization.LogRegularModels.spanIn O {f | ∃ a ∈ Jset, ∃ b ∈ weightedBlowupSecondFactor O ξ Jset x e, f = a * b} := rfl

section
variable {O ξ : Subalgebra k K} {Jset : Set K} {r : ℕ} {x : Fin r → K} {e : ℕ}

theorem apply_mem_weightedBlowupSecondFactor (i : Fin r) : x i ∈ weightedBlowupSecondFactor O ξ Jset x e := Submodule.subset_span (Or.inl ⟨i, rfl⟩)

theorem pow_mem_weightedBlowupSecondFactor {j : K} (hj : j ∈ Jset) : j ^ (e + 2 * e) ∈ weightedBlowupSecondFactor O ξ Jset x e :=
  Submodule.subset_span (Or.inr (Submodule.subset_span (Or.inr
    (Submodule.pow_mem_pow _ (Submodule.subset_span hj) _))))

theorem pow_mul_mem_weightedBlowupSecondFactor {j f : K} (hj : j ∈ Jset) (hf : f ∈ closureIdeal ξ O) : j ^ e * f ∈ weightedBlowupSecondFactor O ξ Jset x e :=
  Submodule.subset_span (Or.inr (Submodule.subset_span (Or.inl (Submodule.subset_span
    ⟨j ^ e, Submodule.pow_mem_pow _ (Submodule.subset_span hj) _, f, hf, rfl⟩))))

theorem span_pow_subset_of_subset (hJO : Jset ⊆ O) (n : ℕ) :
    ((Submodule.span O Jset ^ n : Submodule O K) : Set K) ⊆ O := fun z hz =>
  mem_of_mem_one (pow_le_one_of_le_one (Submodule.span_le.2 fun f hf => mem_one_of_mem (hJO hf)) n hz)

theorem weightedBlowupSecondFactor_subset (hJO : Jset ⊆ O) (hx : ∀ i, x i ∈ O) : weightedBlowupSecondFactor O ξ Jset x e ⊆ O := by
  refine spanIn_subset_of_subset (Set.union_subset (Set.range_subset_iff.2 hx) (spanIn_subset_of_subset
    (Set.union_subset (spanIn_subset_of_subset ?_) (span_pow_subset_of_subset hJO _))))
  rintro f ⟨a, ha, b, hb, rfl⟩
  exact O.mul_mem (span_pow_subset_of_subset hJO e ha) hb.1

theorem weightedBlowupSecondFactor_subset_nonUnitAddSpanSingleton {R' : Subalgebra k K} (hOR : O ≤ R') (hRξ : R' ≤ ξ) (hξ : IsLocalSubalgebra ξ) (hJO : Jset ⊆ O)
    (hx : ∀ i, x i ∈ O) (hxN : ∀ i, x i ∈ Desingularization.LogRegularModels.nonUnits ξ) {j : K} (hJj : ∀ f ∈ Jset, ∃ w ∈ R', f = w * j) :
    weightedBlowupSecondFactor O ξ Jset x e ⊆ nonUnitAddSpanSingleton hRξ hξ (j ^ (e + 2 * e)) := by
  have hOξ := hOR.trans hRξ
  refine spanIn_subset_submodule_of_le hOR (Set.union_subset ?_ (spanIn_subset_submodule_of_le hOR (Set.union_subset ?_ ?_)))
  · rintro _ ⟨i, rfl⟩
    exact ⟨x i, 0, by ring, hOR (hx i), hxN i, Submodule.zero_mem _⟩
  · refine spanIn_subset_submodule_of_le hOR ?_
    rintro f ⟨a, ha, b, hb, rfl⟩
    exact ⟨a * b, 0, by ring, hOR (O.mul_mem (span_pow_subset_of_subset hJO e ha) hb.1),
      mul_mem_nonUnits (hOξ (span_pow_subset_of_subset hJO e ha)) (hb.2 hOξ), Submodule.zero_mem _⟩
  · intro z hz
    exact ⟨0, z, by ring, R'.zero_mem, zero_mem_nonUnits ξ, mem_spanIn_pow_of_mem_span_pow hOR hJj _ z hz⟩

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
