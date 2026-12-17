import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NonUnitIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (R := A) (A := K) (x := ⟨x, hx⟩))

theorem span_subset_span_of_le {O R : Subalgebra vk.integer K} (h : O ≤ R) {S : Set K} : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul r x _ hx =>
    have := (Submodule.span R S).smul_mem (⟨r, h r.2⟩ : R) hx
    rw [Subalgebra.smul_def] at this ⊢; exact this

theorem span_span_eq_of_le {O R : Subalgebra vk.integer K} (h : O ≤ R) {S : Set K} :
    Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O S) = Submodule.span R S :=
  le_antisymm (Submodule.span_le.2 (span_subset_span_of_le h)) (Submodule.span_mono Submodule.subset_span)

theorem span_subset_submodule_of_le {O R : Subalgebra vk.integer K} (h : O ≤ R) {S : Set K} {Q : Submodule R K} (hS : S ⊆ Q) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O S ⊆ Q := fun z hz => (Submodule.span_le.2 hS) (span_subset_span_of_le h hz)

theorem span_subset_of_subset {O : Subalgebra vk.integer K} {S : Set K} (hS : S ⊆ O) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O S ⊆ O := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact O.zero_mem
  | add x y _ _ a b => exact O.add_mem a b
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact O.mul_mem r.2 hx

def nonUnitAddSpanSubmodule {R' ξ : Subalgebra vk.integer K} (hRξ : R' ≤ ξ) (hξ : IsLocalSubalgebra ξ) (t : K) : Submodule R' K where
  carrier := {z | ∃ u v, z = u + v ∧ u ∈ R' ∧ u ∈ nonunitsIn ξ ∧ v ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' {t}}
  add_mem' := by
    rintro a b ⟨u, v, rfl, hu, huN, hv⟩ ⟨u', v', rfl, hu', huN', hv'⟩
    exact ⟨u + u', v + v', by ring, R'.add_mem hu hu', add_mem_nonunitsIn hξ huN huN', Submodule.add_mem _ hv hv'⟩
  zero_mem' := ⟨0, 0, by ring, R'.zero_mem, zero_mem_nonunitsIn ξ, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro r a ⟨u, v, rfl, hu, huN, hv⟩
    refine ⟨r * u, r • v, ?_, R'.mul_mem r.2 hu, mul_mem_nonunitsIn (hRξ r.2) huN, Submodule.smul_mem _ r hv⟩
    rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, mul_add]

theorem mem_span_singleton_pow_of_mem_span_pow {O R' : Subalgebra vk.integer K} (hOR : O ≤ R') {Jset : Set K} {j : K}
    (hJj : ∀ f ∈ Jset, ∃ w ∈ R', f = w * j) :
    ∀ n : ℕ, ∀ z ∈ (Submodule.span O Jset ^ n : Submodule O K), z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' {j ^ n} := by
  have h1 : ∀ z ∈ Submodule.span O Jset, z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' {j} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨w, hw, rfl⟩ := hJj x hx; exact mem_span_singleton_iff.2 ⟨w, hw, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ a b => exact Submodule.add_mem _ a b
    | smul r x _ hx =>
      obtain ⟨w, hw, rfl⟩ := mem_span_singleton_iff.1 hx
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact mem_span_singleton_iff.2 ⟨r * w, R'.mul_mem (hOR r.2) hw, by ring⟩
  intro n
  induction n with
  | zero =>
    intro z hz
    rw [pow_zero] at hz
    exact mem_span_singleton_iff.2 ⟨z, hOR (mem_of_mem_one_submodule hz), by ring⟩
  | succ n ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y a b => Submodule.add_mem _ a b)
    obtain ⟨w, hw, rfl⟩ := mem_span_singleton_iff.1 (ih a ha)
    obtain ⟨w', hw', rfl⟩ := mem_span_singleton_iff.1 (h1 b hb)
    exact mem_span_singleton_iff.2 ⟨w * w', R'.mul_mem hw hw', by ring⟩

def coordinateFactorSet (O ξ : Subalgebra vk.integer K) (Jset : Set K) {r : ℕ} (x : Fin r → K) (e : ℕ) : Set K :=
  idealAdd (fun _ => Set.range x) (idealAdd (idealMul (idealPow (fun _ => Jset) e) (closureIdeal ξ)) (idealPow (fun _ => Jset) (e + 2 * e))) O

theorem weightedCenterIdeal_eq_span_mul_coordinateFactorSet (O ξ : Subalgebra vk.integer K) (Jset : Set K) {r : ℕ} (x : Fin r → K) (e : ℕ) :
    weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O {f | ∃ a ∈ Jset, ∃ b ∈ coordinateFactorSet O ξ Jset x e, f = a * b} := rfl

section
variable {O ξ : Subalgebra vk.integer K} {Jset : Set K} {r : ℕ} {x : Fin r → K} {e : ℕ}

theorem apply_mem_coordinateFactorSet (i : Fin r) : x i ∈ coordinateFactorSet O ξ Jset x e := Submodule.subset_span (Or.inl ⟨i, rfl⟩)

theorem pow_mem_coordinateFactorSet {j : K} (hj : j ∈ Jset) : j ^ (e + 2 * e) ∈ coordinateFactorSet O ξ Jset x e :=
  Submodule.subset_span (Or.inr (Submodule.subset_span (Or.inr
    (Submodule.pow_mem_pow _ (Submodule.subset_span hj) _))))

theorem pow_mul_mem_coordinateFactorSet {j f : K} (hj : j ∈ Jset) (hf : f ∈ closureIdeal ξ O) : j ^ e * f ∈ coordinateFactorSet O ξ Jset x e :=
  Submodule.subset_span (Or.inr (Submodule.subset_span (Or.inl (Submodule.subset_span
    ⟨j ^ e, Submodule.pow_mem_pow _ (Submodule.subset_span hj) _, f, hf, rfl⟩))))

theorem span_pow_subset (hJO : Jset ⊆ O) (n : ℕ) :
    ((Submodule.span O Jset ^ n : Submodule O K) : Set K) ⊆ O := fun z hz =>
  mem_of_mem_one_submodule (pow_le_one_of_le_one (Submodule.span_le.2 fun f hf => mem_one_submodule_of_mem (hJO hf)) n hz)

theorem coordinateFactorSet_subset (hJO : Jset ⊆ O) (hx : ∀ i, x i ∈ O) : coordinateFactorSet O ξ Jset x e ⊆ O := by
  refine span_subset_of_subset (Set.union_subset (Set.range_subset_iff.2 hx) (span_subset_of_subset
    (Set.union_subset (span_subset_of_subset ?_) (span_pow_subset hJO _))))
  rintro f ⟨a, ha, b, hb, rfl⟩
  exact O.mul_mem (span_pow_subset hJO e ha) hb.1

theorem coordinateFactorSet_subset_nonUnitAddSpanSubmodule {R' : Subalgebra vk.integer K} (hOR : O ≤ R') (hRξ : R' ≤ ξ) (hξ : IsLocalSubalgebra ξ) (hJO : Jset ⊆ O)
    (hx : ∀ i, x i ∈ O) (hxN : ∀ i, x i ∈ nonunitsIn ξ) {j : K} (hJj : ∀ f ∈ Jset, ∃ w ∈ R', f = w * j) :
    coordinateFactorSet O ξ Jset x e ⊆ nonUnitAddSpanSubmodule hRξ hξ (j ^ (e + 2 * e)) := by
  have hOξ := hOR.trans hRξ
  refine span_subset_submodule_of_le hOR (Set.union_subset ?_ (span_subset_submodule_of_le hOR (Set.union_subset ?_ ?_)))
  · rintro _ ⟨i, rfl⟩
    exact ⟨x i, 0, by ring, hOR (hx i), hxN i, Submodule.zero_mem _⟩
  · refine span_subset_submodule_of_le hOR ?_
    rintro f ⟨a, ha, b, hb, rfl⟩
    exact ⟨a * b, 0, by ring, hOR (O.mul_mem (span_pow_subset hJO e ha) hb.1),
      mul_mem_nonunitsIn (hOξ (span_pow_subset hJO e ha)) (hb.2 hOξ), Submodule.zero_mem _⟩
  · intro z hz
    exact ⟨0, z, by ring, R'.zero_mem, zero_mem_nonunitsIn ξ, mem_span_singleton_pow_of_mem_span_pow hOR hJj _ z hz⟩
end
end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
