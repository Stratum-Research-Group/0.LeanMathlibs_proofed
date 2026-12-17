import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := fun x hx =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem isNormal_normalization (hb : SpecLocalizationProperties vk) (A : Subalgebra vk.integer K) : IsNormal (GlobalPrincipalization.normalization A) := by
  intro x hx
  refine mem_normalization_iff.2 (hb.normal_val.2 fun O hO hAO => ?_)
  refine hb.normal_val.1 hx O hO fun y hy => ?_
  exact hb.normal_val.1 (mem_normalization_iff.1 hy) O hO hAO

theorem normalization_le (hb : SpecLocalizationProperties vk) {A B : Subalgebra vk.integer K} (h : A ≤ B) (hB : IsNormal B) :
    GlobalPrincipalization.normalization A ≤ B := fun y hy =>
  hB y (hb.normal_val.2 fun O hO hBO => hb.normal_val.1 (mem_normalization_iff.1 hy) O hO (h.trans hBO))

theorem normalization_mono (hb : SpecLocalizationProperties vk) {A B : Subalgebra vk.integer K} (h : A ≤ B) :
    GlobalPrincipalization.normalization A ≤ GlobalPrincipalization.normalization B :=
  normalization_le hb (h.trans (le_normalization B)) (isNormal_normalization hb B)

theorem le_of_mem_spec {B R : Subalgebra vk.integer K} (h : R ∈ spec B) : B ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt B p

theorem isNormal_of_mem_spec {B R : Subalgebra vk.integer K} (hB : IsNormal B) (h : R ∈ spec B) : IsNormal R := by
  obtain ⟨p, hp, rfl⟩ := h
  exact mem_localizationAt_of_isIntegral hp hB

theorem isUnitIn_of_dominates {R'' R' : Subalgebra vk.integer K} (hd : Dominates R' R'') {x : K} (hx : x ∈ R'')
    (hu : IsUnitIn R' x) : IsUnitIn R'' x := by
  by_contra h
  exact (hd.2 ⟨hx, h⟩).2 hu

theorem le_of_isLocalizationOf_of_dominates {A R R'' R' : Subalgebra vk.integer K} (hl : IsLocalizationOf A R) (hA : A ≤ R'') (hR : R ≤ R')
    (hd : Dominates R' R'') : R ≤ R'' := by
  intro x hx
  obtain ⟨a, ha, b, hb', hu, rfl⟩ := hl.2 x hx
  have hu' : IsUnitIn R'' b := isUnitIn_of_dominates hd (hA hb') ⟨hR hu.1, hu.2.1, hR hu.2.2⟩
  rw [div_eq_mul_inv]
  exact mul_mem (hA ha) hu'.2.2

theorem eq_of_mem_spec_of_dominates (hb : SpecLocalizationProperties vk) {B R'' R' : Subalgebra vk.integer K} (h : R' ∈ spec B) (hB : B ≤ R'')
    (hd : Dominates R' R'') : R' = R'' :=
  le_antisymm (le_of_isLocalizationOf_of_dominates (hb.spec_iff.1 h).2 hB le_rfl hd) hd.1

theorem mul_mem_of_mem_span {R B : Subalgebra vk.integer K} (h : R ≤ B) {S : Set K} {c : K}
    (hS : ∀ x ∈ S, x * c ∈ B) {f : K} (hf : f ∈ span R S) : f * c ∈ B := by
  unfold span at hf
  rw [SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ a b => rw [add_mul]; exact add_mem a b
  | smul r x _ a =>
    show ((r : K) * x) * c ∈ B
    rw [mul_assoc]
    exact mul_mem (h r.2) a

theorem div_mem_of_span_eq_span_singleton {R : Subalgebra vk.integer K} {S : Set K} {s : K} (hs : s ≠ 0)
    (h : span R S = span R {s}) {x : K} (hx : x ∈ S) : x / s ∈ R := by
  have : x ∈ span R {s} := by rw [← h]; exact Submodule.subset_span hx
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
  rw [← hr]
  show (r : K) * s / s ∈ R
  rw [mul_div_cancel_right₀ _ hs]
  exact r.2

theorem dominates_trans {R1 R2 R3 : Subalgebra vk.integer K} (h1 : Dominates R2 R1) (h2 : Dominates R3 R2) :
    Dominates R3 R1 :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem dominates_refl (R : Subalgebra vk.integer K) : Dominates R R := ⟨le_rfl, le_rfl⟩

theorem span_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {S : Set K} : span R S ⊆ span R' S := by
  intro x hx
  have : x ∈ Submodule.span R' ((Submodule.span R S : Submodule R K) : Set K) := Submodule.subset_span hx
  rwa [span_span_of_le h] at this

theorem subset_span (R : Subalgebra vk.integer K) (S : Set K) : S ⊆ span R S := Submodule.subset_span

theorem le_normalizedBlowupChart (A : Subalgebra vk.integer K) (S : Set K) (s : K) : A ≤ normalizedBlowupChart A S s := fun x hx =>
  le_normalization _ (Algebra.subset_adjoin (Or.inl hx))

theorem div_mem_normalizedBlowupChart (A : Subalgebra vk.integer K) {S : Set K} (s : K) {x : K} (hx : x ∈ S) : x / s ∈ normalizedBlowupChart A S s :=
  le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))

theorem adjoin_union_le {B C : Subalgebra vk.integer K} {T : Set K} (h : B ≤ C) (hT : T ⊆ C) :
    Algebra.adjoin vk.integer ((B : Set K) ∪ T) ≤ C :=
  Algebra.adjoin_le (Set.union_subset h hT)

theorem normalizedBlowupChart_le (hb : SpecLocalizationProperties vk) {A C : Subalgebra vk.integer K} {S : Set K} {s : K} (h : A ≤ C) (hC : IsNormal C)
    (hS : ∀ x ∈ S, x / s ∈ C) : normalizedBlowupChart A S s ≤ C :=
  normalization_le hb (adjoin_union_le h (by rintro _ ⟨x, hx, rfl⟩; exact hS x hx)) hC

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties
