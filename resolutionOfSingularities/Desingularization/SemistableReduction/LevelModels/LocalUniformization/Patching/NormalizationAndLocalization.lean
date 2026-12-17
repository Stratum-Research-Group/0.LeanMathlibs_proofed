import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.MonomialSubmodule
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isIntegral_of_mem {A : Subalgebra vk.integer K} {x : K} (h : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (R := A) (x := ⟨x, h⟩)

theorem mem_normalize {A : Subalgebra vk.integer K} {x : K} : x ∈ normalization A ↔ IsIntegral A x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact h
    | algebraMap r => exact isIntegral_of_mem (A.algebraMap_mem r)
    | add x y _ _ a b => exact a.add b
    | mul x y _ _ a b => exact a.mul b
  · intro h
    exact Algebra.subset_adjoin h

theorem le_normalize (A : Subalgebra vk.integer K) : A ≤ normalization A := fun _ hx =>
  mem_normalize.2 (isIntegral_of_mem hx)

section
variable (hB : SpecLocalizationProperties vk)
include hB

theorem isIntegral_mono {A B : Subalgebra vk.integer K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x :=
  hB.normal_val.2 fun O hO hBO => hB.normal_val.1 hx O hO (h.trans hBO)

theorem normalize_mono {A B : Subalgebra vk.integer K} (h : A ≤ B) : normalization A ≤ normalization B := fun _ hx =>
  mem_normalize.2 (isIntegral_mono hB h (mem_normalize.1 hx))

theorem normal_normalize (A : Subalgebra vk.integer K) : IsNormal (normalization A) := by
  intro x hx
  refine mem_normalize.2 (hB.normal_val.2 fun O hO hAO => hB.normal_val.1 hx O hO ?_)
  intro y hy
  exact hB.normal_val.1 (mem_normalize.1 hy) O hO hAO

theorem normalize_le {A B : Subalgebra vk.integer K} (h : A ≤ B) (hN : IsNormal B) : normalization A ≤ B := fun x hx =>
  hN x (isIntegral_mono hB h (mem_normalize.1 hx))

theorem normalize_eq_self {A : Subalgebra vk.integer K} (hN : IsNormal A) : normalization A = A :=
  le_antisymm (normalize_le hB le_rfl hN) (le_normalize A)

end

theorem mem_span_one {O : Subalgebra vk.integer K} {x : K} : x ∈ span O {1} ↔ x ∈ O := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    show (a : K) * 1 ∈ O
    rw [mul_one]
    exact a.2
  · intro h
    exact ⟨⟨x, h⟩, by show x * 1 = x; rw [mul_one]⟩

theorem mem_integralClosure_span_one_iff (hB : SpecLocalizationProperties vk) (hI : IntegralClosureOfIdealProperties vk) {R : Subalgebra vk.integer K} {x : K} :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R {1} ↔ IsIntegral R x := by
  rw [hI.val, hB.normal_val]
  simp only [mem_span_one]

theorem mem_of_mem_span {A S : Subalgebra vk.integer K} (h : A ≤ S) {X : Set K} (hX : X ⊆ S) :
    ∀ f ∈ span A X, f ∈ S := by
  intro f hf
  change f ∈ Submodule.span A X at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem (h r.2) a

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_mono {R S : Subalgebra vk.integer K} (h : R ≤ S) {a : K} (ha : IsUnitIn R a) : IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitIn_inv {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isLocalizationOf_trans {A B C : Subalgebra vk.integer K} (h1 : IsLocalizationOf A B) (h2 : IsLocalizationOf B C) : IsLocalizationOf A C := by
  refine ⟨h1.1.trans h2.1, fun x hx => ?_⟩
  obtain ⟨b1, hb1, b2, hb2, u2, rfl⟩ := h2.2 x hx
  obtain ⟨a1, ha1, a1', ha1', u1', rfl⟩ := h1.2 b1 hb1
  obtain ⟨a2, ha2, a2', ha2', u2', rfl⟩ := h1.2 b2 hb2
  have n1 := u1'.2.1
  have n2 := u2'.2.1
  have nb : a2 ≠ 0 := by
    intro h
    apply u2.2.1
    rw [h, zero_div]
  refine ⟨a1 * a2', mul_mem ha1 ha2', a1' * a2, mul_mem ha1' ha2, ?_, ?_⟩
  · have : a1' * a2 = (a2 / a2') * (a1' * a2') := by field_simp
    rw [this]
    exact isUnitIn_mul u2 (isUnitIn_mul (isUnitIn_mono h2.1 u1') (isUnitIn_mono h2.1 u2'))
  · field_simp

theorem isLocalizationOf_adjoin_union {A R : Subalgebra vk.integer K} (h : IsLocalizationOf A R) (X : Set K) :
    IsLocalizationOf (Algebra.adjoin vk.integer ((A : Set K) ∪ X)) (Algebra.adjoin vk.integer ((R : Set K) ∪ X)) := by
  have hle : Algebra.adjoin vk.integer ((A : Set K) ∪ X) ≤ Algebra.adjoin vk.integer ((R : Set K) ∪ X) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ h.1)
  refine ⟨hle, fun x hx => ?_⟩
  suffices H : ∃ a ∈ Algebra.adjoin vk.integer ((A : Set K) ∪ X), ∃ b ∈ A, IsUnitIn R b ∧ x = a / b by
    obtain ⟨a, ha, b, hb, u, e⟩ := H
    exact ⟨a, ha, b, Algebra.subset_adjoin (Or.inl hb),
      isUnitIn_mono (fun y hy => Algebra.subset_adjoin (Or.inl hy)) u, e⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨a, ha, b, hb, u, e⟩ := h.2 x hx
      exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, hb, u, e⟩
    · exact ⟨x, Algebra.subset_adjoin (Or.inr hx), 1, one_mem _, isUnitIn_one R, (div_one x).symm⟩
  | algebraMap r =>
    exact ⟨_, Subalgebra.algebraMap_mem _ r, 1, one_mem _, isUnitIn_one R, (div_one _).symm⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a1, ha1, b1, hb1, u1, rfl⟩ := ihx
    obtain ⟨a2, ha2, b2, hb2, u2, rfl⟩ := ihy
    refine ⟨a1 * b2 + a2 * b1, add_mem (mul_mem ha1 (Algebra.subset_adjoin (Or.inl hb2)))
      (mul_mem ha2 (Algebra.subset_adjoin (Or.inl hb1))), b1 * b2, mul_mem hb1 hb2, isUnitIn_mul u1 u2, ?_⟩
    have := u1.2.1
    have := u2.2.1
    field_simp
  | mul x y _ _ ihx ihy =>
    obtain ⟨a1, ha1, b1, hb1, u1, rfl⟩ := ihx
    obtain ⟨a2, ha2, b2, hb2, u2, rfl⟩ := ihy
    refine ⟨a1 * a2, mul_mem ha1 ha2, b1 * b2, mul_mem hb1 hb2, isUnitIn_mul u1 u2, ?_⟩
    have := u1.2.1
    have := u2.2.1
    field_simp

section
variable (hB : SpecLocalizationProperties vk) (hI : IntegralClosureOfIdealProperties vk)
include hB hI

theorem normal_of_isLocalizationOf {A R : Subalgebra vk.integer K} (h : IsLocalizationOf A R) (hA : IsNormal A) : IsNormal R := by
  intro x hx
  have h1 : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R {1} := (mem_integralClosure_span_one_iff hB hI).2 hx
  rw [hI.loc h] at h1
  exact mem_of_mem_span_of_subset (A := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A {1}) (fun y hy => h.1 (hA y ((mem_integralClosure_span_one_iff hB hI).1 hy))) x h1

theorem isLocalizationOf_normalize {A R : Subalgebra vk.integer K} (h : IsLocalizationOf A R) :
    IsLocalizationOf (normalization A) (normalization R) := by
  refine ⟨normalize_mono hB h.1, fun x hx => ?_⟩
  have h1 : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R {1} := (mem_integralClosure_span_one_iff hB hI).2 (mem_normalize.1 hx)
  rw [hI.loc h] at h1
  obtain ⟨b, hb, u, hbx⟩ := (hB.span_loc h).1 h1
  have hs : b * x ∈ normalization A :=
    mem_of_mem_span (le_normalize A) (fun y hy => mem_normalize.2 ((mem_integralClosure_span_one_iff hB hI).1 hy)) _ hbx
  refine ⟨b * x, hs, b, le_normalize A hb, isUnitIn_mono (le_normalize R) u, ?_⟩
  rw [mul_div_cancel_left₀ _ u.2.1]

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints
