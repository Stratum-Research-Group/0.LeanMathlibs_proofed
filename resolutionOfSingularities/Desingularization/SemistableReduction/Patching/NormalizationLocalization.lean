import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.Patching.MonomialSubmodule
namespace Desingularization.SemistableReduction.Cubes.LogBlowupPoint
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isIntegral_of_mem {A : Subalgebra k K} {x : K} (h : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (R := A) (x := ⟨x, h⟩)

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} : x ∈ Desingularization.LogRegularModels.normalization A ↔ IsIntegral A x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact h
    | algebraMap r => exact isIntegral_of_mem (A.algebraMap_mem r)
    | add x y _ _ a b => exact a.add b
    | mul x y _ _ a b => exact a.mul b
  · intro h
    exact Algebra.subset_adjoin h

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun _ hx =>
  mem_normalization_iff.2 (isIntegral_of_mem hx)

section
variable (hB : SubalgebraSpectrumProperties k)
include hB

theorem isIntegral_of_le {A B : Subalgebra k K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x :=
  hB.normal_val.2 fun O hO hBO => hB.normal_val.1 hx O hO (h.trans hBO)

theorem normalization_mono {A B : Subalgebra k K} (h : A ≤ B) : Desingularization.LogRegularModels.normalization A ≤ Desingularization.LogRegularModels.normalization B := fun _ hx =>
  mem_normalization_iff.2 (isIntegral_of_le hB h (mem_normalization_iff.1 hx))

theorem isNormal_normalization (A : Subalgebra k K) : IsNormal (Desingularization.LogRegularModels.normalization A) := by
  intro x hx
  refine mem_normalization_iff.2 (hB.normal_val.2 fun O hO hAO => hB.normal_val.1 hx O hO ?_)
  intro y hy
  exact hB.normal_val.1 (mem_normalization_iff.1 hy) O hO hAO

theorem normalization_le {A B : Subalgebra k K} (h : A ≤ B) (hN : IsNormal B) : Desingularization.LogRegularModels.normalization A ≤ B := fun x hx =>
  hN x (isIntegral_of_le hB h (mem_normalization_iff.1 hx))

theorem normalization_eq_self {A : Subalgebra k K} (hN : IsNormal A) : Desingularization.LogRegularModels.normalization A = A :=
  le_antisymm (normalization_le hB le_rfl hN) (le_normalization A)

end

theorem mem_spanIn_one_iff {O : Subalgebra k K} {x : K} : x ∈ Desingularization.LogRegularModels.spanIn O {1} ↔ x ∈ O := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    show (a : K) * 1 ∈ O
    rw [mul_one]
    exact a.2
  · intro h
    exact ⟨⟨x, h⟩, by show x * 1 = x; rw [mul_one]⟩

theorem mem_integralClosureIdeal_one_iff (hB : SubalgebraSpectrumProperties k) (hI : IntegralClosureProperties k) {R : Subalgebra k K} {x : K} :
    x ∈ Desingularization.LogRegularModels.integralClosureIdeal R {1} ↔ IsIntegral R x := by
  rw [hI.val, hB.normal_val]
  simp only [mem_spanIn_one_iff]

theorem mem_of_mem_spanIn {A S : Subalgebra k K} (h : A ≤ S) {X : Set K} (hX : X ⊆ S) :
    ∀ f ∈ Desingularization.LogRegularModels.spanIn A X, f ∈ S := by
  intro f hf
  change f ∈ Submodule.span A X at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem (h r.2) a

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isLocalizationOf_trans {A B C : Subalgebra k K} (h1 : IsLocalizationOf A B) (h2 : IsLocalizationOf B C) : IsLocalizationOf A C := by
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
    exact isUnitIn_mul u2 (isUnitIn_mul (isUnitIn_of_le h2.1 u1') (isUnitIn_of_le h2.1 u2'))
  · field_simp

theorem isLocalizationOf_adjoin {A R : Subalgebra k K} (h : IsLocalizationOf A R) (X : Set K) :
    IsLocalizationOf (Algebra.adjoin k ((A : Set K) ∪ X)) (Algebra.adjoin k ((R : Set K) ∪ X)) := by
  have hle : Algebra.adjoin k ((A : Set K) ∪ X) ≤ Algebra.adjoin k ((R : Set K) ∪ X) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ h.1)
  refine ⟨hle, fun x hx => ?_⟩
  suffices H : ∃ a ∈ Algebra.adjoin k ((A : Set K) ∪ X), ∃ b ∈ A, Desingularization.LogRegularModels.IsUnitIn R b ∧ x = a / b by
    obtain ⟨a, ha, b, hb, u, e⟩ := H
    exact ⟨a, ha, b, Algebra.subset_adjoin (Or.inl hb),
      isUnitIn_of_le (fun y hy => Algebra.subset_adjoin (Or.inl hy)) u, e⟩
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
variable (hB : SubalgebraSpectrumProperties k) (hI : IntegralClosureProperties k)
include hB hI

theorem isNormal_of_isLocalizationOf {A R : Subalgebra k K} (h : IsLocalizationOf A R) (hA : IsNormal A) : IsNormal R := by
  intro x hx
  have h1 : x ∈ Desingularization.LogRegularModels.integralClosureIdeal R {1} := (mem_integralClosureIdeal_one_iff hB hI).2 hx
  rw [hI.loc h] at h1
  refine mem_of_mem_span_of_subset (A := Desingularization.LogRegularModels.integralClosureIdeal A {1}) (fun y hy => h.1 (hA y ((mem_integralClosureIdeal_one_iff hB hI).1 hy))) x h1

theorem isLocalizationOf_normalization {A R : Subalgebra k K} (h : IsLocalizationOf A R) :
    IsLocalizationOf (Desingularization.LogRegularModels.normalization A) (Desingularization.LogRegularModels.normalization R) := by
  refine ⟨normalization_mono hB h.1, fun x hx => ?_⟩
  have h1 : x ∈ Desingularization.LogRegularModels.integralClosureIdeal R {1} := (mem_integralClosureIdeal_one_iff hB hI).2 (mem_normalization_iff.1 hx)
  rw [hI.loc h] at h1
  obtain ⟨b, hb, u, hbx⟩ := (hB.span_loc h).1 h1
  have hs : b * x ∈ Desingularization.LogRegularModels.normalization A :=
    mem_of_mem_spanIn (le_normalization A) (fun y hy => mem_normalization_iff.2 ((mem_integralClosureIdeal_one_iff hB hI).1 hy)) _ hbx
  refine ⟨b * x, hs, b, le_normalization A hb, isUnitIn_of_le (le_normalization R) u, ?_⟩
  rw [mul_div_cancel_left₀ _ u.2.1]

end
end Desingularization.SemistableReduction.Cubes.LogBlowupPoint
