import Desingularization.WeakFactorization.BirationalCobordism.WeightIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {F : GradedExtension k K L}
  {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

private lemma mem_of_liesOver' {i : K →ₐ[k] L} {R' : Subalgebra k L} {R : Subalgebra k K}
    (h : LiesOver i R' R) {g : K} (hg : g ∈ R) : i g ∈ R' := by
  unfold LiesOver _root_.Desingularization.LogRegularModels.Dominates at h
  exact h.1 (Subalgebra.mem_map.2 ⟨g, hg, rfl⟩)

private lemma spanIn_closure' {R : Subalgebra k L} {S : Set L} (P : L → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ r ∈ R, ∀ x, P x → P (r * x))
    (hS : ∀ x ∈ S, P x) : ∀ x ∈ _root_.Desingularization.LogRegularModels.spanIn R S, P x := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => exact h0
  | add y w _ _ hy hw => exact hadd y w hy hw
  | smul r y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact hmul r r.2 y hy

private lemma gradingElement_ne_zero' (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  intro h
  apply F.transcendental
  rw [h]
  exact isAlgebraic_zero

theorem weightIdeal_subset (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R0 : Subalgebra k K} (hR0 : R0 ∈ Y) {n c : ℕ} {g : K}
    (hg : g ∈ interpolatedIdeals J0 Jinf n c R0) : g ∈ R0 := by
  have hg' : g ∈ J0 c R0 ∩ Jinf (n - c) R0 := hg
  exact ideal_subset hH.is_variety (hH.ideal_at_zero c) hR0 hg'.1

theorem homogenizedIdeal_subset (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {n : ℕ} {R : Subalgebra k L} (hz : F.gradingElement ∈ R) :
    extendedIdeal F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf n) n R ⊆ R := by
  intro x hx
  unfold extendedIdeal at hx
  refine spanIn_closure' (fun y => y ∈ R) R.zero_mem (fun _ _ => R.add_mem)
    (fun r hr y hy => R.mul_mem hr hy) ?_ x hx
  rintro f ⟨a, -, R1, hR1, ho, g, hg, rfl⟩
  have hpow : F.gradingElement ^ ((1 : ℤ) * (a : ℤ)) = F.gradingElement ^ a := by
    rw [one_mul, zpow_natCast]
  rw [hpow]
  exact R.mul_mem (mem_of_liesOver' ho (weightIdeal_subset hH hR1 hg)) (R.pow_mem hz a)

theorem parameter_inv_pow_mul_mem_of_mem_homogenizedIdeal (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {n : ℕ} {R : Subalgebra k L} (hz : F.gradingElement⁻¹ ∈ R)
    {x : L} (hx : x ∈ extendedIdeal F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf n) n R) : F.gradingElement⁻¹ ^ n * x ∈ R := by
  have hz0 := gradingElement_ne_zero' F
  unfold extendedIdeal at hx
  refine spanIn_closure' (fun y => F.gradingElement⁻¹ ^ n * y ∈ R) (by simp)
    (fun y w hy hw => by rw [mul_add]; exact R.add_mem hy hw)
    (fun r hr y hy => by rw [mul_left_comm]; exact R.mul_mem hr hy) ?_ x hx
  rintro f ⟨a, ha, R1, hR1, ho, g, hg, rfl⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show a ≤ n from ha)
  have heq : F.gradingElement⁻¹ ^ n * (F.embedding g * F.gradingElement ^ ((1 : ℤ) * (a : ℤ))) =
      F.embedding g * F.gradingElement⁻¹ ^ m := by
    rw [one_mul, zpow_natCast, hm, inv_pow, inv_pow, pow_add]
    field_simp
  show F.gradingElement⁻¹ ^ n * (F.embedding g * F.gradingElement ^ ((1 : ℤ) * (a : ℤ))) ∈ R
  rw [heq]
  exact R.mul_mem (mem_of_liesOver' ho (weightIdeal_subset hH hR1 hg)) (R.pow_mem hz m)

theorem isUnitIn_parameter_of_one_mem (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {a : ℚ} (ha0 : 0 < a) (han : a < a₀ + b₀ + 1)
    {R : Subalgebra k L} (hR : R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf a) (h1 : (1 : L) ∈ F.pullbackIdeal Y I R) : _root_.Desingularization.LogRegularModels.IsUnitIn R F.gradingElement := by
  unfold quotientAtWeight weightSliceSpace at hR
  obtain ⟨hRB, a₁, ha₁, a₂, ha₂, h1a, h2a⟩ := hR
  unfold weightSet at ha₁ ha₂
  obtain ⟨-, R1, hR1, ho1, g₁, hg₁, -, hE1⟩ := ha₁
  obtain ⟨-, R2, hR2, ho2, g₂, hg₂, -, hE2⟩ := ha₂
  have hloc := isLocal_of_mem_variety hH.is_variety_blowup hRB
  have hI1 : (1 : K) ∈ I R1 := one_mem_ideal_of_one_mem_pullback hH hloc hR1 ho1 h1
  have hz0 := gradingElement_ne_zero' F
  have hgen : ∀ c ≤ a₀ + b₀ + 1, F.gradingElement ^ c ∈
      extendedIdeal F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R := by
    intro c hc
    unfold extendedIdeal _root_.Desingularization.LogRegularModels.spanIn
    apply Submodule.subset_span
    refine ⟨c, hc, R1, hR1, ho1, 1, one_mem_weightIdeal hH hR1 hI1 _ _, ?_⟩
    rw [map_one, one_mul, one_mul, zpow_natCast]
  rcases parameter_mem_or_inv_mem hRB with hz | hz
  · refine ⟨hz, hz0, ?_⟩
    have h1mem := hgen 0 (Nat.zero_le _)
    rw [pow_zero, hE2] at h1mem
    unfold _root_.Desingularization.LogRegularModels.spanIn at h1mem
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at h1mem
    obtain ⟨r, hr⟩ := h1mem
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    have ha₂pos : 0 < a₂ := by
      have : (0 : ℚ) < a₂ := lt_of_lt_of_le ha0 h2a
      exact_mod_cast this
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ha₂pos)
    have hinv : F.gradingElement⁻¹ = (r : L) * F.embedding g₂ * F.gradingElement ^ m := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hz0]
      rw [hm, pow_add, pow_one] at hr
      linear_combination hr
    rw [hinv]
    exact R.mul_mem (R.mul_mem r.2 (mem_of_liesOver' ho2 (weightIdeal_subset hH hR2 hg₂))) (R.pow_mem hz m)
  · refine ⟨?_, hz0, hz⟩
    have hnmem := hgen (a₀ + b₀ + 1) le_rfl
    rw [hE1] at hnmem
    unfold _root_.Desingularization.LogRegularModels.spanIn at hnmem
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hnmem
    obtain ⟨r, hr⟩ := hnmem
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    have ha₁lt : a₁ < a₀ + b₀ + 1 := by
      have : (a₁ : ℚ) < a₀ + b₀ + 1 := lt_of_le_of_lt h1a han
      exact_mod_cast this
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt ha₁lt
    have h' : (r : L) * F.embedding g₁ = F.gradingElement ^ (m + 1) := by
      apply mul_right_cancel₀ (pow_ne_zero a₁ hz0)
      rw [hm] at hr
      linear_combination hr
    have hzeq : F.gradingElement = (r : L) * F.embedding g₁ * F.gradingElement⁻¹ ^ m := by
      rw [h', inv_pow, pow_succ]
      field_simp
    rw [hzeq]
    exact R.mul_mem (R.mul_mem r.2 (mem_of_liesOver' ho1 (weightIdeal_subset hH hR1 hg₁))) (R.pow_mem hz m)

end

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

theorem unitOffBoundary : UnitOffBoundary k F Y I a₀ b₀ J0 Jinf D := by
  unfold UnitOffBoundary
  intro hH a ha0 han R hR h1
  have hu := isUnitIn_parameter_of_one_mem hH ha0 han hR h1
  have hRB : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup
      (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf) := by
    unfold quotientAtWeight weightSliceSpace at hR
    exact hR.1
  have hinv : F.gradingElement⁻¹ ∈ R := hu.2.2
  refine ⟨(hH.bad_locus R hRB).2 (Or.inl hinv), F.gradingElement, ?_, hu⟩
  rw [GradedExtension.homogeneousPart, F.mem_grading_iff]
  exact ⟨1, by rw [map_one, one_mul, zpow_one]⟩

end

end Desingularization.WeakFactorization.BirationalCobordism
