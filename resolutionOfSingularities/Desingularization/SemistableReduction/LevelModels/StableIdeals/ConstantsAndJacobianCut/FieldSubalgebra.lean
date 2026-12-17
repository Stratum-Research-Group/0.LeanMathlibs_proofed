import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

def ContainsConstants (R : Subalgebra vk.integer K) : Prop := ∀ c : k, algebraMap k K c ∈ R

def toSubalgebraOfConstants (R : Subalgebra vk.integer K) (h : ContainsConstants R) : Subalgebra k K :=
  { R.toSubsemiring with algebraMap_mem' := h }

theorem ContainsConstants.mono {R R' : Subalgebra vk.integer K} (h : ContainsConstants R) (hle : R ≤ R') : ContainsConstants R' := fun c => hle (h c)

section
variable {R R' : Subalgebra vk.integer K} (h : ContainsConstants R) (h' : ContainsConstants R')

theorem nonUnits_toFieldSubalgebra : Desingularization.LogRegularModels.nonUnits (toSubalgebraOfConstants R h) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := rfl

theorem spanIn_toFieldSubalgebra (S : Set K) : Desingularization.LogRegularModels.spanIn (toSubalgebraOfConstants R h) S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span (toSubalgebraOfConstants R h) S := hx
    clear hx
    show x ∈ Submodule.span R S
    induction hx' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : a • x = (⟨(a : K), a.2⟩ : R) • x := rfl
      rw [this]; exact Submodule.smul_mem _ _ hx
  · intro x hx
    have hx' : x ∈ Submodule.span R S := hx
    clear hx
    show x ∈ Submodule.span (toSubalgebraOfConstants R h) S
    induction hx' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : a • x = (⟨(a : K), a.2⟩ : toSubalgebraOfConstants R h) • x := rfl
      rw [this]; exact Submodule.smul_mem _ _ hx

theorem radical_toFieldSubalgebra (S : Set K) : Desingularization.LogRegularModels.radical (toSubalgebraOfConstants R h) S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R S := by
  ext f
  show (f ∈ toSubalgebraOfConstants R h ∧ ∃ n : ℕ, f ^ n ∈ Desingularization.LogRegularModels.spanIn (toSubalgebraOfConstants R h) S) ↔ (f ∈ R ∧ ∃ n : ℕ, f ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S)
  rw [spanIn_toFieldSubalgebra]; rfl

theorem closureIdeal_toFieldSubalgebra : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (toSubalgebraOfConstants R' h') (toSubalgebraOfConstants R h) = Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal R' R := rfl
end

theorem hasConstants_of_isUnitIn_algebraMap (R : Subalgebra vk.integer K) {ϖ : k} (hlt : vk ϖ < 1) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap k K ϖ)) : ContainsConstants R := by
  intro c
  by_cases h0 : c = 0
  · rw [h0, map_zero]; exact R.zero_mem
  have hv0 : vk c ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (pos_iff_ne_zero.mpr hv0)) hlt
  have hc : vk (c * ϖ ^ n) ≤ 1 := by
    rw [map_mul, map_pow]
    calc vk c * vk ϖ ^ n ≤ vk c * (vk c)⁻¹ := mul_le_mul_of_nonneg_left hn.le zero_le
      _ = 1 := mul_inv_cancel₀ hv0
  have he : algebraMap k K c = algebraMap k K (c * ϖ ^ n) * (algebraMap k K ϖ)⁻¹ ^ n := by
    rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hU.2.1, one_pow, mul_one]
  rw [he]
  exact R.mul_mem (R.algebraMap_mem (⟨_, hc⟩ : vk.integer)) (pow_mem hU.2.2 n)

theorem isUnitIn_algebraMap_of_ne_zero {R : Subalgebra vk.integer K} (h : ContainsConstants R) {c : k} (hc : c ≠ 0) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap k K c) :=
  ⟨h c, (map_ne_zero _).2 hc, by rw [← map_inv₀]; exact h _⟩

theorem exists_C_mul_isPrimitive {σ : Type} (q : MvPolynomial σ k) (hq : q ≠ 0) : ∃ c : k, c ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk (MvPolynomial.C c * q) := by
  classical
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image q.support (fun m => vk (q.coeff m)) (MvPolynomial.support_nonempty.2 hq)
  have hc0 : q.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hm₀
  have hv0 : vk (q.coeff m₀) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  refine ⟨(q.coeff m₀)⁻¹, inv_ne_zero hc0, fun m => ?_, m₀, ?_⟩
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hm : m ∈ q.support
    · calc (vk (q.coeff m₀))⁻¹ * vk (q.coeff m) ≤ (vk (q.coeff m₀))⁻¹ * vk (q.coeff m₀) :=
            mul_le_mul_of_nonneg_left (hmax m hm) zero_le
        _ = 1 := inv_mul_cancel₀ hv0
    · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero]; exact zero_le
  · rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc0, map_one]

theorem ne_zero_of_isPrimitive {σ : Type} {q : MvPolynomial σ k} (h : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk q) : q ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm⟩ := h.2
  simp at hm

end Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra
