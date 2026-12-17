import Desingularization.SemistableReduction.FunctionFieldModels.DominatingDiscreteValuationRing
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenter
import Desingularization.Statements

open IsLocalRing
namespace Desingularization.SemistableReduction.SchemeModels.ValuationCenters
open Desingularization.SemistableReduction.BallPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem rpow_lt_one_iff_of_nonneg {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : x ^ t < 1 ↔ x < 1 :=
  ⟨fun h => lt_of_not_ge fun h1 => (Real.one_le_rpow h1 ht.le).not_gt h, fun h => Real.rpow_lt_one hx h ht⟩

noncomputable def pointOfRealValuationRpow {v : K → ℝ} (hv : _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.IsRealValuation v) (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) {t : ℝ} (ht : 0 < t) :
    _root_.Desingularization.LogRegularModels.SeminormPoint k K where
  R := ⊤
  v x := v x ^ t
  junk _ hx := absurd Algebra.mem_top hx
  nonneg x := Real.rpow_nonneg (hv.nonneg x) t
  one := by rw [hv.one, Real.one_rpow]
  mul x _ y _ := by rw [hv.mul, Real.mul_rpow (hv.nonneg x) (hv.nonneg y)]
  add x _ y _ := by
    rcases le_total (v x) (v y) with h | h
    · exact (Real.rpow_le_rpow (hv.nonneg _) ((hv.add x y).trans (max_eq_right h).le) ht.le).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow (hv.nonneg _) ((hv.add x y).trans (max_eq_left h).le) ht.le).trans
        (le_max_left _ _)
  triv c := Real.rpow_le_one (hv.nonneg _) (hk c) ht.le
  supp x _ := by
    rw [Real.rpow_eq_zero_iff_of_nonneg (hv.nonneg x), hv.zero]
    simp only [_root_.Desingularization.LogRegularModels.IsUnitIn, Algebra.mem_top, true_and, and_true, ne_eq, not_not]
    exact ⟨fun h => h.1, fun h => ⟨h, ht.ne'⟩⟩

theorem mem_R_of_R_eq_top {w : _root_.Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) (x : K) : x ∈ w.R := by rw [hw]; trivial

def integersSubalgebra (w : _root_.Desingularization.LogRegularModels.SeminormPoint k K) (hw : w.R = ⊤) : Subalgebra k K where
  carrier := {x | w.v x ≤ 1}
  mul_mem' {x y} hx hy := by
    change w.v (x * y) ≤ 1
    rw [w.mul x (mem_R_of_R_eq_top hw x) y (mem_R_of_R_eq_top hw y)]
    exact mul_le_one₀ hx (w.nonneg y) hy
  add_mem' {x y} hx hy := (w.add x (mem_R_of_R_eq_top hw x) y (mem_R_of_R_eq_top hw y)).trans (max_le hx hy)
  algebraMap_mem' c := w.triv c

theorem v_mul_v_inv {w : _root_.Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul x (mem_R_of_R_eq_top hw x) _ (mem_R_of_R_eq_top hw _), mul_inv_cancel₀ hx, w.one]

theorem mem_or_inv_mem_integersSubalgebra {w : _root_.Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) (x : K) : x ∈ integersSubalgebra w hw ∨ x⁻¹ ∈ integersSubalgebra w hw := by
  by_cases hx : x = 0
  · left; rw [hx]; exact (integersSubalgebra w hw).zero_mem
  have := v_mul_v_inv hw hx
  change w.v x ≤ 1 ∨ w.v x⁻¹ ≤ 1
  by_contra h
  push_neg at h
  nlinarith [h.1, h.2]

theorem dominates_integersSubalgebra {w : _root_.Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) {R : Subalgebra k K} (h : w.HasCenter R) : _root_.Desingularization.LogRegularModels.Dominates (integersSubalgebra w hw) R := by
  refine ⟨fun f hf => (h.2 f hf).1, fun f ⟨hf, hu⟩ => ⟨(h.2 f hf).1, fun hu' => ?_⟩⟩
  have hlt := (h.2 f hf).2.2 hu
  have e := v_mul_v_inv hw hu'.2.1
  have h2 : w.v f⁻¹ ≤ 1 := hu'.2.2
  nlinarith [w.nonneg f, w.nonneg f⁻¹]

theorem center_unique {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {w : _root_.Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) {R₁ R₂ : Subalgebra k K}
    (h1 : R₁ ∈ W) (h2 : R₂ ∈ W) (c1 : w.HasCenter R₁) (c2 : w.HasCenter R₂) : R₁ = R₂ :=
  hW.2 R₁ h1 R₂ h2 (integersSubalgebra w hw) (mem_or_inv_mem_integersSubalgebra hw) (dominates_integersSubalgebra hw c1) (dominates_integersSubalgebra hw c2)

theorem center_of_dominates {w : _root_.Desingularization.LogRegularModels.SeminormPoint k K} {R R₀ : Subalgebra k K} (h : w.HasCenter R) (hd : _root_.Desingularization.LogRegularModels.Dominates R R₀) : w.HasCenter R₀ := by
  refine ⟨hd.1.trans h.1, fun f hf => ⟨(h.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(h.2 f (hd.1 hf)).2]
  constructor
  · intro hu hu0; exact hu (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hd.1 hu0)
  · intro hu; exact (hd.2 ⟨hf, hu⟩).2

theorem top_mem_of_isNormalVariety {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : (⊤ : Subalgebra k K) ∈ W := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hs, rfl⟩, -⟩ := hW
  exact Set.mem_biUnion hA (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.top_mem_spec (hs A hA).2.1)

theorem one_mem_spanIn_of_inv_mem {R : Subalgebra k K} {T : Set K} {f : K} (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R T) (h0 : f ≠ 0)
    (hi : f⁻¹ ∈ R) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
  have := Submodule.smul_mem (Submodule.span R T) (⟨f⁻¹, hi⟩ : R) hf
  rw [Subalgebra.smul_def, smul_eq_mul, show ((⟨f⁻¹, hi⟩ : R) : K) = f⁻¹ from rfl, inv_mul_cancel₀ h0] at this
  exact this

theorem le_of_mem_spanIn_of_le {R : Subalgebra k K} {S : Set K} {v : K → ℝ} (hv : _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.IsRealValuation v) (hR : ∀ r ∈ R, v r ≤ 1) {M : ℝ}
    (hM : 0 ≤ M) (hS : ∀ s ∈ S, v s ≤ M) : ∀ f ∈ _root_.Desingularization.LogRegularModels.spanIn R S, v f ≤ M := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [(hv.zero 0).2 rfl]; exact hM
  | add x y _ _ hx hy => exact (hv.add x y).trans (max_le hx hy)
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, hv.mul]
    exact (mul_le_mul (hR r r.2) hx (hv.nonneg x) zero_le_one).trans (by rw [one_mul])
end Desingularization.SemistableReduction.SchemeModels.ValuationCenters

