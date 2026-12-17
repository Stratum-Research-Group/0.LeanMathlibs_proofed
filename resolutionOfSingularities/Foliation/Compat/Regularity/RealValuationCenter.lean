import Foliation.Compat.Regularity.DominatingDiscreteValuationRing
import Foliation.Compat.Algebra.LocalizationAndDomination
import Foliation.Compat.Regularity.BirationalModelProperties
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenter
import Desingularization.Statements
import Batteries.Tactic.Alias
import Desingularization.LogResolution.LogChartAlgebra.NormalVarieties
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts

set_option autoImplicit false
noncomputable section

end

noncomputable section
open IsLocalRing
namespace Foliation.Compat.Regularity
open Desingularization.LogRegularModels Torification
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem mem_R_of_R_eq_top {w : SeminormPoint k K} (hw : w.R = ⊤) (x : K) : x ∈ w.R := by
  rw [hw]
  exact Algebra.mem_top
def unitBallSubalgebra (w : SeminormPoint k K) (hw : w.R = ⊤) : Subalgebra k K where
  carrier := {x | w.v x ≤ 1}
  mul_mem' {x y} hx hy := by
    change w.v (x * y) ≤ 1
    rw [w.mul x (mem_R_of_R_eq_top hw x) y (mem_R_of_R_eq_top hw y)]
    exact mul_le_one₀ hx (w.nonneg y) hy
  add_mem' {x y} hx hy := (w.add x (mem_R_of_R_eq_top hw x) y (mem_R_of_R_eq_top hw y)).trans (max_le hx hy)
  algebraMap_mem' c := w.triv c
theorem point_v_zero (w : SeminormPoint k K) : w.v 0 = 0 := by
  refine (w.supp 0 (zero_mem _)).2 ?_
  rintro ⟨-, h, -⟩
  exact h rfl
theorem point_v_mul_v_inv_eq_one {w : SeminormPoint k K} (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul x (mem_R_of_R_eq_top hw x) x⁻¹ (mem_R_of_R_eq_top hw _), mul_inv_cancel₀ hx, w.one]
theorem mem_or_inv_mem_unitBallSubalgebra {w : SeminormPoint k K} (hw : w.R = ⊤) (x : K) : x ∈ unitBallSubalgebra w hw ∨ x⁻¹ ∈ unitBallSubalgebra w hw := by
  show w.v x ≤ 1 ∨ w.v x⁻¹ ≤ 1
  by_cases hx : x = 0
  · left
    rw [hx, point_v_zero]
    exact zero_le_one
  · rcases le_or_gt (w.v x) 1 with h | h
    · exact Or.inl h
    · right
      by_contra h'
      replace h' := lt_of_not_ge h'
      have e := point_v_mul_v_inv_eq_one hw hx
      nlinarith
theorem dominates_unitBallSubalgebra {w : SeminormPoint k K} (hw : w.R = ⊤) {R : Subalgebra k K} (h : w.HasCenter R) : Dominates (unitBallSubalgebra w hw) R := by
  obtain ⟨-, hc⟩ := h
  refine ⟨fun f hf => (hc f hf).1, ?_⟩
  rintro f ⟨hfR, hnu⟩
  have hlt : w.v f < 1 := (hc f hfR).2.2 hnu
  refine ⟨show w.v f ≤ 1 from hlt.le, ?_⟩
  rintro ⟨-, h0, hinv⟩
  have hinv' : w.v f⁻¹ ≤ 1 := hinv
  have e := point_v_mul_v_inv_eq_one hw h0
  nlinarith [w.nonneg f, w.nonneg f⁻¹]
theorem eq_of_hasCenter_of_mem_variety {W : Model k K} (hW : IsNormalVariety W) {w : SeminormPoint k K} (hw : w.R = ⊤) {R₁ R₂ : Subalgebra k K}
    (h1 : R₁ ∈ W) (h2 : R₂ ∈ W) (c1 : w.HasCenter R₁) (c2 : w.HasCenter R₂) : R₁ = R₂ := by
  obtain ⟨-, hsep⟩ := hW
  exact hsep R₁ h1 R₂ h2 (unitBallSubalgebra w hw) (mem_or_inv_mem_unitBallSubalgebra hw) (dominates_unitBallSubalgebra hw c1) (dominates_unitBallSubalgebra hw c2)
theorem hasCenter_of_dominates {w : SeminormPoint k K} {R R₀ : Subalgebra k K} (h : w.HasCenter R) (hd : Dominates R R₀) : w.HasCenter R₀ := by
  obtain ⟨hRw, hc⟩ := h
  obtain ⟨hle, hnu⟩ := hd
  refine ⟨hle.trans hRw, fun f hf => ⟨(hc f (hle hf)).1, fun hlt hu => ?_, fun hnu' => ?_⟩⟩
  · exact (hc f (hle hf)).2.1 hlt ⟨hle hu.1, hu.2.1, hle hu.2.2⟩
  · exact (hc f (hle hf)).2.2 (hnu ⟨hf, hnu'⟩).2
theorem one_mem_spanIn_of_inv_mem {R : Subalgebra k K} {T : Set K} {f : K} (hf : f ∈ spanIn R T) (h0 : f ≠ 0)
    (hi : f⁻¹ ∈ R) : (1 : K) ∈ spanIn R T := by
  have h := (Submodule.span R T).smul_mem (⟨f⁻¹, hi⟩ : R) hf
  have e : ((⟨f⁻¹, hi⟩ : R) • f) = (1 : K) := by
    show f⁻¹ * f = 1
    exact inv_mul_cancel₀ h0
  rw [e] at h
  exact h

theorem realValuation_le_of_mem_spanIn {R : Subalgebra k K} {S : Set K} {v : K → ℝ} (hv : Desingularization.SemistableReduction.SchemeModels.ValuationCenters.IsRealValuation v) (hR : ∀ r ∈ R, v r ≤ 1) {M : ℝ}
    (hM : 0 ≤ M) (hS : ∀ s ∈ S, v s ≤ M) : ∀ f ∈ spanIn R S, v f ≤ M := by
  intro f hf
  have hf' : f ∈ Submodule.span R S := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [(hv.zero 0).2 rfl]; exact hM
  | add x y _ _ hx hy => exact (hv.add x y).trans (max_le hx hy)
  | smul r x _ hx =>
    change v ((r : K) * x) ≤ M
    rw [hv.mul]
    calc v (r : K) * v x ≤ 1 * M := mul_le_mul (hR _ r.2) hx (hv.nonneg x) zero_le_one
      _ = M := one_mul M

theorem top_mem_of_isNormalVariety {W : Model k K} (hW : IsNormalVariety W) : (⊤ : Subalgebra k K) ∈ W :=
  Desingularization.LogResolution.BirationalAlgebra.VarietyProperties.top_mem_of_isNormalVariety
    (Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k) hW

theorem rpow_lt_one_iff_of_nonneg {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : x ^ t < 1 ↔ x < 1 := by
  constructor
  · intro h
    by_contra h1
    exact absurd h (not_lt.2 (Real.one_le_rpow (not_lt.1 h1) ht.le))
  · intro h
    exact Real.rpow_lt_one hx h ht

noncomputable def pointOfRealValuationRpow {v : K → ℝ} (hv : Desingularization.SemistableReduction.SchemeModels.ValuationCenters.IsRealValuation v) (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) {t : ℝ} (ht : 0 < t) :
    SeminormPoint k K where
  R := ⊤
  v x := v x ^ t
  junk x hx := (hx Algebra.mem_top).elim
  nonneg x := Real.rpow_nonneg (hv.nonneg x) t
  one := by rw [hv.one, Real.one_rpow]
  mul x _ y _ := by rw [hv.mul x y]; exact Real.mul_rpow (hv.nonneg x) (hv.nonneg y)
  add x _ y _ := by
    rcases le_total (v x) (v y) with h | h
    · rw [max_eq_right (Real.rpow_le_rpow (hv.nonneg x) h ht.le)]
      exact Real.rpow_le_rpow (hv.nonneg _) ((hv.add x y).trans (max_eq_right h).le) ht.le
    · rw [max_eq_left (Real.rpow_le_rpow (hv.nonneg y) h ht.le)]
      exact Real.rpow_le_rpow (hv.nonneg _) ((hv.add x y).trans (max_eq_left h).le) ht.le
  triv c := Real.rpow_le_one (hv.nonneg _) (hk c) ht.le
  supp x _ := by
    rw [Real.rpow_eq_zero (hv.nonneg x) ht.ne', hv.zero]
    unfold Desingularization.LogRegularModels.IsUnitIn
    constructor
    · rintro rfl ⟨-, h0, -⟩
      exact h0 rfl
    · intro h
      by_contra hx
      exact h ⟨Algebra.mem_top, hx, Algebra.mem_top⟩

end Foliation.Compat.Regularity
