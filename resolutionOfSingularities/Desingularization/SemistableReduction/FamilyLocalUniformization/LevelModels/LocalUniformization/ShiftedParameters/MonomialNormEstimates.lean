import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.ExtensionEmbeddingOnGenerators
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.PointsOnAdjoinImage
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.RestrictionOfNearPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.NormOneElements

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_mul_sub_mul_lt {α α₀ β β₀ : Ω} (h1 : ‖α - α₀‖ < ‖α₀‖) (h2 : ‖β - β₀‖ < ‖β₀‖) :
    ‖α * β - α₀ * β₀‖ < ‖α₀ * β₀‖ := by
  have hα0 : 0 < ‖α₀‖ := lt_of_le_of_lt (norm_nonneg _) h1
  have hβ0 : 0 < ‖β₀‖ := lt_of_le_of_lt (norm_nonneg _) h2
  have e : α * β - α₀ * β₀ = α₀ * (β - β₀) + (α - α₀) * β₀ + (α - α₀) * (β - β₀) := by ring
  rw [e, norm_mul α₀ β₀]
  refine lt_of_le_of_lt ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (IsUltrametricDist.norm_add_le_max _ _) le_rfl)) (max_lt (max_lt ?_ ?_) ?_)
  · rw [norm_mul]; exact mul_lt_mul_of_pos_left h2 hα0
  · rw [norm_mul]; exact mul_lt_mul_of_pos_right h1 hβ0
  · rw [norm_mul]; exact mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)

theorem norm_eq_of_norm_sub_lt {α α₀ : Ω} (h : ‖α - α₀‖ < ‖α₀‖) : ‖α‖ = ‖α₀‖ := by
  have e : α = α₀ + (α - α₀) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne']
  exact max_eq_left h.le

theorem norm_inv_sub_inv_lt_of_norm_sub_lt {α α₀ : Ω} (h : ‖α - α₀‖ < ‖α₀‖) : ‖α⁻¹ - α₀⁻¹‖ < ‖α₀⁻¹‖ := by
  have hα0 : 0 < ‖α₀‖ := lt_of_le_of_lt (norm_nonneg _) h
  have hn := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_eq_of_norm_sub_lt h
  have ha : α ≠ 0 := fun e => by rw [e, norm_zero] at hn; exact hα0.ne' hn.symm
  have ha0 : α₀ ≠ 0 := fun e => by rw [e, norm_zero] at hα0; exact lt_irrefl _ hα0
  rw [inv_sub_inv ha ha0, norm_div, norm_mul, hn, norm_inv, norm_sub_rev]
  rw [div_lt_iff₀ (mul_pos hα0 hα0)]
  calc ‖α - α₀‖ < ‖α₀‖ := h
    _ = ‖α₀‖⁻¹ * (‖α₀‖ * ‖α₀‖) := by field_simp

theorem norm_pow_sub_pow_lt {α α₀ : Ω} (h : ‖α - α₀‖ < ‖α₀‖) (m : ℕ) : ‖α ^ m - α₀ ^ m‖ < ‖α₀ ^ m‖ := by
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_mul_sub_mul_lt ih h

theorem norm_zpow_sub_zpow_lt {α α₀ : Ω} (h : ‖α - α₀‖ < ‖α₀‖) (m : ℤ) : ‖α ^ m - α₀ ^ m‖ < ‖α₀ ^ m‖ := by
  cases m with
  | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_pow_sub_pow_lt h n
  | negSucc n => simp only [zpow_negSucc]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_inv_sub_inv_lt_of_norm_sub_lt (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_pow_sub_pow_lt h (n + 1))

theorem norm_mul_prod_zpow_sub_lt {r : ℕ} {e e₀ : Ω} {x x₀ : Fin r → Ω} (he : ‖e - e₀‖ < ‖e₀‖) (hx : ∀ i, ‖x i - x₀ i‖ < ‖x₀ i‖)
    (m : Fin r → ℤ) : ‖e * ∏ i, x i ^ m i - e₀ * ∏ i, x₀ i ^ m i‖ < ‖e₀ * ∏ i, x₀ i ^ m i‖ := by
  have key : ∀ s : Finset (Fin r), ‖∏ i ∈ s, x i ^ m i - ∏ i ∈ s, x₀ i ^ m i‖ < ‖∏ i ∈ s, x₀ i ^ m i‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_mul_sub_mul_lt (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_zpow_sub_zpow_lt (hx j) (m j)) ih
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_mul_sub_mul_lt he (key Finset.univ)

theorem zpow_eq_pow_toNat_div_pow_toNat {z : Ω} (hz : z ≠ 0) (m : ℤ) : z ^ m = z ^ m.toNat / z ^ (-m).toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz]; congr 1; omega

theorem prod_zpow_eq_div_prod_pow_toNat {r : ℕ} {z : Fin r → Ω} (hz : ∀ i, z i ≠ 0) (m : Fin r → ℤ) :
    ∏ i, z i ^ m i = (∏ i, z i ^ (m i).toNat) / ∏ i, z i ^ (-m i).toNat := by
  rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun i _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.zpow_eq_pow_toNat_div_pow_toNat (hz i) (m i)

theorem map_eq_map_mul_prod_zpow {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) {r : ℕ} (y e : B) (x : Fin r → B)
    (hx : ∀ i, (x i : Ω) ≠ 0) (hφx : ∀ i, φ (x i) ≠ 0) (m : Fin r → ℤ)
    (h : (y : Ω) = e * ∏ i, (x i : Ω) ^ m i) : φ y = φ e * ∏ i, φ (x i) ^ m i := by
  have hne : ∏ i, (x i : Ω) ^ (-m i).toNat ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)
  have hne' : ∏ i, φ (x i) ^ (-m i).toNat ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hφx i)
  have key : y * ∏ i, x i ^ (-m i).toNat = e * ∏ i, x i ^ (m i).toNat := Subtype.ext (by
    push_cast
    rw [h, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.prod_zpow_eq_div_prod_pow_toNat hx, mul_assoc, div_mul_cancel₀ _ hne])
  have k2 := congrArg φ key
  simp only [map_mul, map_prod, map_pow] at k2
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.prod_zpow_eq_div_prod_pow_toNat hφx, ← mul_div_assoc, eq_div_iff hne', k2]

theorem norm_map_sub_lt_of_eq_mul_prod_zpow {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (φ φ₀ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) {r : ℕ} (y e : B) (x : Fin r → B)
    (hx : ∀ i, (x i : Ω) ≠ 0) (hφx : ∀ i, φ (x i) ≠ 0) (hφ₀x : ∀ i, φ₀ (x i) ≠ 0) (m : Fin r → ℤ)
    (h : (y : Ω) = e * ∏ i, (x i : Ω) ^ m i) (he : ‖φ e - φ₀ e‖ < ‖φ₀ e‖)
    (hxr : ∀ i, ‖φ (x i) - φ₀ (x i)‖ < ‖φ₀ (x i)‖) : ‖φ y - φ₀ y‖ < ‖φ₀ y‖ := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.map_eq_map_mul_prod_zpow φ y e x hx hφx m h, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.map_eq_map_mul_prod_zpow φ₀ y e x hx hφ₀x m h]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_mul_prod_zpow_sub_lt he hxr m

theorem map_smul_eq_algebraMap_mul {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (ψ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (z : B) :
    ψ (c • z) = algebraMap k Ω (c : k) * ψ z := by
  have h : ψ (c • z) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω c * ψ z := by rw [map_smul, Algebra.smul_def]
  exact h

theorem coe_smul_eq_algebraMap_mul {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (z : B) :
    ((c • z : B) : Ω) = algebraMap k Ω (c : k) * z := by
  have h : ((c • z : B) : Ω) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω c * z := by rw [Subalgebra.coe_smul, Algebra.smul_def]
  exact h

theorem norm_map_sub_lt_of_eq_const_mul_prod_zpow {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (φ φ₀ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) {r : ℕ} (y e : B) (x : Fin r → B)
    (hx : ∀ i, (x i : Ω) ≠ 0) (hφx : ∀ i, φ (x i) ≠ 0) (hφ₀x : ∀ i, φ₀ (x i) ≠ 0) (m : Fin r → ℤ) (γ : k) (hγ : γ ≠ 0)
    (h : (y : Ω) = algebraMap k Ω γ * e * ∏ i, (x i : Ω) ^ m i) (he : ‖φ e - φ₀ e‖ < ‖φ₀ e‖)
    (hxr : ∀ i, ‖φ (x i) - φ₀ (x i)‖ < ‖φ₀ (x i)‖) : ‖φ y - φ₀ y‖ < ‖φ₀ y‖ := by
  have hγΩ : algebraMap k Ω γ ≠ 0 := (map_ne_zero _).2 hγ
  by_cases h1 : ‖algebraMap k Ω γ‖ ≤ 1
  · have hm : γ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := by
      show ‖algebraMap k Ω γ‖₊ ≤ 1
      exact_mod_cast h1
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_map_sub_lt_of_eq_mul_prod_zpow φ φ₀ y ((⟨γ, hm⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) • e) x hx hφx hφ₀x m ?_ ?_ hxr
    · rw [h, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.coe_smul_eq_algebraMap_mul]
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.map_smul_eq_algebraMap_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.map_smul_eq_algebraMap_mul, ← mul_sub, norm_mul, norm_mul]
      exact mul_lt_mul_of_pos_left he (norm_pos_iff.2 hγΩ)
  · have h2 : ‖algebraMap k Ω γ⁻¹‖ ≤ 1 := by
      rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 h1).le
    have hm : γ⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := by
      show ‖algebraMap k Ω γ⁻¹‖₊ ≤ 1
      exact_mod_cast h2
    have h3 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_map_sub_lt_of_eq_mul_prod_zpow φ φ₀ ((⟨γ⁻¹, hm⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) • y) e x hx hφx hφ₀x m (by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.coe_smul_eq_algebraMap_mul, h, map_inv₀, mul_assoc, inv_mul_cancel_left₀ hγΩ]) he hxr
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.map_smul_eq_algebraMap_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.map_smul_eq_algebraMap_mul, ← mul_sub, norm_mul, norm_mul] at h3
    exact lt_of_mul_lt_mul_left h3 (norm_nonneg _)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto
