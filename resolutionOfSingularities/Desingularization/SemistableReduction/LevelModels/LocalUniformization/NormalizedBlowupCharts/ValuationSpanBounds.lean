import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussExtensionTube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem toFun_zero (w : GlobalPrincipalization.SeminormPoint vk K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_le_of_mem_span (w : GlobalPrincipalization.SeminormPoint vk K) {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {S : Set K} (hS : S ⊆ R) {t : ℝ}
    (ht : 0 ≤ t) (hv : ∀ s ∈ S, w.v s ≤ t) : ∀ f ∈ span R S, f ∈ R ∧ w.v f ≤ t := by
  intro f hf
  have hf' : f ∈ Submodule.span R S := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact ⟨hS hx, hv x hx⟩
  | zero => exact ⟨R.zero_mem, by rw [toFun_zero]; exact ht⟩
  | add x y _ _ hx hy =>
    exact ⟨R.add_mem hx.1 hy.1, (w.add _ (hc.1 hx.1) _ (hc.1 hy.1)).trans (max_le hx.2 hy.2)⟩
  | smul a x _ hx =>
    have e : a • x = (a : K) * x := rfl
    rw [e]
    refine ⟨R.mul_mem a.2 hx.1, ?_⟩
    rw [w.mul _ (hc.1 a.2) _ (hc.1 hx.1)]
    exact (mul_le_of_le_one_left (w.nonneg _) (hc.2 _ a.2).1).trans hx.2

theorem radical_span (R : Subalgebra vk.integer K) (S : Set K) : radical R (span R S) = radical R S := by
  unfold radical span
  rw [Submodule.span_eq]

theorem map_mem_span_image (κ : K →ₐ[k] K') {O' : Subalgebra vk.integer K} {O : Subalgebra vk.integer K'} (h : ∀ x ∈ O', κ x ∈ O)
    {S : Set K} : ∀ x ∈ span O' S, κ x ∈ span O (κ '' S) := by
  intro x hx
  have hx' : x ∈ Submodule.span O' S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact (Submodule.span O (κ '' S)).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (Submodule.span O (κ '' S)).add_mem hx hy
  | smul a y _ hy =>
    have e : κ (a • y) = (⟨κ a, h a a.2⟩ : O) • κ y := by
      show κ ((a : K) * y) = κ a * κ y
      rw [map_mul]
    rw [e]
    exact (Submodule.span O (κ '' S)).smul_mem _ hy

theorem span_subset_span_of_subset_span {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ span R T) : span R S ⊆ span R T := by
  unfold span at *
  rw [SetLike.coe_subset_coe, Submodule.span_le]
  exact h

theorem isValuationSubalgebra_comap (κ : K →ₐ[k] K') {O : Subalgebra vk.integer K'} (hO : IsValuationSubalgebra O) : IsValuationSubalgebra (O.comap (κ.restrictScalars vk.integer)) := by
  intro x
  rcases hO (κ x) with h | h
  · exact Or.inl h
  · exact Or.inr (show κ x⁻¹ ∈ O by rw [map_inv₀]; exact h)

theorem map_mem_of_mem_normalization (κ : K →ₐ[k] K') {S : Subalgebra vk.integer K} {R : Subalgebra vk.integer K'} (hR : IsNormal R)
    (hS : ∀ x ∈ S, κ x ∈ R) : ∀ x ∈ GlobalPrincipalization.normalization S, κ x ∈ R := by
  have : GlobalPrincipalization.normalization S ≤ R.comap (κ.restrictScalars vk.integer) := by
    unfold GlobalPrincipalization.normalization
    rw [Algebra.adjoin_le_iff]
    intro x hx
    let φ : S →+* R :=
      { toFun := fun s => ⟨κ (s : K), hS s s.2⟩
        map_one' := Subtype.ext (map_one κ)
        map_mul' := fun a b => Subtype.ext (map_mul κ (a : K) b)
        map_zero' := Subtype.ext (map_zero κ)
        map_add' := fun a b => Subtype.ext (map_add κ (a : K) b) }
    have hi : IsIntegral R (κ.toRingHom x) :=
      IsIntegral.map_of_comp_eq φ κ.toRingHom (by ext s; rfl) hx
    exact hR _ hi
  exact fun x hx => this hx

theorem map_mem_of_mem_spec (hB : SpecLocalizationProperties vk) (κ : K →ₐ[k] K') {B y : Subalgebra vk.integer K} {R : Subalgebra vk.integer K'} (hy : y ∈ spec B)
    (hBR : ∀ x ∈ B, κ x ∈ R) (hU : ∀ b ∈ B, IsUnitIn y b → IsUnitIn R (κ b)) : ∀ x ∈ y, κ x ∈ R := by
  intro x hx
  obtain ⟨-, -, hl⟩ := hB.spec_iff.1 hy
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hl x hx
  rw [map_div₀, div_eq_mul_inv]
  exact R.mul_mem (hBR a ha) (hU b hb hu).2.2
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
