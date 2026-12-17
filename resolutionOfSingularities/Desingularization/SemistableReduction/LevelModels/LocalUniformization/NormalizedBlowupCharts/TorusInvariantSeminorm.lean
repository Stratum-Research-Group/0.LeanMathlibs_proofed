import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.ShiftedExponent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

namespace DeformationFixesTorusInvariantSeminorm
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isLocalizationOf_trans {A R S : Subalgebra vk.integer K} (h1 : IsLocalizationOf A R) (h2 : IsLocalizationOf R S) : IsLocalizationOf A S := by
  refine ⟨h1.1.trans h2.1, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := h2.2 x hx
  obtain ⟨a1, ha1, a2, ha2, ha2u, rfl⟩ := h1.2 a ha
  obtain ⟨b1, hb1, b2, hb2, hb2u, rfl⟩ := h1.2 b hb
  have ua2 : IsUnitIn S a2 := ⟨h2.1 ha2u.1, ha2u.2.1, h2.1 ha2u.2.2⟩
  have ub2 : IsUnitIn S b2 := ⟨h2.1 hb2u.1, hb2u.2.1, h2.1 hb2u.2.2⟩
  have hb1e : b1 = b1 / b2 * b2 := (div_mul_cancel₀ b1 ub2.2.1).symm
  have ub1 : IsUnitIn S b1 := by rw [hb1e]; exact isUnitIn_mul hbu ub2
  refine ⟨a1 * b2, A.mul_mem ha1 hb2, a2 * b1, A.mul_mem ha2 hb1, isUnitIn_mul ua2 ub1, ?_⟩
  have := ua2.2.1; have := ub1.2.1; have := ub2.2.1
  field_simp

theorem isBoundedOnPolydisc_sum (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties vk) {σ : Type} {w : SeminormPoint vk K} {α : Type}
    (s : Finset α) (F : α → MvPowerSeries σ K) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a ∈ s, IsBoundedOnPolydisc w (fun _ => 1) (F a) t) : IsBoundedOnPolydisc w (fun _ => 1) (∑ a ∈ s, F a) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨fun d => by rw [map_zero]; exact w.R.zero_mem, fun d => ?_⟩
    rw [map_zero, toFun_zero, zero_mul]; exact ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hWeightedBoundProperties.add (fun _ => zero_le_one) (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).1

end DeformationFixesTorusInvariantSeminorm

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem deformationFixesTorusInvariantSeminorm_of_weightedBoundProperties (hWeightedBoundProperties : WeightedBoundProperties vk) (hB : SpecLocalizationProperties vk) : DeformationFixesTorusInvariantSeminorm vk := by
  intro K _ _ j σ _ G tor t η A R htor hmove hsc hfix hA hRA _ hloc
  classical
  have hAR : IsLocalizationOf A η.R := DeformationFixesTorusInvariantSeminorm.isLocalizationOf_trans ((hB.spec_iff).1 hRA).2 hloc
  refine hWeightedBoundProperties.frac t (fun _ => zero_le_one) hmove hAR fun f hf => ?_
  have hf' : f ∈ ⨆ l, (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule A := hA ((Subalgebra.mem_toSubmodule A).2 hf)
  rw [Submodule.mem_iSup_iff_exists_dfinsupp'] at hf'
  obtain ⟨F, hF⟩ := hf'
  have hg : ∀ l, (F l : K) ∈ G.pc l ∧
      (F l : K) ∈ A := fun l => (F l).2
  have hfs : f = ∑ l ∈ F.support, (F l : K) := by rw [← hF]; rfl
  have hgR : ∀ l, (F l : K) ∈ η.R := fun l => hAR.1 (hg l).2
  have hle := DeformationFixesTorusInvariantSeminorm.toFun_component_le_toFun_sum G tor htor η hfix F.support (fun l => (F l : K))
    (fun l _ => ⟨(hg l).1, hgR l⟩)
  rw [← hfs] at hle
  have htf : t f = ∑ l ∈ F.support, t (F l : K) := by
    rw [hfs, map_sum]
  rw [htf]
  refine DeformationFixesTorusInvariantSeminorm.isBoundedOnPolydisc_sum k hWeightedBoundProperties _ _ (η.nonneg f) fun l hl => ?_
  obtain ⟨u, hu, -, htu⟩ := hsc _ ⟨l, (hg l).1⟩
  rw [htu]
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [coeff_C_mul]; exact η.R.mul_mem (hgR l) (DeformationFixesTorusInvariantSeminorm.mem_support_and_le_one_of_mem_bot η (hu d)).1
  · rw [coeff_C_mul, DeformationFixesTorusInvariantSeminorm.radiusPow_one, mul_one, η.mul _ (hgR l) _ (DeformationFixesTorusInvariantSeminorm.mem_support_and_le_one_of_mem_bot η (hu d)).1]
    calc _ ≤ η.v f * 1 := mul_le_mul (hle l hl) (DeformationFixesTorusInvariantSeminorm.mem_support_and_le_one_of_mem_bot η (hu d)).2 (η.nonneg _) (η.nonneg _)
      _ = η.v f := mul_one _

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
