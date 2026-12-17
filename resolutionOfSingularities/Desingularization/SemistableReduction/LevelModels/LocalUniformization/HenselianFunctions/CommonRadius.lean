import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PositiveRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem coeffBounded_of_mem_localizationAtCenter_of_adjoin (A : FormalFlow L) {B'' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}
    (hB'' : IsAffineModel (normValuation Ω) L B'') (s : Finset Ω) (hs : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (s : Set Ω) = B'') {t : ℝ≥0}
    (ht : ∀ x ∈ s, ∀ hL : x ∈ L, CoeffBounded A t 1 ⟨x, hL⟩) : ∀ f : L, (f : Ω) ∈ localizationAtCenter (normValuation Ω) B'' → CoeffBounded A t 1 f := by
  have hsL : ∀ x ∈ B'', x ∈ L := fun x hx => IsAffineModel.le_restrictScalars hB'' hx
  have hk1 : ∀ c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), ‖algebraMap k Ω (c : k)‖₊ ≤ 1 := fun c => c.2
  have step2 : ∀ x ∈ B'', ∀ hL : x ∈ L, CoeffBounded A t 1 ⟨x, hL⟩ := by
    intro x hx
    rw [← hs] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact ht x hx
    | algebraMap c =>
      intro hL
      have : (⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω c, hL⟩ : L) = algebraMap k L (c : k) := rfl
      rw [this]; exact coeffBounded_algebraMap A t c (hk1 c)
    | add x y hx hy ihx ihy =>
      intro hL
      have hxL := hsL x (hs ▸ hx)
      have hyL := hsL y (hs ▸ hy)
      have : (⟨x + y, hL⟩ : L) = ⟨x, hxL⟩ + ⟨y, hyL⟩ := by ext; simp
      rw [this]; exact coeffBounded_add A (ihx hxL) (ihy hyL)
    | mul x y hx hy ihx ihy =>
      intro hL
      have hxL := hsL x (hs ▸ hx)
      have hyL := hsL y (hs ▸ hy)
      have : (⟨x * y, hL⟩ : L) = ⟨x, hxL⟩ * ⟨y, hyL⟩ := by ext; simp
      rw [this]; simpa using coeffBounded_mul A (ihx hxL) (ihy hyL)
  intro f hf
  obtain ⟨g, hg, h, hh, hh1, hfe⟩ := hf
  rw [normValuation_apply] at hh1
  have hgL := hsL g hg
  have hhL := hsL h hh
  have hinv := coeffBounded_inv A (step2 h hh hhL) (by simpa using hh1) (by simp)
  have : f = ⟨g, hgL⟩ * (⟨h, hhL⟩ : L)⁻¹ := by ext; simp [hfe, div_eq_mul_inv]
  rw [this]; simpa using coeffBounded_mul A (step2 g hg hgL) hinv

theorem exists_common_radius_gt_of_forall (s : Finset Ω) (P : ℝ≥0 → Ω → Prop) (mono : ∀ t t' x, t' ≤ t → P t x → P t' x)
    (a b : ℝ≥0) (hab : a < b) (h : ∀ x ∈ s, ∃ t, a < t ∧ P t x) : ∃ t, a < t ∧ ∀ x ∈ s, P t x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨b, hab, by simp⟩
  | insert c s hc ih =>
    obtain ⟨t₁, h1, h1''⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨t₂, h2, h2''⟩ := h c (Finset.mem_insert_self c s)
    refine ⟨min t₁ t₂, lt_min h1 h2, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mono _ _ _ (min_le_right _ _) h2''
    · exact mono _ _ _ (min_le_left _ _) (h1'' x hx)

theorem exists_coeffBounded_gt_radius_of_mem_axisRing (A : FormalFlow L) {n : L} (hn : (n : Ω) ∈ A.Sg) (hn0 : (n : Ω) ≠ 0) (hth1 : A.radius < 1)
    (hnt : ¬ A.IsTightAt A.radius) : ∃ t₁, A.radius < t₁ ∧ CoeffBounded A t₁ ‖(n : Ω)‖₊ n := by
  have hnpos : 0 < ‖(n : Ω)‖₊ := nnnorm_pos.mpr hn0
  have hstrict : ∀ e, 1 ≤ e → ‖A.coeff e n‖₊ * A.radius ^ e < ‖(n : Ω)‖₊ := by
    intro e he
    refine lt_of_le_of_ne (isContractiveOnDisc_radius A n e) fun heq => hnt ⟨n, e, he, hn0, heq⟩
  obtain ⟨th', h1, h2⟩ := exists_between hth1
  obtain ⟨E, hE⟩ := exists_pow_lt_of_lt_one hnpos h2
  have hev : ∀ᶠ x in nhds A.radius, x < th' ∧ ∀ e ∈ Finset.range E, ‖A.coeff e n‖₊ * x ^ e ≤ ‖(n : Ω)‖₊ := by
    refine (gt_mem_nhds h1).and ((Filter.eventually_all_finset _).mpr fun e _ => ?_)
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact Filter.Eventually.of_forall fun x => by simp [coeff_zero_eq_self]
    · have hc : ContinuousAt (fun x : ℝ≥0 => ‖A.coeff e n‖₊ * x ^ e) A.radius :=
        (continuous_const.mul (continuous_pow e)).continuousAt
      exact (hc.eventually (gt_mem_nhds (hstrict e he))).mono fun x hx => hx.le
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨th', h1⟩
  obtain ⟨t₁, ht1, ht2⟩ := exists_between hu
  have hmem := hsub ⟨ht1.le, ht2⟩
  refine ⟨t₁, ht1, fun e => ?_⟩
  by_cases heE : e < E
  · exact hmem.2 e (Finset.mem_range.mpr heE)
  · rw [not_lt] at heE
    have hco : ‖A.coeff e n‖₊ ≤ 1 := by simpa using coeffBounded_one_of_mem_axisRing A hn e
    calc ‖A.coeff e n‖₊ * t₁ ^ e ≤ 1 * th' ^ e := mul_le_mul' hco (pow_le_pow_left₀ zero_le hmem.1.le e)
      _ ≤ th' ^ E := by rw [one_mul]; exact pow_le_pow_of_le_one zero_le h2.le heE
      _ ≤ _ := hE.le

end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
