import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.LiftingConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltNorm_le_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x ≤ 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  have h1 : x ∈ Ideal.span ({WittVector.teichmuller p (1 : O), ξ} : Set (WittVector p O)) := by
    rw [map_one]
    have : (1 : WittVector p O) ∈ Ideal.span ({1, ξ} : Set (WittVector p O)) :=
      Ideal.subset_span (Set.mem_insert _ _)
    rw [(Ideal.eq_top_iff_one _).2 this]; exact Submodule.mem_top
  calc sInf ((fun c => Vp.v c) '' {c : O | x ∈ Ideal.span
        ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))}) ≤ Vp.v 1 :=
        csInf_le (OrderBot.bddBelow _) ⟨1, h1, rfl⟩
    _ = 1 := map_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltNorm_congr_span (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x := by
  have hs : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span {WittVector.teichmuller p c, ξ'} := by
    intro c; rw [Ideal.span_insert, Ideal.span_insert, h]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  simp only [hs]

section
variable (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
include hC hξ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul (x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (x * y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ y := by
  obtain ⟨-, -, hmul, -, -, hιn, -⟩ := hC ξ hξ
  rw [← hιn, ← hιn, ← hιn, map_mul, hmul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_add_le (x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (x + y) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ y) := by
  obtain ⟨-, -, -, hadd, -, hιn, -⟩ := hC ξ hξ
  rw [← hιn, ← hιn, ← hιn, map_add]; exact hadd _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ 0 = 0 := by
  obtain ⟨-, -, -, -, h0, hιn, -⟩ := hC ξ hξ
  rw [← hιn, map_zero]; exact (h0 0).2 rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x ≤ 1 := by
  obtain ⟨hq, -⟩ := hC ξ hξ
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltNorm_le_one Vp ξ a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_one : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ 1 = 1 := by
  obtain ⟨-, hD, -, -, h0, hιn, -⟩ := hC ξ hξ
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul Vp ξ hC hξ 1 1
  rw [mul_one] at hm
  have hne : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ 1 ≠ 0 := by
    rw [← hιn, Ne, h0, map_one]; exact one_ne_zero
  exact mul_left_cancel₀ hne (hm.symm.trans (mul_one _).symm)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) where
  carrier := {x | _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x < 1}
  zero_mem' := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ 0 < 1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_zero Vp ξ hC hξ]; exact zero_lt_one
  add_mem' {x y} hx hy := lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_add_le Vp ξ hC hξ x y) (max_lt hx hy)
  smul_mem' c x hx := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (c * x) < 1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul Vp ξ hC hξ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ c)) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal Vp ξ hC hξ ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x < 1 := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal_isPrime : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal Vp ξ hC hξ).IsPrime := by
  refine ⟨?_, fun {x y} hxy => ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_one Vp ξ hC hξ]; exact lt_irrefl _
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul Vp ξ hC hξ] at hxy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff]
    by_contra h
    push Not at h
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x = 1 := le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ x) h.1
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ y = 1 := le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ y) h.2
    rw [h1, h2, one_mul] at hxy; exact lt_irrefl _ hxy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.sSup_untiltRingNorm_span (G : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) (hG : G.Nonempty) :
    sSup ((fun x => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x : ℝ)) '' G) =
      sSup ((fun x => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x : ℝ)) '' (Ideal.span G : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ))) := by
  have hb : ∀ H : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ), BddAbove ((fun x => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x : ℝ)) '' H) := fun H =>
    ⟨1, by rintro _ ⟨x, -, rfl⟩; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ x⟩
  apply le_antisymm
  · exact csSup_le_csSup (hb _) (hG.image _) (Set.image_mono Ideal.subset_span)
  · obtain ⟨g, hg⟩ := hG
    have h0 : (0 : ℝ) ≤ sSup ((fun x => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x : ℝ)) '' G) :=
      le_trans (NNReal.coe_nonneg _) (le_csSup (hb G) ⟨g, hg, rfl⟩)
    refine csSup_le ⟨_, 0, (Ideal.span G).zero_mem, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem x hx => exact le_csSup (hb G) ⟨x, hx, rfl⟩
    | zero => simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_zero Vp ξ hC hξ, NNReal.coe_zero]; exact h0
    | add x y _ _ hx hy =>
      refine le_trans ?_ (max_le hx hy)
      exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_add_le Vp ξ hC hξ x y
    | smul a x _ hx =>
      refine le_trans ?_ hx
      show (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (a * x) : ℝ) ≤ _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul Vp ξ hC hξ]
      exact_mod_cast mul_le_of_le_one_left (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ a)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
