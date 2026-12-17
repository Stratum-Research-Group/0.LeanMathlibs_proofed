import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.UniquePointWithCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {C : ValuationChart w K}
  {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (P Q : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F)

theorem valuation_le_of_relativelyClose {δ : ℝ≥0} (hδ : δ ≤ 1) {a : C.R} (ha : v (Q a - P a) ≤ δ * v (P a)) :
    v (Q a) ≤ v (P a) := by
  have e : Q a = P a + (Q a - P a) := by ring
  rw [e]
  refine (v.map_add _ _).trans (max_le le_rfl (ha.trans ?_))
  calc δ * v (P a) ≤ 1 * v (P a) := mul_le_mul' hδ le_rfl
    _ = v (P a) := one_mul _

theorem relativelyClose_mul {δ : ℝ≥0} (hδ : δ ≤ 1) {a b : C.R} (ha : v (Q a - P a) ≤ δ * v (P a))
    (hb : v (Q b - P b) ≤ δ * v (P b)) : v (Q (a * b) - P (a * b)) ≤ δ * v (P (a * b)) := by
  have e : Q (a * b) - P (a * b) = (Q a - P a) * Q b + P a * (Q b - P b) := by
    simp only [map_mul]; ring
  rw [e, map_mul P, map_mul v (P a)]
  refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · calc _ ≤ (δ * v (P a)) * v (P b) := mul_le_mul' ha (valuation_le_of_relativelyClose v P Q hδ hb)
      _ = _ := by ring
  · calc _ ≤ v (P a) * (δ * v (P b)) := mul_le_mul' le_rfl hb
      _ = _ := by ring

theorem relativelyClose_pow {δ : ℝ≥0} (hδ : δ ≤ 1) {a : C.R} (ha : v (Q a - P a) ≤ δ * v (P a)) (n : ℕ) :
    v (Q (a ^ n) - P (a ^ n)) ≤ δ * v (P (a ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact relativelyClose_mul v P Q hδ ih ha

theorem relativelyClose_prod {δ : ℝ≥0} (hδ : δ ≤ 1) {ι : Type} (s : Finset ι) (g : ι → C.R)
    (h : ∀ i ∈ s, v (Q (g i) - P (g i)) ≤ δ * v (P (g i))) :
    v (Q (∏ i ∈ s, g i) - P (∏ i ∈ s, g i)) ≤ δ * v (P (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact relativelyClose_mul v P Q hδ (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem relativelyClose_algebraMap {δ : ℝ≥0} (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) :
    v (Q (algebraMap _ C.R c) - P (algebraMap _ C.R c)) ≤ δ * v (P (algebraMap _ C.R c)) := by
  rw [AlgHom.commutes, AlgHom.commutes, sub_self, map_zero]; exact zero_le

theorem relativelyClose_of_mul {δ : ℝ≥0} (hδ : δ < 1) {f g : C.R} (hfg : v (Q (f * g) - P (f * g)) ≤ δ * v (P (f * g)))
    (hg : v (Q g - P g) ≤ δ * v (P g)) (hPg : P g ≠ 0) : v (Q f - P f) ≤ δ * v (P f) := by
  have hv : 0 < v (P g) := by rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact hPg
  have hlt : v (Q g - P g) < v (P g) := hg.trans_lt (by simpa using mul_lt_mul_of_pos_right hδ hv)
  have hQg : v (Q g) = v (P g) := by
    have e : Q g = P g + (Q g - P g) := by ring
    rw [e, v.map_add_eq_of_lt_left hlt]
  have e : (Q f - P f) * Q g = (Q (f * g) - P (f * g)) - P f * (Q g - P g) := by
    simp only [map_mul]; ring
  have h1 : v ((Q f - P f) * Q g) ≤ δ * v (P f) * v (P g) := by
    rw [e]
    refine (v.map_sub _ _).trans (max_le ?_ ?_)
    · refine hfg.trans_eq ?_
      rw [map_mul P f g, map_mul v (P f) (P g), mul_assoc]
    · rw [map_mul]
      calc _ ≤ v (P f) * (δ * v (P g)) := mul_le_mul_of_nonneg_left hg zero_le
        _ = _ := by ring
  rw [map_mul, hQg] at h1
  exact le_of_mul_le_mul_right h1 hv

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

theorem nearPointsLipschitz_of_chartHasStandardPresentation {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hS : ChartHasStandardPresentation k Ω w) (hM : MonomialProperties k Ω w) : NearPointsLipschitz k Ω w := by
  intro K C F _ _ v P Q δ hC hN hδ
  obtain ⟨hind, θ, G, h⟩ := hS K C
  have hP1 : ∀ f, v (P f) ≤ 1 := fun f => (hC f).1
  have hδ1 := hδ.le
  have hnu : ∀ i, C.logScale i ∈ C.R := fun i => by
    rcases i with i | i
    · exact (C.x_mem i).1
    · exact one_mem _
  have gx : ∀ i, v (Q (coordInChartRing C (Sum.inl i)) - P (coordInChartRing C (Sum.inl i))) ≤ δ * v (P (coordInChartRing C (Sum.inl i))) :=
    fun i => hN.2 (Sum.inl i) _ _ rfl rfl
  have hπF : algebraMap k F C.π ≠ 0 := fun h0 => C.pi_ne ((map_eq_zero _).1 h0)
  have hrP := map_boundaryProductInChartRing_mul_prod_coord (C := C) P
  have gX := relativelyClose_prod v P Q hδ1 Finset.univ (fun i => coordInChartRing C (Sum.inl i)) (fun i _ => gx i)
  have gc : v (Q (boundaryProductInChartRing C * ∏ i, coordInChartRing C (Sum.inl i)) - P (boundaryProductInChartRing C * ∏ i, coordInChartRing C (Sum.inl i))) ≤
      δ * v (P (boundaryProductInChartRing C * ∏ i, coordInChartRing C (Sum.inl i))) := by
    rw [boundaryProductInChartRing_mul_prod_coord C]; exact relativelyClose_algebraMap v P Q _
  have hPX : P (∏ i, coordInChartRing C (Sum.inl i)) ≠ 0 := by
    rw [map_prod]; intro h0; apply hπF; rw [← hrP, h0, mul_zero]
  have gx0 := relativelyClose_of_mul v P Q hδ gc gX hPX
  have hx0 : v (Q (boundaryProductInChartRing C) - P (boundaryProductInChartRing C)) ≤ δ := gx0.trans (mul_le_of_le_one_right zero_le (hP1 _))
  have ht : ∀ i, v (Q (coordInChartRing C i) - P (coordInChartRing C i)) ≤ δ := fun i =>
    (hN.2 i (coordInChartRing C i) ⟨C.logScale i, hnu i⟩ rfl rfl).trans (mul_le_of_le_one_right zero_le (hP1 _))
  have hlip := valuation_sub_le_of_generators v P Q h hP1 hN.1 δ ht hx0
  refine ⟨hlip, fun f hf => ?_⟩
  obtain ⟨γ, hγ, e, he, he1, a, hfa⟩ := hf
  obtain ⟨N, hN'⟩ : ∃ N : ℕ, w (algebraMap k Ω (C.π ^ N * γ)) ≤ 1 := by
    have hγ0 : 0 < w (algebraMap k Ω γ) :=
      pos_iff_ne_zero.2 (by rw [Ne, Valuation.zero_iff]; exact fun h0 => hγ ((map_eq_zero _).1 h0))
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hγ0) C.pi_lt
    refine ⟨N, ?_⟩
    rw [map_mul, map_pow, map_mul, map_pow]
    calc _ ≤ (w (algebraMap k Ω γ))⁻¹ * w (algebraMap k Ω γ) :=
          mul_le_mul_of_nonneg_right hN.le zero_le
      _ = 1 := inv_mul_cancel₀ hγ0.ne'
  let c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w := ⟨C.π ^ N * γ, (Valuation.mem_integer_iff _ _).2 hN'⟩
  let eR : C.R := ⟨e, he⟩
  let am : Fin C.r → ℕ := fun i => (-(a i)).toNat
  let ap : Fin C.r → ℕ := fun i => (a i).toNat
  have hx : ∀ i, C.x i ≠ 0 := fun i h0 => C.pi_ne ((map_eq_zero (algebraMap k Ω)).1
    (by rw [← C.prod_eq, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]))
  have hpow : ∀ i, C.x i ^ a i * C.x i ^ am i = C.x i ^ ap i := fun i => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx i)]
    congr 1
    simp only [am, ap]
    omega
  have heq : f * ((∏ i, coordInChartRing C (Sum.inl i) ^ am i) * (boundaryProductInChartRing C * ∏ i, coordInChartRing C (Sum.inl i)) ^ N) =
      algebraMap _ C.R c * eR * ∏ i, coordInChartRing C (Sum.inl i) ^ ap i := by
    rw [boundaryProductInChartRing_mul_prod_coord C]
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd,
      Subalgebra.coe_algebraMap]
    rw [hfa]
    change algebraMap k Ω γ * e * (∏ i, C.x i ^ a i) * ((∏ i, C.x i ^ am i) * algebraMap k Ω C.π ^ N) =
      algebraMap k Ω (C.π ^ N * γ) * e * ∏ i, C.x i ^ ap i
    rw [map_mul, map_pow, ← Finset.prod_congr rfl (fun i _ => hpow i), Finset.prod_mul_distrib]
    ring
  have gg := relativelyClose_mul v P Q hδ1
    (relativelyClose_prod v P Q hδ1 Finset.univ _ (fun i _ => relativelyClose_pow v P Q hδ1 (gx i) (am i)))
    (relativelyClose_pow v P Q hδ1 gc N)
  have ge : v (Q eR - P eR) ≤ δ * v (P eR) := by
    rw [valuation_apply_eq_one_of_valuation_eq_one v P hP1 eR he1, mul_one]; exact hlip eR
  have grhs := relativelyClose_mul v P Q hδ1 (relativelyClose_mul v P Q hδ1 (relativelyClose_algebraMap v P Q c) ge)
    (relativelyClose_prod v P Q hδ1 Finset.univ _ (fun i _ => relativelyClose_pow v P Q hδ1 (gx i) (ap i)))
  have hPg : P ((∏ i, coordInChartRing C (Sum.inl i) ^ am i) * (boundaryProductInChartRing C * ∏ i, coordInChartRing C (Sum.inl i)) ^ N) ≠ 0 := by
    simp only [map_mul, map_pow, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · intro h0; apply hπF; rw [← hrP, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
    · rw [hrP]; exact hπF
  rw [← heq] at grhs
  exact relativelyClose_of_mul v P Q hδ grhs gg hPg

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
