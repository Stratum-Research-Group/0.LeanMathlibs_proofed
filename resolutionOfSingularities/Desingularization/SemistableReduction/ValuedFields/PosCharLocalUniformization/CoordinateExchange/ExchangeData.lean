import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.DerivativeAtZero
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_exchange_data {l : IntermediateField k Ω} (S : MonomialChart w l) (d : S.Index → Derivation k l Ω) (hDual : S.IsDual d)
    (i : S.Index) :
    ∃ (μ e : Ω) (hx0l : S.x0 ∈ l), μ ≠ 0 ∧ w μ ≤ 1 ∧ S.valuation i ≠ 0 ∧ w (S.valuation i) ≤ 1 ∧ S.valuation i ∈ S.R ∧
      d i ⟨S.x0, hx0l⟩ = -(e * μ) ∧
      (∀ y0 y2 : Ω, Sum.elim (fun _ => y0 ≠ 0) (fun _ => True) i →
        (y2 = centerCoordinateAt S i y0 ↔ y2 = Sum.elim (fun i0 => S.x i0 * S.x0 / y0) (fun _ => S.x0) i)) ∧
      centerCoordinateAt S i (S.parameter i) = S.x0 ∧
      Sum.elim (fun _ => S.valuation i = S.parameter i ∧ μ = S.x0 ∧ e = 1) (fun _ => S.valuation i = 1 ∧ μ = 1 ∧ e = 0) i := by
  classical
  have hx0R : S.x0 ∈ S.R := S.x0_mem.1
  have hx0l : S.x0 ∈ l := change_mem_fractionField S hx0R
  have hxl : ∀ j, S.x j ∈ l := fun j => change_mem_fractionField S (change_uniformizer_mem S (Sum.inl j))
  have hxne : ∀ j, S.x j ≠ 0 := fun j => S.valIndep.1 j
  have hπ0 : algebraMap k Ω S.π ≠ 0 := (map_ne_zero (algebraMap k Ω)).2 S.pi_ne
  have hx00 : S.x0 ≠ 0 := fun h => hπ0 (by rw [← S.prod_eq, h, zero_mul])
  have hdx := derivative_at_zero S d hDual i hx0l hxl
  rcases i with i0 | i0
  · have hp : (∏ j ∈ Finset.univ.erase i0, S.x j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => hxne j
    have hc : algebraMap k Ω S.π = S.x i0 * S.x0 * ∏ j ∈ Finset.univ.erase i0, S.x j := by
      rw [← S.prod_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]; ring
    refine ⟨S.x0, 1, hx0l, hx00, valuation_change_le_one S hx0R, hxne i0, valuation_change_le_one S (change_uniformizer_mem S (Sum.inl i0)),
      change_uniformizer_mem S (Sum.inl i0), by rw [hdx]; simp, fun y0 y2 hy => ?_, ?_, ⟨rfl, rfl, rfl⟩⟩
    · simp only [Sum.elim_inl] at hy ⊢
      have key : centerCoordinateAt S (Sum.inl i0) y0 = S.x i0 * S.x0 / y0 := by
        show algebraMap k Ω S.π / (y0 * ∏ j ∈ Finset.univ.erase i0, S.x j) = _
        rw [hc, div_eq_div_iff (mul_ne_zero hy hp) hy]; ring
      rw [key]
    · show algebraMap k Ω S.π / (S.x i0 * ∏ j ∈ Finset.univ.erase i0, S.x j) = S.x0
      rw [hc, div_eq_iff (mul_ne_zero (hxne i0) hp)]; ring
  · refine ⟨1, 0, hx0l, one_ne_zero, by simp, one_ne_zero, by simp [MonomialChart.valuation],
      by simpa [MonomialChart.valuation] using S.R.one_mem,
      by rw [hdx]; simp, fun y0 y2 _ => Iff.rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
