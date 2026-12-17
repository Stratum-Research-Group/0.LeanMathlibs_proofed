import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ScaledExponent
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u

namespace BlowupCharts.ScaledExponents
theorem exists_pow_mul_le_one_of_lt_one {a : ℝ≥0} (ha : a < 1) (y : ℝ≥0) : ∃ M : ℕ, ∀ M' ≥ M, a ^ M' * y ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, fun _ _ => by simp⟩
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 hy)) ha
  refine ⟨M, fun M' h => ?_⟩
  have h1 : a ^ M' ≤ y⁻¹ := (pow_le_pow_of_le_one zero_le' ha.le h).trans hM.le
  calc a ^ M' * y ≤ y⁻¹ * y := mul_le_mul_left h1 y
    _ = 1 := inv_mul_cancel₀ hy

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

theorem mul_mem_polytopeMonoid (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) : ∀ q ∈ polytopeMonoid L t, ∀ q' ∈ polytopeMonoid L t,
    (q.1 * q'.1, q.2 + q'.2) ∈ polytopeMonoid L t := by
  intro q hq q' hq' s
  have e : (((q.1 * q'.1 : L.E) : g.Eb)) * ((∏ i, t s i ^ (q.2 + q'.2) i : g.Ebˣ) : g.Eb) =
      ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) * ((q'.1 : g.Eb) * ((∏ i, t s i ^ q'.2 i : g.Ebˣ) : g.Eb)) := by
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]; push_cast; ring
  show g.vE _ ≤ 1
  rw [e, map_mul]
  exact mul_le_one' (hq s) (hq' s)

theorem mk_zero_mem_polytopeMonoid (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (c : L.E) (hc : L.valuation c ≤ 1) :
    (c, (0 : Fin r → ℤ)) ∈ polytopeMonoid L t := by
  intro s
  have hc' : g.vE (c : g.Eb) ≤ 1 := hc
  show g.vE _ ≤ 1
  simpa using hc'

theorem exists_pow_uniformizer_mul_mem_polytopeMonoid (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (q : L.E × (Fin r → ℤ)) :
    ∃ n : ℕ, (L.subfieldUniformizer ^ n * q.1, q.2) ∈ polytopeMonoid L t := by
  choose M hM using fun s : Fin m => exists_pow_mul_le_one_of_lt_one L.lt (g.vE ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)))
  refine ⟨Finset.univ.sup M, fun s => ?_⟩
  have e : (((L.subfieldUniformizer ^ Finset.univ.sup M * q.1 : L.E) : g.Eb)) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb) =
      L.ϖ ^ Finset.univ.sup M * ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) := by
    push_cast; rw [mul_assoc]; rfl
  show g.vE _ ≤ 1
  rw [e, map_mul, map_pow]
  exact hM s _ (Finset.le_sup (Finset.mem_univ s))

theorem exists_valuation_pow_uniformizer_mul_le_one (L : DiscreteSubfieldOver g B) (x : L.E) : ∃ M : ℕ, L.valuation (L.subfieldUniformizer ^ M * x) ≤ 1 := by
  obtain ⟨M, hM⟩ := exists_pow_mul_le_one_of_lt_one L.lt (L.valuation x)
  refine ⟨M, ?_⟩
  rw [map_mul, map_pow]
  exact hM M le_rfl
end BlowupCharts.ScaledExponents

end Desingularization.SemistableReduction.LevelIdeals
