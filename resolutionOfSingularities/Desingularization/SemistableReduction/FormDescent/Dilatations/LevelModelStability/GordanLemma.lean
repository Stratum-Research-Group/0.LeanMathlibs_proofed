import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GordanLemma
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LiftOfPolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsAndRadicals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogSmoothChart
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
universe u

namespace DilatationCharts.Mult
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.ScaledExponents
end DilatationCharts.Mult
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.ScaledExponents Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.ScaledExponents in
theorem polytopeMonoidFG {kk : Type u} [Field kk] (g : RankOneBase kk) : PolytopeMonoidFG g := by
  intro L₀ r m t hm
  classical
  set ϖ := DiscretelyValuedBaseSubfield.ϖ₀ g.vE with hϖdef
  have hϖ0 : g.vE ϖ ≠ 0 := (Valuation.ne_zero_iff g.vE).mpr (DiscretelyValuedBaseSubfield.ne (vk := g.vE))
  have hϖ1 : g.vE ϖ < 1 := DiscretelyValuedBaseSubfield.lt (vk := g.vE)
  obtain ⟨N, hN, p, hp⟩ := exists_common_pow_valuation_eq_uniformizer_zpow (vk := g.vE)
    (fun x : Option (Fin m × Fin r) => x.elim (Units.mk0 L₀.ϖ L₀.ne) (fun y => t y.1 y.2))
  have hp0 : g.vE L₀.ϖ ^ N = g.vE ϖ ^ p none := hp none
  have hps : ∀ s i, g.vE (t s i : g.Eb) ^ N = g.vE ϖ ^ p (some (s, i)) :=
    fun s i => hp (some (s, i))
  have hV : ∀ s (n : ℤ) a, g.vE (L₀.ϖ ^ n * ((unitMonomial t s a : g.Ebˣ) : g.Eb)) ^ N =
      g.vE ϖ ^ (p none * n + ∑ i, p (some (s, i)) * a i) := by
    intro s n a
    have e1 : ((unitMonomial t s a : g.Ebˣ) : g.Eb) = ∏ i, ((t s i : g.Ebˣ) : g.Eb) ^ a i := by
      simp only [unitMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    rw [map_mul, mul_pow, zpow_add₀ hϖ0]
    congr 1
    · rw [map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hp0,
        ← zpow_mul]
    · rw [e1, map_prod, ← Finset.prod_pow, zpow_sum_of_ne_zero _ hϖ0]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hps s i,
        ← zpow_mul]
  have hcone : ∀ s (n : ℤ) a, g.vE (L₀.ϖ ^ n * ((unitMonomial t s a : g.Ebˣ) : g.Eb)) ≤ 1 ↔
      0 ≤ p none * n + ∑ i, p (some (s, i)) * a i := by
    intro s n a
    rw [← pow_le_one_iff_of_nonneg zero_le' hN.ne', hV,
      zpow_le_one_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr hϖ0) hϖ1]
  obtain ⟨G, hGc, hGa⟩ := gordan_cone_lattice_points_fg (r := r + 1)
    (fun s : Fin m => (Fin.cons (p none) (fun i => p (some (s, i))) : Fin (r + 1) → ℤ))
  have hw : ∀ (s : Fin m) (a : Fin (r + 1) → ℤ),
      ∑ i, (Fin.cons (p none) (fun i => p (some (s, i))) : Fin (r + 1) → ℤ) i * a i =
      p none * a 0 + ∑ i : Fin r, p (some (s, i)) * a i.succ := by
    intro s a
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hpi0 : L₀.subfieldUniformizer ≠ 0 := fun h => L₀.ne (congrArg Subtype.val h)
  have hcoe : ∀ n : ℤ, ((L₀.subfieldUniformizer ^ n : L₀.E) : g.Eb) = L₀.ϖ ^ n := fun n => by push_cast; rfl
  let f : (Fin (r + 1) → ℤ) → L₀.E × (Fin r → ℤ) := fun a => (L₀.subfieldUniformizer ^ a 0, fun i => a i.succ)
  have hvpi0 : 0 < L₀.valuation L₀.subfieldUniformizer := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hpi0)
  have hvpi1 : L₀.valuation L₀.subfieldUniformizer < 1 := L₀.lt
  have hinj : Function.Injective f := by
    intro a a' h
    have h1 : L₀.subfieldUniformizer ^ a 0 = L₀.subfieldUniformizer ^ a' 0 := (Prod.ext_iff.1 h).1
    have h2 : (fun i : Fin r => a i.succ) = fun i => a' i.succ := (Prod.ext_iff.1 h).2
    have h3 : a 0 = a' 0 := by
      have := congrArg L₀.valuation h1
      rw [map_zpow₀, map_zpow₀] at this
      exact zpow_right_injective₀ hvpi0 hvpi1.ne this
    funext i
    exact Fin.cases h3 (fun j => congrFun h2 j) i
  refine ⟨G.image f, fun x hx => ?_, fun q hq => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨fun s => ?_, zpow_ne_zero _ hpi0⟩
    have h := hGc a ha s
    rw [hw] at h
    have := (hcone s (a 0) (fun i => a i.succ)).2 h
    rw [← hcoe] at this
    exact this
  · obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, (∀ s, g.vE (L₀.ϖ ^ n * ((unitMonomial t s q.2 : g.Ebˣ) : g.Eb)) ≤ 1) ∧
        L₀.valuation (q.1 * (L₀.subfieldUniformizer ^ n)⁻¹) ≤ 1 := by
      by_cases h0 : q.1 = 0
      · obtain ⟨n, hn⟩ := exists_pow_uniformizer_mul_mem_polytopeMonoid L₀ t ((1 : L₀.E), q.2)
        refine ⟨n, fun s => ?_, by rw [h0]; simp⟩
        have := hn s
        simp only [mul_one] at this
        rw [← hcoe, zpow_natCast]
        exact this
      · obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow L₀ q.1 h0
        refine ⟨n, fun s => ?_, ?_⟩
        · have h1 : g.vE (L₀.ϖ ^ n) = g.vE (q.1 : g.Eb) := by
            have : L₀.valuation (L₀.subfieldUniformizer ^ n) = L₀.valuation q.1 := by rw [map_zpow₀, hn]
            rw [← hcoe]
            exact this
          rw [map_mul, h1, ← map_mul]
          exact hq s
        · rw [map_mul, map_inv₀, map_zpow₀, hn, mul_inv_cancel₀ (zpow_ne_zero _ hvpi0.ne')]
    obtain ⟨nn, hnn⟩ := hGa (Fin.cons n q.2) fun s => by
      rw [hw]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact (hcone s n q.2).1 (hn1 s)
    have hleft : ∀ a, Function.invFun f (f a) = a := Function.leftInverse_invFun hinj
    refine ⟨fun x => nn (Function.invFun f x), q.1 * (L₀.subfieldUniformizer ^ n)⁻¹, hn2, ?_, ?_⟩
    · rw [Finset.prod_image (fun a _ a' _ h => hinj h)]
      have e1 : ∏ a ∈ G, (f a).1 ^ nn (Function.invFun f (f a)) = L₀.subfieldUniformizer ^ n := by
        have e2 : ∀ a ∈ G, (f a).1 ^ nn (Function.invFun f (f a)) =
            L₀.subfieldUniformizer ^ ((nn a : ℤ) * a 0) := fun a _ => by
          rw [hleft]
          show (L₀.subfieldUniformizer ^ a 0) ^ nn a = _
          rw [← zpow_natCast, ← zpow_mul, mul_comm]
        rw [Finset.prod_congr rfl e2, Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.ScaledExponents.prod_zpow_eq_zpow_sum _ hpi0]
        congr 1
        have := congrFun hnn 0
        simp only [Finset.sum_apply, Pi.smul_apply, Fin.cons_zero, nsmul_eq_mul] at this
        exact this
      rw [e1, inv_mul_cancel_right₀ (zpow_ne_zero _ hpi0)]
    · rw [Finset.sum_image (fun a _ a' _ h => hinj h)]
      funext i
      have := congrFun hnn i.succ
      simp only [Finset.sum_apply, Pi.smul_apply, Fin.cons_succ] at this
      simp only [Finset.sum_apply, Pi.smul_apply, hleft]
      exact this.symm

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
