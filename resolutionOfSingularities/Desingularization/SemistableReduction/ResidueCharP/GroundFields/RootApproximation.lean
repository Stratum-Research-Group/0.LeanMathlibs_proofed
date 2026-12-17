import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.GroundFields.IntegralCoefficients
noncomputable section
open scoped NNReal
open Polynomial
namespace Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : Valuation L ℝ≥0}

theorem exists_near_valuation_aeval_eq_zpow [IsAlgClosed L] (r : ℝ≥0) (hP : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v (algebraMap K L c) = r ^ n)
    {x : L} (hx : v x ≤ 1) (halg : IsAlgebraic K x) :
    ∃ a : L, v (x - a) < 1 ∧ ∀ g : K[X], aeval a g ≠ 0 → ∃ n : ℤ, v (aeval a g) = r ^ n := by
  classical
  have hex : ∃ d : ℕ, ∃ h : K[X], h.Monic ∧ HasIntegralCoeffs v h ∧ v (aeval x h) < 1 ∧ h.natDegree = d := by
    obtain ⟨g, hg0, hgx⟩ := halg
    obtain ⟨c, g₀, hc, e, hi, hu, -⟩ := exists_eq_C_mul_hasIntegralCoeffs (v := v) hg0
    have h0 : aeval x g₀ = 0 := by
      rw [e, map_mul, aeval_C] at hgx
      rcases mul_eq_zero.mp hgx with h | h
      · exact absurd h (by simpa using hc)
      · exact h
    obtain ⟨h, m1, m2, -, m4⟩ := exists_monic_hasIntegralCoeffs_aeval_lt_one hx _ g₀ le_rfl hi hu (by rw [h0]; simp)
    exact ⟨_, h, m1, m2, m4, rfl⟩
  obtain ⟨f, fm, fi, fx, fd⟩ := Nat.find_spec hex
  have hmin : ∀ h : K[X], h.Monic → HasIntegralCoeffs v h → v (aeval x h) < 1 → f.natDegree ≤ h.natDegree := by
    intro h m1 m2 m3
    rw [fd]
    exact Nat.find_min' hex ⟨h, m1, m2, m3, rfl⟩
  obtain ⟨a, ha, hxa⟩ := exists_root_valuation_sub_lt_one (v := v) (x := x) _ (f.map (algebraMap K L)) rfl (fm.map _)
    (by rw [eval_map_algebraMap]; exact fx)
  have hfa : aeval a f = 0 := by
    rw [IsRoot.def, eval_map_algebraMap] at ha
    exact ha
  have hva : v a ≤ 1 := by
    have e : a = x - (x - a) := by ring
    rw [e]
    exact (Valuation.map_sub v _ _).trans (max_le hx hxa.le)
  have hf1 : f ≠ 1 := by
    intro h
    rw [h] at fx
    simp at fx
  refine ⟨a, hxa, ?_⟩
  intro g hg
  have hg' : aeval a (g %ₘ f) = aeval a g := aeval_modByMonic_eq_self_of_root hfa
  have hne : g %ₘ f ≠ 0 := by
    intro h
    rw [h] at hg'
    exact hg (by rw [← hg']; simp)
  have hdeg : (g %ₘ f).natDegree < f.natDegree := natDegree_modByMonic_lt g fm hf1
  obtain ⟨c, g₀, hc, e, hi, hu, hd⟩ := exists_eq_C_mul_hasIntegralCoeffs (v := v) hne
  have h1 : v (aeval a g₀) = 1 := by
    refine le_antisymm (valuation_aeval_le_one_of_hasIntegralCoeffs hi hva) (not_lt.mp ?_)
    intro hlt
    have hxlt : v (aeval x g₀) < 1 := by
      have e2 : aeval x g₀ = (aeval x g₀ - aeval a g₀) + aeval a g₀ := by ring
      rw [e2]
      exact Valuation.map_add_lt v (lt_of_le_of_lt (valuation_aeval_sub_le hi hx hva) hxa) hlt
    obtain ⟨h, m1, m2, m3, m4⟩ := exists_monic_hasIntegralCoeffs_aeval_lt_one hx _ g₀ le_rfl hi hu hxlt
    have := hmin h m1 m2 m4
    omega
  obtain ⟨n, hn⟩ := hP c hc
  refine ⟨n, ?_⟩
  rw [← hg', e, map_mul, aeval_C, map_mul, h1, mul_one, hn]

end Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
