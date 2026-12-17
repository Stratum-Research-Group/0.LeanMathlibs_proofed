import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.StandardFormConditions
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace GaloisDescent

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem coeff_prod_le (r : ℝ≥0) (s : Multiset Ω) (hs : ∀ d ∈ s, r ≤ w d) :
    ∀ i, w ((s.map fun d => X - C d).prod.coeff i) * r ^ i ≤
      w ((s.map fun d => X - C d).prod.coeff 0) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    rcases i with _ | i
    · simp
    · simp [coeff_one]
  | cons d s ih =>
    have hd : r ≤ w d := hs d (Multiset.mem_cons_self d s)
    have ih' := ih (fun e he => hs e (Multiset.mem_cons_of_mem he))
    set g := (s.map fun d => X - C d).prod with hg
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [← hg]
    have h0 : ((X - C d) * g).coeff 0 = -d * g.coeff 0 := by
      rw [mul_coeff_zero]; simp
    intro i
    rw [h0, w.map_mul, w.map_neg]
    rcases i with _ | i
    · rw [h0, w.map_mul, w.map_neg]; simp
    · rw [coeff_X_sub_C_mul]
      have h1 : w (g.coeff i) * r ^ (i + 1) ≤ w d * w (g.coeff 0) := by
        calc w (g.coeff i) * r ^ (i + 1) = (w (g.coeff i) * r ^ i) * r := by ring
          _ ≤ w (g.coeff 0) * w d := by gcongr; exact ih' i
          _ = _ := by ring
      have h2 : w (d * g.coeff (i + 1)) * r ^ (i + 1) ≤ w d * w (g.coeff 0) := by
        rw [w.map_mul, mul_assoc]; gcongr; exact ih' (i + 1)
      calc w (g.coeff i - d * g.coeff (i + 1)) * r ^ (i + 1)
          ≤ max (w (g.coeff i)) (w (d * g.coeff (i + 1))) * r ^ (i + 1) := by
            gcongr; exact w.map_sub _ _
        _ ≤ w d * w (g.coeff 0) := by
            rcases le_total (w (g.coeff i)) (w (d * g.coeff (i + 1))) with h | h
            · rw [max_eq_right h]; exact h2
            · rw [max_eq_left h]; exact h1

end GaloisDescent
end Desingularization.SemistableReduction.RegularModels.ChartExpansion

namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace GaloisDescent
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem taylor_eq_prod [IsAlgClosed Ω] (f : Polynomial Ω) (a : Ω) :
    taylor a f = C f.leadingCoeff * ((f.roots.map fun b => b - a).map fun d => X - C d).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := f))]
  rw [taylor_apply, mul_comp, C_comp, Multiset.map_map, multiset_prod_comp, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro b _
  simp [Function.comp, sub_comp, map_sub]
  ring

end GaloisDescent

variable {Ω : Type u} [Field Ω]

open Desingularization.SemistableReduction.RegularModels.ChartExpansion.GaloisDescent in
theorem exists_far_root_of_roots [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (f : Polynomial Ω) (a : Ω) (ρ : ℝ≥0)
    (ha : f.eval a = 0) (hd : (derivative f).eval a ≠ 0)
    (hfar : ∀ b ∈ f.roots, b ≠ a → ρ ≤ w (b - a)) : FarFromRoots w f a ρ := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  have ham : a ∈ f.roots := (mem_roots hf0).2 ha
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ham
  set G := ((s.map fun b => b - a).map fun d => X - C d).prod with hG
  have hT : taylor a f = X * (C f.leadingCoeff * G) := by
    rw [taylor_eq_prod, hs]; simp only [Multiset.map_cons, Multiset.prod_cons, sub_self, map_zero,
      sub_zero]; ring
  have hco : ∀ i, (hasseDeriv (i + 1) f).eval a = f.leadingCoeff * G.coeff i := by
    intro i; rw [← taylor_coeff, hT, coeff_X_mul, coeff_C_mul]
  have hder : (derivative f).eval a = f.leadingCoeff * G.coeff 0 := by
    rw [← hco 0, hasseDeriv_one]
  have hsfar : ∀ d ∈ s.map (fun b => b - a), ρ ≤ w d := by
    intro d hd'
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hd'
    by_cases hba : b = a
    · exfalso; apply hd; rw [hder]
      have : G.coeff 0 = 0 := by
        rw [hG, coeff_zero_eq_eval_zero, eval_multiset_prod]
        apply Multiset.prod_eq_zero
        rw [Multiset.map_map, Multiset.map_map]
        exact Multiset.mem_map.2 ⟨b, hb, by simp [hba]⟩
      rw [this, mul_zero]
    · exact hfar b (hs ▸ Multiset.mem_cons_of_mem hb) hba
  refine ⟨ha, hd, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [hco j, hder, w.map_mul, w.map_mul, Nat.add_sub_cancel, mul_assoc]
  gcongr
  exact coeff_prod_le w ρ _ hsfar j

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
