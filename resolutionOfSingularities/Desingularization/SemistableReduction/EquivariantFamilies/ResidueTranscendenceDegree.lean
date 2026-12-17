import Desingularization.SemistableReduction.EquivariantFamilies.LastVariablesPolynomial
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
open IntermediateField MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear

open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem norm_eq_one_of_normValuation_eq_one {x : Ω} (h : normValuation Ω x = 1) : ‖x‖ = 1 := by
  rw [normValuation_apply] at h
  have h' := congrArg (fun z : ℝ≥0 => (z : ℝ)) h
  simpa only [coe_nnnorm, NNReal.coe_one] using h'

theorem normValuation_eq_one_of_norm_eq_one {x : Ω} (h : ‖x‖ = 1) : normValuation Ω x = 1 := by
  rw [normValuation_apply]
  exact NNReal.eq (by simpa only [coe_nnnorm, NNReal.coe_one] using h)

theorem norm_eq_one_of_algebraicIndependentResidues {m : ℕ} {F : Fin m → Ω} (hF : Desingularization.AlgebraicIndependentResidues k (normValuation Ω) F) (l : Fin m) :
    ‖F l‖ = 1 := by
  have h := hF (X l) (X_ne_zero l)
  rw [aeval_X] at h
  exact norm_eq_one_of_normValuation_eq_one h

theorem norm_aeval_sub_aeval_lt_one (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {m : ℕ} {F W : Fin m → Ω}
    (hF : ∀ l, ‖F l‖ ≤ 1) (hW : ∀ l, ‖W l‖ ≤ 1) (hn : ∀ l, ‖W l - F l‖ < 1)
    (P : MvPolynomial (Fin m) k) :
    ‖aeval W P - aeval F P‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hp hq)
  | mul_X p i hp =>
    have e : aeval W (p * X i) - aeval F (p * X i) =
        (aeval W p - aeval F p) * W i + aeval F p * (W i - F i) := by
      simp only [map_mul, aeval_X]
      ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hp (hW i)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right
        (MonomialRefinement.norm_aeval_le_one htriv hF p) (norm_nonneg _) (hn i)

theorem algebraicIndependentResidues_of_near (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {m : ℕ} {F W : Fin m → Ω}
    (hF : Desingularization.AlgebraicIndependentResidues k (normValuation Ω) F) (hn : ∀ l, ‖W l - F l‖ < 1) : Desingularization.AlgebraicIndependentResidues k (normValuation Ω) W := by
  have hF1 : ∀ l, ‖F l‖ ≤ 1 := fun l => (norm_eq_one_of_algebraicIndependentResidues hF l).le
  have hW1 : ∀ l, ‖W l‖ ≤ 1 := fun l => by
    have e : W l = (W l - F l) + F l := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hn l).le (hF1 l))
  intro P hP
  have h1 : ‖aeval F P‖ = 1 := norm_eq_one_of_normValuation_eq_one (hF P hP)
  have h2 := norm_aeval_sub_aeval_lt_one htriv hF1 hW1 hn P
  have e : aeval W P = (aeval W P - aeval F P) + aeval F P := by ring
  apply normValuation_eq_one_of_norm_eq_one
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact h2.ne), h1]
  exact max_eq_right h2.le

theorem le_residueTrdeg_of_near_of_mem (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω (normValuation Ω))
    (E F : IntermediateField k Ω) (hF : Algebra.EssFiniteType k F)
    (hnear : ∀ x ∈ E, ‖x‖ ≤ 1 → ∃ y ∈ F, ‖x - y‖ < 1) :
    ∀ m ∈ {m | ∃ W : Fin m → E, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict (normValuation Ω) E) W},
      m ≤ Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) F) := by
  rintro m ⟨W, hW⟩
  have hW' := (resIndep_restr W).1 hW
  choose y hyF hy using fun l => hnear (W l : Ω) (W l).2 (norm_eq_one_of_algebraicIndependentResidues hW' l).le
  have hR : Desingularization.AlgebraicIndependentResidues k (normValuation Ω) y :=
    algebraicIndependentResidues_of_near htriv hW' (fun l => by rw [norm_sub_rev]; exact hy l)
  exact le_resTrdeg_of_resIndep hw hA hF hyF hR

theorem residueTrdeg_le_of_near (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω (normValuation Ω))
    (E F : IntermediateField k Ω) (hF : Algebra.EssFiniteType k F)
    (hnear : ∀ x ∈ E, ‖x‖ ≤ 1 → ∃ y ∈ F, ‖x - y‖ < 1) :
    Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) E) ≤ Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) F) :=
  csSup_le' (le_residueTrdeg_of_near_of_mem htriv hw hA E F hF hnear)

theorem le_residueTrdeg_of_algebraicIndependentResidues (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω (normValuation Ω))
    (E F : IntermediateField k Ω) (hF : Algebra.EssFiniteType k F)
    (hnear : ∀ x ∈ E, ‖x‖ ≤ 1 → ∃ y ∈ F, ‖x - y‖ < 1) {m : ℕ} {W : Fin m → Ω}
    (hWE : ∀ i, W i ∈ E)
    (hW : Desingularization.AlgebraicIndependentResidues k (normValuation Ω) W) : m ≤ Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) E) :=
  le_csSup ⟨_, le_residueTrdeg_of_near_of_mem htriv hw hA E F hF hnear⟩
    ⟨fun i => ⟨W i, hWE i⟩, (resIndep_restr _).2 hW⟩

end Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear
