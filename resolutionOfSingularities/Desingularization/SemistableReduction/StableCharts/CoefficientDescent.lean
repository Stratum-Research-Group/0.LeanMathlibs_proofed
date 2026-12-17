import Desingularization.SemistableReduction.StableCharts.HenselianMonicRelation
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] {I : Ideal A}

theorem isHenselianFunction_pow {f : (A →+* F) → F} (hf : Desingularization.HenselianFunctions.IsHenselianFunction I f) (n : ℕ) : Desingularization.HenselianFunctions.IsHenselianFunction I (fun π => f π ^ n) := by
  induction n with
  | zero => exact ⟨1, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply 1) fun π _ => by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hf
    exact ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul ha hb) fun π _ => by simp only [pow_succ]⟩

theorem isHenselianFunction_sum {ι : Type} (s : Finset ι) (g : ι → (A →+* F) → F) (hg : ∀ j, Desingularization.HenselianFunctions.IsHenselianFunction I (g j)) :
    Desingularization.HenselianFunctions.IsHenselianFunction I (fun π => ∑ j ∈ s, g j π) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply 0) fun π _ => by simp⟩
  | insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := hg a
    exact ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add hy hx) fun π _ => by rw [Finset.sum_insert ha]⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

theorem exists_coeff_descent_of_nnnorm_le_pow {M N : ℕ} (c : Fin N → (MvPolynomial (Fin M) v.integer →+* F) → F)
    (hc : ∀ j, Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer M) (c j)) (P₀ : K →ₐ[k] F) (hP₀ : IsPointOverValuation v P₀) (z₀ : Fin M → F)
    (hz₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) z₀) (θb : ℝ≥0) (hK2 : ∀ j : Fin N, ‖c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀)‖₊ ≤ θb ^ (N - j))
    (ϖ : K) (hϖ1 : v ϖ ≤ 1) (hθϖ : θb < v ϖ) (hr : ∃ r : K, r ≠ 0 ∧ v r < 1) :
    ∃ ρb : ℝ≥0, ρb < 1 ∧ ∀ ν'' : K, ρb < v ν'' → v ν'' ≤ 1 → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
      ∀ (R : Subring K), R ≤ v.integer → (↑S : Set K) ⊆ R →
        ∃ f' : Fin N → (MvPolynomial (Fin M) R →+* F) → F, (∀ j, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M) (f' j) 0) ∧
          ∀ (j : Fin N) (P : K →ₐ[k] F) (z : Fin M → F), IsPointOverValuation v P → (∀ i, ‖z i‖ ≤ 1) →
            c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) = P (ϖ ^ (N - j)) * f' j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun i => P ν'' * z i) := by
  classical
  have hD := fun j : Fin N => exists_isHenselianFunctionWithResidue_descent (c j) (hc j) P₀ hP₀ z₀ hz₀ _ (ϖ ^ (N - j))
    (by rw [map_pow]; exact pow_le_one₀ zero_le hϖ1) (hK2 j)
    (by rw [map_pow]; exact pow_lt_pow_left₀ hθϖ zero_le (by omega)) hr
  choose ρj hρj hSj using hD
  refine ⟨Finset.univ.sup ρj, (Finset.sup_lt_iff (by simp)).2 fun j _ => hρj j, fun ν'' hν hν1 => ?_⟩
  have hS' := fun j : Fin N => hSj j ν'' (lt_of_le_of_lt (Finset.le_sup (f := ρj) (Finset.mem_univ j)) hν) hν1
  choose S hS1 hS2 using hS'
  refine ⟨Finset.univ.biUnion S, fun r hr' => ?_, fun R hR hSR => ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hr'
    exact hS1 j r hj
  have hf := fun j : Fin N => hS2 j R hR fun r hr' => hSR (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hr'⟩)
  choose f' hf'0 hf'e using hf
  exact ⟨f', hf'0, fun j P z hP hz => hf'e j P z hP hz⟩

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
