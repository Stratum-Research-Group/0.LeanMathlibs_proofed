import Desingularization.LogResolution.HahnFieldEmbeddings.MonomialChartExtensionExists
import Desingularization.LogResolution.StableChartRefinement.RefinedSecondChart
import Desingularization.LogResolution.StableChartRefinement.SecondScaleGaussVariable
open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics

universe u

namespace MonomialChartExtension

theorem laurentMonomial_sumElim_eq_prod_mul_prod {Ω : Type u} [Field Ω] {r c : ℕ} (x : Fin r → Ω) (T : Fin c → Ω)
    (γ : Fin r ⊕ Fin c → ℤ) :
    laurentMonomial (Sum.elim x T) γ = (∏ j, x j ^ γ (Sum.inl j)) * ∏ l, T l ^ γ (Sum.inr l) := by
  simp only [laurentMonomial, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

end MonomialChartExtension

open Desingularization.LogResolution.AdditiveWords.MonomialChartExtension

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem existsRefinedSecondChart : ExistsRefinedSecondChart (X := X) (Y := Y) := by
  classical
  intro Z hB hc hΩ hk hGauss A₂ hA₂ hC₂ Ψ
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc0 => by
    ext; simpa using hB.triv c hc0
  have htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => by
    by_cases hc0 : c = 0
    · simp [hc0]
    · exact (hB.triv c hc0).le
  have hr : ∀ i, 0 < (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i ∧
      (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i < 1 := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; exact ⟨Y.ru_pos, Y.ru_lt⟩
    · simp only [Fin.cons_succ]; exact Z.r_mem j
  have hρ : (fun i => ‖allGaussVars Z i‖₊) = (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) :=
    funext fun i => hGauss.1 i
  have hG : IsGaussTuple (normValuation Ω) K.val (allGaussVars Z) (fun i => ‖allGaussVars Z i‖₊) := by rw [hρ]; exact hGauss
  have hT0 : ∀ i, allGaussVars Z i ≠ 0 := fun i h => by
    have := hGauss.1 i
    rw [h, map_zero] at this
    exact (hr i).1.ne this
  have hT1 : ∀ i, normValuation Ω (allGaussVars Z i) < 1 := fun i => by rw [hGauss.1 i]; exact (hr i).2
  obtain ⟨e, he, he1, aν, haν⟩ := (X.h₂ true).mono
  have hp : ∏ l, allGaussVars Z l ^ ((-(Pi.single (0 : Fin (Z.m + 1)) (1 : ℤ)) : Fin (Z.m + 1) → ℤ) l : ℤ) = (Y.u)⁻¹ := by
    rw [Fin.prod_univ_succ]
    simp [ChartDynamics.allGaussVars, Pi.single_apply, Fin.succ_ne_zero]
  have hν : ((X.ν₂ : K) : Ω) / Y.u =
      e * laurentMonomial (Sum.elim X.C₂.x (allGaussVars Z)) (Sum.elim aν (-(Pi.single (0 : Fin (Z.m + 1)) (1 : ℤ)))) := by
    rw [laurentMonomial_sumElim_eq_prod_mul_prod]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hp, haν, div_eq_mul_inv, mul_assoc]
  obtain ⟨C, Z₁, hx, hZ₁, hR, hAff, hDen, hle, hMono, hSees⟩ := exists_isMonomialChartExtension hw htriv X.C₂ A₂ hA₂ hC₂ (allGaussVars Z)
    hT0 hT1 hG _ (Specialization.adjoinTuple_variables Z).symm
    (insert (Sum.elim aν (-(Pi.single (0 : Fin (Z.m + 1)) (1 : ℤ)))) (Ψ.image fun q => Sum.elim q.1 q.2))
  refine ⟨C, _, ⟨hAff, hR, hDen, fun i => ?_, fun i => ?_, ?_, hle⟩, fun i => ?_, ⟨Z₁, fun z hz => ?_, hR⟩,
    fun q hq => ?_⟩
  · have := hMono 1 (Pi.single (Sum.inl i) 1) (one_mem _) (map_one _)
    rwa [one_mul, laurentMonomial_single] at this
  · have := hMono 1 (Pi.single (Sum.inr i) 1) (one_mem _) (map_one _)
    rwa [one_mul, laurentMonomial_single] at this
  · have h1 := Specialization.normValuation_secondScale_div_gaussVariable_le_one Y
    rw [hν] at h1 ⊢
    exact (hSees _ (Finset.mem_insert_self _ _) e he he1).2.1 h1
  · obtain ⟨γ, hγ⟩ := hx i
    exact ⟨1, fun j => γ (Sum.inl j), fun l => γ (Sum.inr l), one_mem _, norm_one,
      by rw [hγ, laurentMonomial_sumElim_eq_prod_mul_prod, one_mul]⟩
  · obtain ⟨h1, γ, hγ⟩ := hZ₁ z hz
    exact ⟨by have := congrArg NNReal.toReal h1; simpa [GaussTupleEvaluation.normValuation_apply] using this,
      fun j => γ (Sum.inl j), fun l => γ (Sum.inr l), by rw [hγ, laurentMonomial_sumElim_eq_prod_mul_prod]⟩
  · have := hSees (Sum.elim q.1 q.2)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)) 1 (one_mem _) (map_one _)
    rw [one_mul, laurentMonomial_sumElim_eq_prod_mul_prod] at this
    simpa only [Sum.elim_inl, Sum.elim_inr] using this

end Desingularization.LogResolution.AdditiveWords
