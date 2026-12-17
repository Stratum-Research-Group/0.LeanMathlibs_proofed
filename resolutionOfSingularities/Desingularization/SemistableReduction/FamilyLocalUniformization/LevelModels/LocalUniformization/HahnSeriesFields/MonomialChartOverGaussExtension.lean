import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.ExistenceOfMonomialRefinement
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics

universe u

namespace MonomialRefinement

theorem laurentMonomial_sum_elim {Ω : Type u} [Field Ω] {r c : ℕ} (x : Fin r → Ω) (T : Fin c → Ω)
    (γ : Fin r ⊕ Fin c → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) γ = (∏ j, x j ^ γ (Sum.inl j)) * ∏ l, T l ^ γ (Sum.inr l) := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

end MonomialRefinement

open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem existsMonomialChartOverGaussExtension : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y) := by
  classical
  intro Z hB hc hΩ hk hGauss A₂ hA₂ hC₂ Ψ
  have hg := hB.ground
  have hr : ∀ i, 0 < (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i ∧
      (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i < 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact ⟨Y.ru_pos, Y.ru_lt⟩
    · simp only [Fin.cons_succ]
      exact Z.r_mem j
  have hρ : (fun i => ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i‖₊) = (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) :=
    funext fun i => hGauss.1 i
  have hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z) (fun i => ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i‖₊) := by
    rw [hρ]
    exact hGauss
  have hT0 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ≠ 0 := fun i h => by
    have := hGauss.1 i
    rw [h, map_zero] at this
    exact (hr i).1.ne this
  have hT1 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) < 1 := fun i => by
    rw [hGauss.1 i]
    exact (hr i).2
  obtain ⟨γν, hγν, e, he, he1, aν, haν⟩ := (X.h₂ true).mono
  have hp : ∏ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z l ^ ((-(Pi.single (0 : Fin (Z.m + 1)) (1 : ℤ)) : Fin (Z.m + 1) → ℤ) l : ℤ)
      = (Y.u)⁻¹ := by
    rw [Fin.prod_univ_succ]
    simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars, Pi.single_apply, Fin.succ_ne_zero]
  have hν : ((X.ν₂ : K) : Ω) / Y.u = e * (algebraMap k Ω γν *
      Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim X.C₂.x (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z)) (Sum.elim aν (-(Pi.single (0 : Fin (Z.m + 1)) (1 : ℤ))))) := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_sum_elim]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hp, haν, div_eq_mul_inv]
    ring
  obtain ⟨C, Z₁, hx, hZ₁, hR, hAff, hDen, hle, hMono, hSees⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_chart_isMonomialRefinement hg X.C₂ A₂ hA₂ hC₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z)
    hT0 hT1 hG _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.adjoinParams_variables Z).symm
    (insert (γν, Sum.elim aν (-(Pi.single (0 : Fin (Z.m + 1)) (1 : ℤ))))
      (Ψ.image fun q => ((1 : k), Sum.elim q.1 q.2)))
  refine ⟨C, _, ⟨hAff, hR, hDen, fun i => ?_, fun i => ?_, ?_, hle⟩, fun i => ?_,
    ⟨Z₁, fun z hz => ?_, hR⟩, fun q hq => ?_⟩
  · have := hMono 1 (Pi.single (Sum.inl i) 1) (one_mem _) (map_one _)
    rwa [one_mul, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_single] at this
  · have := hMono 1 (Pi.single (Sum.inr i) 1) (one_mem _) (map_one _)
    rwa [one_mul, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_single] at this
  · have h1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.normValuation_secondScale_div_distinguishedVar_le_one Y
    rw [hν] at h1 ⊢
    exact (hSees _ (Finset.mem_insert_self _ _) hγν e he he1).2.1 h1
  · obtain ⟨γ, c, hγ, hc⟩ := hx i
    exact ⟨γ, 1, fun j => c (Sum.inl j), fun l => c (Sum.inr l), hγ, one_mem _, norm_one,
      by rw [hc, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_sum_elim, mul_one, mul_assoc]⟩
  · obtain ⟨h1, γ, c, hγ, hc⟩ := hZ₁ z hz
    exact ⟨Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint.normValuation_eq_one_iff.1 h1, γ, fun j => c (Sum.inl j), fun l => c (Sum.inr l), hγ,
      by rw [hc, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_sum_elim, mul_assoc]⟩
  · have := hSees ((1 : k), Sum.elim q.1 q.2)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)) one_ne_zero 1 (one_mem _)
      (map_one _)
    rw [one_mul, map_one, one_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_sum_elim] at this
    simpa only [Sum.elim_inl, Sum.elim_inr] using this

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
