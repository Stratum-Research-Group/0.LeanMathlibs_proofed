import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IdentityFlowTranslate
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]

theorem exists_norm_eq_one_norm_sub_eq_one [IsAlgClosed Ω] (S : Finset Ω) (hS : ∀ s ∈ S, ‖s‖ ≤ 1) :
    ∃ c : Ω, ‖c‖ = 1 ∧ ∀ s ∈ S, ‖c - s‖ = 1 := by
  classical
  let T : Finset Ω := insert 0 S
  have hT : ∀ s ∈ T, ‖s‖ ≤ 1 := fun s hs => by
    rcases Finset.mem_insert.1 hs with rfl | h
    · simp
    · exact hS s h
  have hmon : (∏ s ∈ T, (Polynomial.X - Polynomial.C s)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C s)
  have hdeg : (∏ s ∈ T, (Polynomial.X - Polynomial.C s) : Polynomial Ω).natDegree = T.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C s)]; simp
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
  have hd : (∏ s ∈ T, (Polynomial.X - Polynomial.C s) - Polynomial.C (1 : Ω)).degree ≠ 0 := by
    rw [Polynomial.degree_sub_C (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast hpos),
      Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast hpos.ne'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root _ hd
  have hprod : ∏ s ∈ T, ‖c - s‖ = 1 := by
    have : ∏ s ∈ T, (c - s) = 1 := by
      have h := hc.eq_zero
      simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C] at h
      exact sub_eq_zero.1 h
    rw [← norm_prod, this, norm_one]
  have hc1 : ‖c‖ ≤ 1 := by
    by_contra h
    push Not at h
    have hall : ∀ s ∈ T, ‖c - s‖ = ‖c‖ := fun s hs => by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_neg]; exact (lt_of_le_of_lt (hT s hs) h).ne'), norm_neg]
      exact max_eq_left ((hT s hs).trans h.le)
    rw [Finset.prod_congr rfl hall, Finset.prod_const] at hprod
    exact absurd hprod (one_lt_pow₀ h hpos.ne').ne'
  have hle : ∀ s ∈ T, ‖c - s‖ ≤ 1 := fun s hs => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc1 (by rw [norm_neg]; exact hT s hs))
  have heq : ∀ s ∈ T, ‖c - s‖ = 1 := fun s hs => by
    by_contra hne
    have hlt : ‖c - s‖ < 1 := lt_of_le_of_ne (hle s hs) hne
    rw [← Finset.mul_prod_erase T _ hs] at hprod
    have h2 : ∏ x ∈ T.erase s, ‖c - x‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun x hx => hle x (Finset.mem_of_mem_erase hx))
    have : ‖c - s‖ * ∏ x ∈ T.erase s, ‖c - x‖ < 1 :=
      mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hlt h2
    exact absurd hprod this.ne
  exact ⟨c, by simpa using heq 0 (Finset.mem_insert_self _ _), fun s hs => heq s (Finset.mem_insert_of_mem hs)⟩

variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

theorem existsScaledCoeffNormOne_of_exists_finset [IsAlgClosed Ω] (hU : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.UniformlyCloseOfGroundClose k Ω (normValuation Ω)) (κ : Subfield Ω) (hG : C.IsCenterOfFiniteType κ)
    (hκ : ∀ y ∈ κ, y ∈ A.Sg) (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hz1 : ‖(z : Ω)‖ < 1) (A₀ : Subalgebra k Ω) (hA₀ : (A₀ : Set Ω) ⊆ A.Sg) (hDen : C.HasMonomialDenominators A₀)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R)
    (hα : ScaledCoeffsMemCenterRing A C (z : Ω))
    (hS : ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') :
    ExistsScaledCoeffNormOne A C (z : Ω) := by
  by_contra hβ
  obtain ⟨S, hS1, hSb⟩ := hS
  obtain ⟨c, hc, hcS⟩ := exists_norm_eq_one_norm_sub_eq_one S hS1
  have hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω)) := fun f =>
    tendsToZero_pow_mul_coeff A (z : Ω) C hα hβ hSg A₀ hA₀ hDen hz1 (toFieldElem C f) f.2
  exact hSb C.R.val (isInUnitBall_val C) c hc hcS
    ⟨translateIdentityAlgHom A C z hα hnull hc.le, isInUnitBall_translateIdentityAlgHom A C z hα hnull hc hβ hU κ hG hκ hSg hz1, isFlowTranslate_translateIdentityAlgHom A C z hα hnull hc.le Z hZ hSg⟩

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
