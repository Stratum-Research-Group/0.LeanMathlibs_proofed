import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientsInLastVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ValuationResidueField
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (x : Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω x = ‖x‖₊ := rfl

theorem norm_eq_one_of_normValuation_eq_one {x : Ω} (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω x = 1) : ‖x‖ = 1 := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.normValuation_apply] at h
  have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h
  simpa only [coe_nnnorm, NNReal.coe_one] using this

theorem normValuation_eq_one_of_norm_eq_one {x : Ω} (h : ‖x‖ = 1) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω x = 1 := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.normValuation_apply]
  exact NNReal.eq (by simpa only [coe_nnnorm, NNReal.coe_one] using h)

theorem norm_eq_one_of_residuesAlgebraicIndependent {m : ℕ} {F : Fin m → Ω} (hF : Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F) (l : Fin m) : ‖F l‖ = 1 := by
  classical
  have h1 : ∀ d : Fin m →₀ ℕ,
      ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω)) (coeff d (X l : MvPolynomial (Fin m) k)) ≤ 1 := by
    intro d
    rw [coeff_X']
    split_ifs <;> simp
  have h2 : ∃ d : Fin m →₀ ℕ,
      ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω)) (coeff d (X l : MvPolynomial (Fin m) k)) = 1 :=
    ⟨Finsupp.single l 1, by rw [coeff_X]; simp⟩
  have h3 := hF (X l) h1 h2
  rw [aeval_X] at h3
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_eq_one_of_normValuation_eq_one h3

theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_prod_sub_prod_lt_one {ι : Type*} (s : Finset ι) (A B : ι → Ω) (hA : ∀ i ∈ s, ‖A i‖ ≤ 1)
    (hB : ∀ i ∈ s, ‖B i‖ ≤ 1)
    (h : ∀ i ∈ s, ‖A i - B i‖ < 1) : ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : A a * ∏ i ∈ s, A i - B a * ∏ i ∈ s, B i =
        (A a - B a) * ∏ i ∈ s, A i + B a * (∏ i ∈ s, A i - ∏ i ∈ s, B i) := by ring
    have hPA : ‖∏ i ∈ s, A i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
        (fun i hi => hA i (Finset.mem_insert_of_mem hi))
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
        (h a (Finset.mem_insert_self _ _)) hPA
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (hB a (Finset.mem_insert_self _ _)) (norm_nonneg _)
        (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
          (fun i hi => hB i (Finset.mem_insert_of_mem hi))
          (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_pow_sub_pow_lt_one {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ < 1 := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_prod_sub_prod_lt_one (Finset.range n) (fun _ => x) (fun _ => y) (fun _ _ => hx) (fun _ _ => hy)
    (fun _ _ => h)
  simpa only [Finset.prod_const, Finset.card_range] using this

theorem norm_aeval_sub_aeval_lt_one {m : ℕ} {F W : Fin m → Ω}
    (hF : ∀ l, ‖F l‖ ≤ 1) (hW : ∀ l, ‖W l‖ ≤ 1) (hn : ∀ l, ‖W l - F l‖ < 1)
    (P : MvPolynomial (Fin m) k)
    (hP : ∀ d, ‖algebraMap k Ω (coeff d P)‖ ≤ 1) : ‖aeval W P - aeval F P‖ < 1 := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_sum_lt_one _ _ fun d _ => ?_
  rw [← mul_sub, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_right (hP d) (norm_nonneg _)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_prod_sub_prod_lt_one _ _ _ (fun i _ => ?_) (fun i _ => ?_)
      (fun i _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_pow_sub_pow_lt_one (hW i) (hF i) (hn i) _))
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hW i)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hF i)

theorem residuesAlgebraicIndependent_of_near {m : ℕ} {F W : Fin m → Ω}
    (hF : Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F) (hn : ∀ l, ‖W l - F l‖ < 1) : Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) W := by
  have hF1 : ∀ l, ‖F l‖ ≤ 1 := fun l => (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_eq_one_of_residuesAlgebraicIndependent hF l).le
  have hW1 : ∀ l, ‖W l‖ ≤ 1 := fun l => by
    have e : W l = (W l - F l) + F l := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hn l).le (hF1 l))
  intro P hP hP'
  have h1 : ‖aeval F P‖ = 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_eq_one_of_normValuation_eq_one (hF P hP hP')
  have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_aeval_sub_aeval_lt_one hF1 hW1 hn P (fun d => by
    have : ‖algebraMap k Ω (coeff d P)‖₊ ≤ 1 := hP d
    exact_mod_cast this)
  have e : aeval W P = (aeval W P - aeval F P) + aeval F P := by ring
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.normValuation_eq_one_of_norm_eq_one
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact h2.ne), h1]
  exact max_eq_right h2.le

theorem card_le_residueTrdeg_of_near (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω)))
    (hA : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.AbhyankarInequality k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (E F : IntermediateField k Ω) (hF : Algebra.EssFiniteType k F)
    (hnear : ∀ x ∈ E, ‖x‖ ≤ 1 → ∃ y ∈ F, ‖x - y‖ < 1) :
    ∀ m ∈ {m | ∃ W : Fin m → E, Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) E) W},
      m ≤ Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F) := by
  rintro m ⟨W, hW⟩
  have hW' := (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.residuesAlgebraicIndependent_restrictValuation_iff W).1 hW
  choose y hyF hy using fun l => hnear (W l : Ω) (W l).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_eq_one_of_residuesAlgebraicIndependent hW' l).le
  have hR : Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) y :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.residuesAlgebraicIndependent_of_near hW' (fun l => by rw [norm_sub_rev]; exact hy l)
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_residueTrdeg (Or.inr hg) hA hF hyF hR

theorem residueTrdeg_le_of_near (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω)))
    (hA : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.AbhyankarInequality k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (E F : IntermediateField k Ω) (hF : Algebra.EssFiniteType k F)
    (hnear : ∀ x ∈ E, ‖x‖ ≤ 1 → ∃ y ∈ F, ‖x - y‖ < 1) :
    Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) E) ≤ Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F) :=
  csSup_le' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.card_le_residueTrdeg_of_near hg hA E F hF hnear)

theorem le_residueTrdeg_of_residuesAlgebraicIndependent_mem (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω)))
    (hA : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.AbhyankarInequality k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (E F : IntermediateField k Ω) (hF : Algebra.EssFiniteType k F)
    (hnear : ∀ x ∈ E, ‖x‖ ≤ 1 → ∃ y ∈ F, ‖x - y‖ < 1) {m : ℕ} {W : Fin m → Ω}
    (hWE : ∀ i, W i ∈ E)
    (hW : Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) W) : m ≤ Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) E) :=
  le_csSup ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.card_le_residueTrdeg_of_near hg hA E F hF hnear⟩
    ⟨fun i => ⟨W i, hWE i⟩, (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.residuesAlgebraicIndependent_restrictValuation_iff _).2 hW⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
