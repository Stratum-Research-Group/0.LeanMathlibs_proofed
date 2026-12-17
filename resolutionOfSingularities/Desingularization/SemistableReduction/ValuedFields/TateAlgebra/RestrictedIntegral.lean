import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TaylorFactorization
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints

section
variable {σ τ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_one : IntegralityCondition (1 : MvPowerSeries σ P) := by
  classical
  intro I
  rw [coeff_one]
  split_ifs <;> simp

lemma isIntegral_mul {f g : MvPowerSeries σ P} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f * g) := by
  classical
  intro I
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
  intro x _
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma isIntegral_pow {f : MvPowerSeries σ P} (hf : IntegralityCondition f) (e : ℕ) : IntegralityCondition (f ^ e) := by
  induction e with
  | zero => simpa using isIntegral_one
  | succ n ih =>
    rw [pow_succ]
    exact isIntegral_mul ih hf

lemma isIntegral_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ P) (h : ∀ i ∈ s, IntegralityCondition (f i)) :
    IntegralityCondition (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegral_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine isIntegral_mul (h a (Finset.mem_insert_self a s)) ?_
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

lemma coeff_subst_le [Finite σ] {a : σ → MvPowerSeries τ P} (ha : ∀ s, IntegralityCondition (a s))
    (ha0 : ∀ s, constantCoeff (a s) = 0) {f : MvPowerSeries σ P} {c : ℝ}
    (hf : ∀ I, ‖coeff I f‖ ≤ c) (J : τ →₀ ℕ) : ‖coeff J (subst a f)‖ ≤ c := by
  have hs : HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  have hc : 0 ≤ c := le_trans (norm_nonneg _) (hf 0)
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f J)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc ?_
  intro d _
  rw [smul_eq_mul, norm_mul]
  have h1 : ‖coeff J (d.prod fun s e => a s ^ e)‖ ≤ 1 :=
    isIntegral_prod _ _ (fun s _ => isIntegral_pow (ha s) _) J
  have h2 : ‖coeff d f‖ * ‖coeff J (d.prod fun s e => a s ^ e)‖ ≤ c * 1 :=
    mul_le_mul (hf d) h1 (norm_nonneg _) hc
  simpa using h2

lemma IsRestricted.add {f g : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f + g) := by
  intro ε hε
  refine ((hf ε hε).union (hg ε hε)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq, map_add] at hI
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_contra h
  push Not at h
  have h1 := IsUltrametricDist.norm_add_le_max (coeff I f) (coeff I g)
  have h2 : max ‖coeff I f‖ ‖coeff I g‖ < ε := max_lt h.1 h.2
  linarith

lemma IsRestricted.neg {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (-f) := by
  intro ε hε
  simpa using hf ε hε

lemma isRestricted_C (c : P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (C c : MvPowerSeries σ P) := by
  classical
  intro ε hε
  refine (Set.finite_singleton (0 : σ →₀ ℕ)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq, coeff_C] at hI
  split_ifs at hI with h
  · exact h
  · simp at hI
    linarith

lemma IsRestricted.bounded {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : ∃ A : ℝ, 0 < A ∧ ∀ I, ‖coeff I f‖ ≤ A := by
  obtain hfin := hf 1 one_pos
  have hnn : 0 ≤ ∑ I ∈ hfin.toFinset, ‖coeff I f‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + ∑ I ∈ hfin.toFinset, ‖coeff I f‖, by linarith, fun I => ?_⟩
  by_cases hI : 1 ≤ ‖coeff I f‖
  · have hmem : I ∈ hfin.toFinset := by simpa using hI
    have := Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hmem
    linarith
  · linarith

lemma IsRestricted.mul {f g : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f * g) := by
  classical
  obtain ⟨A, hA, hfA⟩ := IsRestricted.bounded hf
  obtain ⟨B, hB, hgB⟩ := IsRestricted.bounded hg
  intro ε hε
  refine (((hf (ε / B) (by positivity)).prod (hg (ε / A) (by positivity))).image
    (fun x => x.1 + x.2)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  rw [coeff_mul] at hI
  have hne : (Finset.HasAntidiagonal.antidiagonal I).Nonempty :=
    ⟨(0, I), Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add I)⟩
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun x : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff x.1 f * coeff x.2 g)
  have h1 : ε ≤ ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
    rw [← norm_mul]
    linarith
  refine ⟨x, ⟨?_, ?_⟩, Finset.HasAntidiagonal.mem_antidiagonal.mp hx⟩
  · simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hB]
    have := mul_le_mul_of_nonneg_left (hgB x.2) (norm_nonneg (coeff x.1 f))
    linarith
  · simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hA]
    have := mul_le_mul_of_nonneg_right (hfA x.1) (norm_nonneg (coeff x.2 g))
    nlinarith

lemma isRestricted_of_approximation {f : MvPowerSeries σ P}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g ∧ ∀ I, ‖coeff I f - coeff I g‖ < ε) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h ε hε
  refine (hg ε hε).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  have h1 := IsUltrametricDist.norm_add_le_max (coeff I f - coeff I g) (coeff I g)
  rw [sub_add_cancel] at h1
  by_contra hc
  push Not at hc
  have h2 : max ‖coeff I f - coeff I g‖ ‖coeff I g‖ < ε := max_lt (hfg I) hc
  linarith

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints
