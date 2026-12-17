import Desingularization.SemistableReduction.OrthonormalFrames.TaylorSubstitution
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.RestrictedSeries

section
variable {σ τ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffsNormLeOne_one : CoeffsNormLeOne (1 : MvPowerSeries σ P) := by
  classical
  intro I
  rw [coeff_one]
  split_ifs <;> simp

lemma coeffsNormLeOne_mul {f g : MvPowerSeries σ P} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f * g) := by
  classical
  intro I
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro x _
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma coeffsNormLeOne_pow {f : MvPowerSeries σ P} (hf : CoeffsNormLeOne f) (e : ℕ) : CoeffsNormLeOne (f ^ e) := by
  induction e with
  | zero => simpa using coeffsNormLeOne_one
  | succ e ih => rw [pow_succ]; exact coeffsNormLeOne_mul ih hf

lemma coeffsNormLeOne_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ P) (h : ∀ i ∈ s, CoeffsNormLeOne (f i)) :
    CoeffsNormLeOne (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffsNormLeOne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffsNormLeOne_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_coeff_subst_le [Finite σ] {a : σ → MvPowerSeries τ P} (ha : ∀ s, CoeffsNormLeOne (a s))
    (ha0 : ∀ s, constantCoeff (a s) = 0) {f : MvPowerSeries σ P} {c : ℝ}
    (hf : ∀ I, ‖coeff I f‖ ≤ c) (J : τ →₀ ℕ) : ‖coeff J (subst a f)‖ ≤ c := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hc : 0 ≤ c := le_trans (norm_nonneg _) (hf 0)
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f J)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc
  intro d _
  rw [smul_eq_mul, norm_mul]
  have h1 : ‖coeff J (d.prod fun s e => a s ^ e)‖ ≤ 1 :=
    coeffsNormLeOne_prod _ _ (fun s _ => coeffsNormLeOne_pow (ha s) _) J
  calc ‖coeff d f‖ * ‖coeff J (d.prod fun s e => a s ^ e)‖ ≤ c * 1 :=
        mul_le_mul (hf d) h1 (norm_nonneg _) hc
    _ = c := mul_one c

lemma IsRestricted.add {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f + g) := by
  intro ε hε
  refine ((hf ε hε).union (hg ε hε)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq, map_add] at hI
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_contra h
  push Not at h
  have h2 := IsUltrametricDist.norm_add_le_max (coeff I f) (coeff I g)
  have h3 : max ‖coeff I f‖ ‖coeff I g‖ < ε := max_lt h.1 h.2
  linarith

lemma IsRestricted.neg {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (-f) := by
  intro ε hε
  simpa using hf ε hε

lemma isRestr_C (c : P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (C c : MvPowerSeries σ P) := by
  classical
  intro ε hε
  refine (Set.finite_singleton (0 : σ →₀ ℕ)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq, coeff_C] at hI
  split_ifs at hI with h
  · exact h
  · simp at hI; linarith

lemma IsRestricted.exists_norm_coeff_le {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : ∃ A : ℝ, 0 < A ∧ ∀ I, ‖coeff I f‖ ≤ A := by
  obtain hfin := hf 1 one_pos
  refine ⟨1 + ∑ I ∈ hfin.toFinset, ‖coeff I f‖, by positivity, fun I => ?_⟩
  by_cases hI : 1 ≤ ‖coeff I f‖
  · have hmem : I ∈ hfin.toFinset := by simpa using hI
    have h2 := Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hmem
    linarith
  · have h2 : 0 ≤ ∑ I ∈ hfin.toFinset, ‖coeff I f‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith

lemma IsRestricted.mul {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f * g) := by
  classical
  obtain ⟨A, hA, hfA⟩ := IsRestricted.exists_norm_coeff_le hf
  obtain ⟨B, hB, hgB⟩ := IsRestricted.exists_norm_coeff_le hg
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
  have h1 : ε ≤ ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by rw [← norm_mul]; linarith
  refine ⟨x, ⟨?_, ?_⟩, (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)⟩
  · simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hB]
    calc ε ≤ ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := h1
      _ ≤ ‖coeff x.1 f‖ * B := mul_le_mul_of_nonneg_left (hgB _) (norm_nonneg _)
  · simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hA]
    calc ε ≤ ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := h1
      _ ≤ A * ‖coeff x.2 g‖ := mul_le_mul_of_nonneg_right (hfA _) (norm_nonneg _)
      _ = ‖coeff x.2 g‖ * A := mul_comm _ _

lemma isRestr_of_uniform_approx {f : MvPowerSeries σ P}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Desingularization.NonarchimedeanAnalysis.IsRestricted g ∧ ∀ I, ‖coeff I f - coeff I g‖ < ε) : Desingularization.NonarchimedeanAnalysis.IsRestricted f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h ε hε
  refine (hg ε hε).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  have h1 := IsUltrametricDist.norm_add_le_max (coeff I f - coeff I g) (coeff I g)
  rw [sub_add_cancel] at h1
  by_contra hc
  push Not at hc
  have h2 := hfg I
  have h3 : max ‖coeff I f - coeff I g‖ ‖coeff I g‖ < ε := max_lt h2 hc
  linarith

end

end Desingularization.SemistableReduction.AffinoidFrames.RestrictedSeries
