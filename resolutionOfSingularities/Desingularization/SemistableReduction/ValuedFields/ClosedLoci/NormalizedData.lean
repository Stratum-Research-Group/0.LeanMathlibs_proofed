import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Hull
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullEndomorphisms

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma isBounded_of_restrict {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : IsBounded f := by
  classical
  obtain hfin := hf 1 one_pos
  refine ⟨1 + ∑ J ∈ hfin.toFinset, ‖coeff J f‖, fun I => ?_⟩
  by_cases hI : I ∈ hfin.toFinset
  · have := Finset.single_le_sum (f := fun J => ‖coeff J f‖) (fun _ _ => norm_nonneg _) hI
    linarith
  · have h1 : ‖coeff I f‖ < 1 := by
      by_contra h; exact hI (hfin.mem_toFinset.2 (not_lt.1 h))
    have := Finset.sum_nonneg (s := hfin.toFinset) (fun J _ => norm_nonneg (coeff J f))
    linarith

lemma restrict_add {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f + g) := fun ε hε => by
  refine ((hf ε hε).union (hg ε hε)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_add] at hI
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
  exact absurd ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h.1 h.2)) (not_lt.2 hI)

lemma restrict_neg {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (-f) := fun ε hε => by
  simpa using hf ε hε

lemma restrict_sub {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f - g) := by rw [sub_eq_add_neg]; exact restrict_add hf (restrict_neg hg)

lemma restrict_C (a : P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (C a : MvPowerSeries (Fin m) P) := fun ε hε => by
  classical
  refine (Set.finite_singleton (0 : Fin m →₀ ℕ)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_C] at hI
  split_ifs at hI with h
  · exact h
  · simp at hI; linarith

lemma restrict_coe (G : MvPolynomial (Fin m) P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (G : MvPowerSeries (Fin m) P) := fun ε hε => by
  refine G.support.finite_toSet.subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, MvPolynomial.coeff_coe] at hI
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h; rw [h, norm_zero] at hI; linarith

lemma exists_large_term {ι : Type*} (s : Finset ι) (t : ι → P) {ε : ℝ} (hε : 0 < ε)
    (h : ε ≤ ‖∑ i ∈ s, t i‖) : ∃ i ∈ s, ε ≤ ‖t i‖ := by
  by_contra hc
  push Not at hc
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp at h; linarith
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs t
  exact absurd (hle.trans_lt (hc i hi)) (not_lt.2 h)

lemma restrict_mul {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f * g) := fun ε hε => by
  classical
  have bf := isBounded_of_restrict hf
  have bg := isBounded_of_restrict hg
  set A := supNorm f
  set B := supNorm g
  have hA : 0 ≤ A := supNorm_nonneg f
  have hB : 0 ≤ B := supNorm_nonneg g
  refine ((hf (ε / (B + 1)) (by positivity)).image2 (· + ·) (hg (ε / (A + 1)) (by positivity))).subset
    fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_mul] at hI
  obtain ⟨⟨a, b⟩, hab, hle⟩ := exists_large_term _ _ hε hI
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [norm_mul] at hle
  have h1 : ‖coeff a f‖ ≤ A := norm_coeff_le_supNorm bf a
  have h2 : ‖coeff b g‖ ≤ B := norm_coeff_le_supNorm bg b
  refine ⟨a, ?_, b, ?_, hab⟩
  · show ε / (B + 1) ≤ ‖coeff a f‖
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (coeff a f), norm_nonneg (coeff b g)]
  · show ε / (A + 1) ≤ ‖coeff b g‖
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (coeff a f), norm_nonneg (coeff b g)]

structure NormalizedData (hv : Fin m → MvPowerSeries (Fin m) P) : Prop where
  int : ∀ l, IntegralityCondition (hv l)
  zero : ∀ l, constantCoeff (hv l) = 0

section
variable {hv : Fin m → MvPowerSeries (Fin m) P}

lemma NormalizedData.isStandard (h : NormalizedData hv) : HasSubst hv := hasSubst_of_constantCoeff_zero h.zero

lemma NormalizedData.isAdmissible (h : NormalizedData hv) : IsAdmissible 0 hv := fun l => ⟨fun I => h.int l I, by rw [h.zero l, norm_zero]⟩

lemma NormalizedData.subst_eq (h : NormalizedData hv) (f : MvPowerSeries (Fin m) P) : subst hv f = GlobalFrames.comparison hv f :=
  (comp_eq_subst h.zero f).symm

lemma NormalizedData.isBounded_subst (h : NormalizedData hv) {f : MvPowerSeries (Fin m) P} (hf : IsBounded f) :
    IsBounded (subst hv f) := by
  rw [h.subst_eq]; exact hasBoundedCoeffs_comp h.isAdmissible le_rfl zero_le_one hf

lemma NormalizedData.supNorm_subst_le (h : NormalizedData hv) {f : MvPowerSeries (Fin m) P} (hf : IsBounded f) :
    supNorm (subst hv f) ≤ supNorm f := by
  rw [h.subst_eq]; exact supNorm_comp_le h.isAdmissible le_rfl zero_le_one hf

lemma gaussNorm_polynomial (h : NormalizedData hv) (hc : cellwiseInduction hv) (G : MvPolynomial (Fin m) P) (I : Fin m →₀ ℕ) :
    ‖G.coeff I‖ ≤ supNorm (subst hv (G : MvPowerSeries (Fin m) P)) := by
  obtain ⟨J, hJ⟩ := hc.2 G I
  have hb := h.isBounded_subst (isBounded_of_restrict (restrict_coe G))
  rw [subst_coe] at hb ⊢
  exact hJ.trans (norm_coeff_le_supNorm hb J)

noncomputable def traceTensor (T : Finset (Fin m →₀ ℕ)) (f : MvPowerSeries (Fin m) P) :
    MvPolynomial (Fin m) P :=
  ∑ J ∈ T, MvPolynomial.monomial J (coeff J f)

lemma coeff_trunc (T : Finset (Fin m →₀ ℕ)) (f : MvPowerSeries (Fin m) P) (I : Fin m →₀ ℕ) :
    (traceTensor T f).coeff I = if I ∈ T then coeff I f else 0 := by
  classical
  simp only [traceTensor, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

lemma le_supNorm_subst (h : NormalizedData hv) (hc : cellwiseInduction hv) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f)
    (I : Fin m →₀ ℕ) : ‖coeff I f‖ ≤ supNorm (subst hv f) := by
  classical
  set ε := ‖coeff I f‖ with hε
  rcases (norm_nonneg (coeff I f)).eq_or_lt with h0 | hpos
  · rw [hε, ← h0]; exact supNorm_nonneg _
  have hfin := hf (ε / 2) (by positivity)
  set T := hfin.toFinset
  have hIT : I ∈ T := hfin.mem_toFinset.2 (by show ε / 2 ≤ ‖coeff I f‖; linarith)
  set G := traceTensor T f
  have hGI : G.coeff I = coeff I f := by rw [coeff_trunc, if_pos hIT]
  have hrest : ∀ J, ‖coeff J (f - (G : MvPowerSeries (Fin m) P))‖ ≤ ε / 2 := by
    intro J
    rw [map_sub, MvPolynomial.coeff_coe, coeff_trunc]
    split_ifs with hJ
    · rw [sub_self, norm_zero]; positivity
    · rw [sub_zero]
      have : ¬ (ε / 2 ≤ ‖coeff J f‖) := fun h' => hJ (hfin.mem_toFinset.2 h')
      linarith [not_le.1 this]
  have bR : IsBounded (f - (G : MvPowerSeries (Fin m) P)) := hasBoundedCoeffs_of_le hrest
  have h1 : ε ≤ supNorm (subst hv (G : MvPowerSeries (Fin m) P)) := by
    have := gaussNorm_polynomial h hc G I; rwa [hGI] at this
  have h2 : supNorm (subst hv (f - (G : MvPowerSeries (Fin m) P))) ≤ ε / 2 :=
    (h.supNorm_subst_le bR).trans (supNorm_le (by positivity) hrest)
  have h3 : subst hv (G : MvPowerSeries (Fin m) P) = subst hv f - subst hv (f - (G : MvPowerSeries (Fin m) P)) := by
    rw [subst_sub h.isStandard]; ring
  have h4 := supNorm_sub_le (h.isBounded_subst (isBounded_of_restrict hf)) (h.isBounded_subst bR)
  rw [← h3] at h4
  by_contra hlt
  rcases le_max_iff.1 (h1.trans h4) with h5 | h5 <;> linarith

lemma supNorm_subst_eq (h : NormalizedData hv) (hc : cellwiseInduction hv) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    supNorm (subst hv f) = supNorm f :=
  le_antisymm (h.supNorm_subst_le (isBounded_of_restrict hf)) (supNorm_le (supNorm_nonneg _) (le_supNorm_subst h hc hf))

lemma eq_of_subst_eq (h : NormalizedData hv) (hc : cellwiseInduction hv) {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f)
    (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) (e : subst hv f = subst hv g) : f = g := by
  have hr := restrict_sub hf hg
  have : supNorm (f - g) = 0 := by
    rw [← supNorm_subst_eq h hc hr, subst_sub h.isStandard, e, sub_self, supNorm_zero]
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (isBounded_of_restrict hr) this)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullEndomorphisms
