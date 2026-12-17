import Desingularization.LogResolution.IsometricExtensions.HullOfGenerators
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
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

lemma isRestricted_add {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (f + g) := fun ε hε => by
  refine ((hf ε hε).union (hg ε hε)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_add] at hI
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
  exact absurd ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h.1 h.2)) (not_lt.2 hI)

lemma isRestricted_neg {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (-f) := fun ε hε => by
  simpa using hf ε hε

lemma isRestricted_sub {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (f - g) := by rw [sub_eq_add_neg]; exact isRestricted_add hf (isRestricted_neg hg)

lemma isRestricted_C (a : P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (C a : MvPowerSeries (Fin m) P) := fun ε hε => by
  classical
  refine (Set.finite_singleton (0 : Fin m →₀ ℕ)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_C] at hI
  split_ifs at hI with h
  · exact h
  · simp at hI; linarith

lemma isRestricted_coe (G : MvPolynomial (Fin m) P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (G : MvPowerSeries (Fin m) P) := fun ε hε => by
  refine G.support.finite_toSet.subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, MvPolynomial.coeff_coe] at hI
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h; rw [h, norm_zero] at hI; linarith

lemma exists_le_norm_of_le_norm_sum {ι : Type*} (s : Finset ι) (t : ι → P) {ε : ℝ} (hε : 0 < ε)
    (h : ε ≤ ‖∑ i ∈ s, t i‖) : ∃ i ∈ s, ε ≤ ‖t i‖ := by
  by_contra hc
  push Not at hc
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp at h; linarith
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs t
  exact absurd (hle.trans_lt (hc i hi)) (not_lt.2 h)

lemma isRestricted_mul {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (f * g) := fun ε hε => by
  classical
  have bf := hasBoundedCoeffs_of_isRestricted hf
  have bg := hasBoundedCoeffs_of_isRestricted hg
  set A := Desingularization.NonarchimedeanAnalysis.supNorm f
  set B := Desingularization.NonarchimedeanAnalysis.supNorm g
  have hA : 0 ≤ A := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  have hB : 0 ≤ B := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g
  refine ((hf (ε / (B + 1)) (by positivity)).image2 (· + ·) (hg (ε / (A + 1)) (by positivity))).subset
    fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_mul] at hI
  obtain ⟨⟨a, b⟩, hab, hle⟩ := exists_le_norm_of_le_norm_sum _ _ hε hI
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [norm_mul] at hle
  have h1 : ‖coeff a f‖ ≤ A := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm bf a
  have h2 : ‖coeff b g‖ ≤ B := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm bg b
  refine ⟨a, ?_, b, ?_, hab⟩
  · show ε / (B + 1) ≤ ‖coeff a f‖
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (coeff a f), norm_nonneg (coeff b g)]
  · show ε / (A + 1) ≤ ‖coeff b g‖
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (coeff a f), norm_nonneg (coeff b g)]

structure IsIntegralVanishingAtZero (hv : Fin m → MvPowerSeries (Fin m) P) : Prop where
  int : ∀ l, CoeffNormLeOne (hv l)
  zero : ∀ l, constantCoeff (hv l) = 0

section
variable {hv : Fin m → MvPowerSeries (Fin m) P}

lemma IsIntegralVanishingAtZero.hasSubst (h : IsIntegralVanishingAtZero hv) : HasSubst hv := hasSubst_of_constantCoeff_zero h.zero

lemma IsIntegralVanishingAtZero.isAdmissibleSubst (h : IsIntegralVanishingAtZero hv) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 hv := fun l => ⟨fun I => h.int l I, by rw [h.zero l, norm_zero]⟩

lemma IsIntegralVanishingAtZero.subst_eq_comp (h : IsIntegralVanishingAtZero hv) (f : MvPowerSeries (Fin m) P) : subst hv f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp hv f :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h.zero f).symm

lemma IsIntegralVanishingAtZero.hasBoundedCoeffs_subst (h : IsIntegralVanishingAtZero hv) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst hv f) := by
  rw [h.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp h.isAdmissibleSubst le_rfl zero_le_one hf

lemma IsIntegralVanishingAtZero.supNorm_subst_le (h : IsIntegralVanishingAtZero hv) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst hv f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [h.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le h.isAdmissibleSubst le_rfl zero_le_one hf

lemma norm_coeff_le_supNorm_subst (h : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv) (G : MvPolynomial (Fin m) P) (I : Fin m →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst hv (G : MvPowerSeries (Fin m) P)) := by
  obtain ⟨J, hJ⟩ := hc.2 G I
  have hb := h.hasBoundedCoeffs_subst (hasBoundedCoeffs_of_isRestricted (isRestricted_coe G))
  rw [subst_coe] at hb ⊢
  exact hJ.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb J)

noncomputable def truncFinset (T : Finset (Fin m →₀ ℕ)) (f : MvPowerSeries (Fin m) P) :
    MvPolynomial (Fin m) P :=
  ∑ J ∈ T, MvPolynomial.monomial J (coeff J f)

lemma coeff_truncFinset (T : Finset (Fin m →₀ ℕ)) (f : MvPowerSeries (Fin m) P) (I : Fin m →₀ ℕ) :
    (truncFinset T f).coeff I = if I ∈ T then coeff I f else 0 := by
  classical
  simp only [truncFinset, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

lemma norm_coeff_le_supNorm_subst_of_isRestricted (h : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f)
    (I : Fin m →₀ ℕ) : ‖coeff I f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst hv f) := by
  classical
  set ε := ‖coeff I f‖ with hε
  rcases (norm_nonneg (coeff I f)).eq_or_lt with h0 | hpos
  · rw [hε, ← h0]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have hfin := hf (ε / 2) (by positivity)
  set T := hfin.toFinset
  have hIT : I ∈ T := hfin.mem_toFinset.2 (by show ε / 2 ≤ ‖coeff I f‖; linarith)
  set G := truncFinset T f
  have hGI : G.coeff I = coeff I f := by rw [coeff_truncFinset, if_pos hIT]
  have hrest : ∀ J, ‖coeff J (f - (G : MvPowerSeries (Fin m) P))‖ ≤ ε / 2 := by
    intro J
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncFinset]
    split_ifs with hJ
    · rw [sub_self, norm_zero]; positivity
    · rw [sub_zero]
      have : ¬ (ε / 2 ≤ ‖coeff J f‖) := fun h' => hJ (hfin.mem_toFinset.2 h')
      linarith [not_le.1 this]
  have bR : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f - (G : MvPowerSeries (Fin m) P)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le hrest
  have h1 : ε ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst hv (G : MvPowerSeries (Fin m) P)) := by
    have := norm_coeff_le_supNorm_subst h hc G I; rwa [hGI] at this
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (subst hv (f - (G : MvPowerSeries (Fin m) P))) ≤ ε / 2 :=
    (h.supNorm_subst_le bR).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) hrest)
  have h3 : subst hv (G : MvPowerSeries (Fin m) P) = subst hv f - subst hv (f - (G : MvPowerSeries (Fin m) P)) := by
    rw [subst_sub h.hasSubst]; ring
  have h4 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le (h.hasBoundedCoeffs_subst (hasBoundedCoeffs_of_isRestricted hf)) (h.hasBoundedCoeffs_subst bR)
  rw [← h3] at h4
  by_contra hlt
  rcases le_max_iff.1 (h1.trans h4) with h5 | h5 <;> linarith

lemma supNorm_subst (h : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst hv f) = Desingularization.NonarchimedeanAnalysis.supNorm f :=
  le_antisymm (h.supNorm_subst_le (hasBoundedCoeffs_of_isRestricted hf)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_coeff_le_supNorm_subst_of_isRestricted h hc hf))

lemma eq_of_subst_eq (h : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv) {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f)
    (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (e : subst hv f = subst hv g) : f = g := by
  have hr := isRestricted_sub hf hg
  have : Desingularization.NonarchimedeanAnalysis.supNorm (f - g) = 0 := by
    rw [← supNorm_subst h hc hr, subst_sub h.hasSubst, e, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_of_isRestricted hr) this)

end

end Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion
