import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TranscendenceGenerators
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def residueFieldMap (A : Subfield P) : Subfield (residue P) :=
  Subfield.closure (residueElement '' {a | a ∈ A ∧ ‖a‖ ≤ 1})

lemma reduction_mem_reductionField {A : Subfield P} {a : P} (ha : a ∈ A) (h1 : ‖a‖ ≤ 1) : residueElement a ∈ residueFieldMap A :=
  Subfield.subset_closure ⟨a, ⟨ha, h1⟩, rfl⟩

lemma card_reductionField (A : Subfield P) : #(residueFieldMap A) ≤ max #A ℵ₀ := by
  refine (Subfield.cardinalMk_closure_le_max _).trans (max_le_max ?_ le_rfl)
  refine (Cardinal.mk_image_le).trans ?_
  exact Cardinal.mk_le_mk_of_subset (s := {a | a ∈ A ∧ ‖a‖ ≤ 1}) (t := (A : Set P)) fun a ha => ha.1

noncomputable def scale (c : P) (f : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) P := fun I => c ^ I.degree * coeff I f

lemma coeff_scale (c : P) (f : MvPowerSeries (Fin m) P) (I : Fin m →₀ ℕ) :
    coeff I (scale c f) = c ^ I.degree * coeff I f := rfl

lemma monomial_smul (c : P) (z : Fin m → P) (I : Fin m →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => c * z l) I = c ^ I.degree * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial z I := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, Finsupp.prod, Finsupp.degree]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rfl

lemma eval_smul_point (c : P) (z : Fin m → P) (f : MvPowerSeries (Fin m) P) :
    evalAt (fun l => c * z l) f = evalAt z (scale c f) := by
  rw [eval_eq_tsum, eval_eq_tsum]
  exact tsum_congr fun I => by rw [monomial_smul, coeff_scale]; ring

lemma isRestricted_scale {c : P} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (scale c f) := fun ε hε => by
  refine (hf ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_scale, norm_mul, norm_pow] at hI ⊢
  have : ‖c‖ ^ I.degree ≤ 1 := pow_le_one₀ (norm_nonneg _) hc
  nlinarith [norm_nonneg (coeff I f), pow_nonneg (norm_nonneg c) I.degree]

variable [CompleteSpace P]

theorem norm_eval_generator {A : Subfield P} {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f)
    (hA : ∀ I, coeff I f ∈ A) {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hg : IsGenerator (residueFieldMap A) (fun l => residueElement (z l))) : ‖evalAt z f‖ = supNorm f := by
  by_cases hf0 : f = 0
  · rw [hf0, eval_zero, supNorm_zero, norm_zero]
  obtain ⟨I₀, hI₀⟩ := exists_norm_eq_supNorm hf hf0
  have hs : 0 < supNorm f := supNorm_pos (hasBoundedCoeffs_of_isRestricted hf) hf0
  set c := coeff I₀ f with hc
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hI₀; linarith
  set g := c⁻¹ • f with hgdef
  have hgr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g := isRestricted_smul _ hf
  have hgi : IsIntegralElement g := fun I => by
    rw [hgdef, map_smul, smul_eq_mul, norm_mul, norm_inv, hI₀]
    rw [inv_mul_le_iff₀ hs, mul_one]; exact norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hf) I
  have hgA : ∀ I, (reducedSeries g).coeff I ∈ residueFieldMap A := fun I => by
    rw [coeff_seriesReduction hgr]
    exact reduction_mem_reductionField (by rw [hgdef, map_smul, smul_eq_mul]; exact A.mul_mem (A.inv_mem (hA I₀)) (hA I))
      (hgi I)
  have hne : reducedSeries g ≠ 0 := by
    intro h
    have := coeff_seriesReduction hgr I₀
    rw [h, MvPolynomial.coeff_zero_apply, hgdef, map_smul, smul_eq_mul, ← hc, inv_mul_cancel₀ hc0, reduction_one] at this
    exact zero_ne_one this
  have hev : MvPolynomial.eval (fun l => residueElement (z l)) (reducedSeries g) ≠ 0 := fun h => hne (hg _ hgA h)
  rw [← reduction_eval hgr hgi hz] at hev
  have hle : ‖evalAt z g‖ ≤ 1 := (norm_eval_le hz g (hasBoundedCoeffs_of_isRestricted hgr)).trans (supNorm_le zero_le_one hgi)
  have h1 : ‖evalAt z g‖ = 1 := (reduction_ne_zero_iff hle).1 hev
  rw [hgdef, eval_smul, norm_mul, norm_inv, hI₀] at h1
  field_simp at h1
  linarith

theorem supNorm_le_of_isOpen {A : Subfield P} (hsmall : max #(residueFieldMap A) ℵ₀ < #(residue P))
    (hval : ∀ r : ℝ, 0 < r → r < 1 → ∃ c ∈ A, ‖c‖ = r) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f)
    (hA : ∀ I, coeff I f ∈ A) {C : ℝ} (hC : ∀ z : Fin m → P, (∀ l, ‖z l‖ < 1) → ‖evalAt z f‖ ≤ C) :
    supNorm f ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 fun l => by simp)
  obtain ⟨ub, hub⟩ := exists_generators (residueFieldMap A) hsmall m
  choose u hu1 hu using fun l => reduction_surjective (ub l)
  refine supNorm_le hC0 fun I => le_of_pow_le_pow (n := I.degree) fun r hr0 hr1 => ?_
  obtain ⟨c, hcA, hcr⟩ := hval r hr0 hr1
  have hz : ∀ l, ‖c * u l‖ < 1 := fun l => by
    rw [norm_mul, hcr]; nlinarith [hu1 l, norm_nonneg (u l)]
  have h1 := hC _ hz
  rw [eval_smul_point] at h1
  have hsr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (scale c f) := isRestricted_scale (by rw [hcr]; exact hr1.le) hf
  have hug : IsGenerator (residueFieldMap A) (fun l => residueElement (u l)) := by
    have : (fun l => residueElement (u l)) = ub := funext hu
    rw [this]; exact hub
  rw [norm_eval_generator hsr (fun J => A.mul_mem (A.pow_mem hcA _) (hA J)) hu1 hug] at h1
  have h2 := norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hsr) I
  rw [coeff_scale, norm_mul, norm_pow, hcr] at h2
  linarith [mul_comm (r ^ I.degree) ‖coeff I f‖]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
