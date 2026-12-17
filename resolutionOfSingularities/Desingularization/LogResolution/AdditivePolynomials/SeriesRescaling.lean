import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.GenericPoints
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def residueSubfieldOfUnitBall (A : Subfield P) : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  Subfield.closure (residue '' {a | a ∈ A ∧ ‖a‖ ≤ 1})

lemma residue_mem_residueSubfieldOfUnitBall_of_norm_le_one {A : Subfield P} {a : P} (ha : a ∈ A) (h1 : ‖a‖ ≤ 1) : residue a ∈ residueSubfieldOfUnitBall A :=
  Subfield.subset_closure ⟨a, ⟨ha, h1⟩, rfl⟩

lemma mk_residueSubfieldOfUnitBall_le (A : Subfield P) : #(residueSubfieldOfUnitBall A) ≤ max #A ℵ₀ := by
  refine (Subfield.cardinalMk_closure_le_max _).trans (max_le_max ?_ le_rfl)
  refine (Cardinal.mk_image_le).trans ?_
  exact Cardinal.mk_le_mk_of_subset (s := {a | a ∈ A ∧ ‖a‖ ≤ 1}) (t := (A : Set P)) fun a ha => ha.1

noncomputable def rescale (c : P) (f : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) P := fun I => c ^ I.degree * coeff I f

lemma coeff_rescale (c : P) (f : MvPowerSeries (Fin m) P) (I : Fin m →₀ ℕ) :
    coeff I (rescale c f) = c ^ I.degree * coeff I f := rfl

lemma monomialEval_const_mul (c : P) (z : Fin m → P) (I : Fin m →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun l => c * z l) I = c ^ I.degree * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finsupp.prod, Finsupp.degree]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rfl

lemma evalTsum_mul_point_eq_evalTsum_rescale (c : P) (z : Fin m → P) (f : MvPowerSeries (Fin m) P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => c * z l) f = Desingularization.NonarchimedeanAnalysis.evalTsum z (rescale c f) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  exact tsum_congr fun I => by rw [monomialEval_const_mul, coeff_rescale]; ring

lemma isRestricted_rescale {c : P} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (rescale c f) := fun ε hε => by
  refine (hf ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_rescale, norm_mul, norm_pow] at hI ⊢
  have : ‖c‖ ^ I.degree ≤ 1 := pow_le_one₀ (norm_nonneg _) hc
  nlinarith [norm_nonneg (coeff I f), pow_nonneg (norm_nonneg c) I.degree]

variable [CompleteSpace P]

theorem norm_evalTsum_of_isGeneric {A : Subfield P} {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f)
    (hA : ∀ I, coeff I f ∈ A) {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hg : IsGeneric (residueSubfieldOfUnitBall A) (fun l => residue (z l))) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  by_cases hf0 : f = 0
  · rw [hf0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, norm_zero]
  obtain ⟨I₀, hI₀⟩ := exists_norm_coeff_eq_supNorm hf hf0
  have hs : 0 < Desingularization.NonarchimedeanAnalysis.supNorm f := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos (hasBoundedCoeffs_of_isRestricted hf) hf0
  set c := coeff I₀ f with hc
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hI₀; linarith
  set g := c⁻¹ • f with hgdef
  have hgr : Desingularization.NonarchimedeanAnalysis.IsRestricted g := isRestricted_smul _ hf
  have hgi : HasIntegralCoeffs g := fun I => by
    rw [hgdef, map_smul, smul_eq_mul, norm_mul, norm_inv, hI₀]
    rw [inv_mul_le_iff₀ hs, mul_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hf) I
  have hgA : ∀ I, (reduction g).coeff I ∈ residueSubfieldOfUnitBall A := fun I => by
    rw [coeff_reduction hgr]
    exact residue_mem_residueSubfieldOfUnitBall_of_norm_le_one (by rw [hgdef, map_smul, smul_eq_mul]; exact A.mul_mem (A.inv_mem (hA I₀)) (hA I))
      (hgi I)
  have hne : reduction g ≠ 0 := by
    intro h
    have := coeff_reduction hgr I₀
    rw [h, MvPolynomial.coeff_zero_apply, hgdef, map_smul, smul_eq_mul, ← hc, inv_mul_cancel₀ hc0, residue_one] at this
    exact zero_ne_one this
  have hev : MvPolynomial.eval (fun l => residue (z l)) (reduction g) ≠ 0 := fun h => hne (hg _ hgA h)
  rw [← residue_evalTsum hgr hgi hz] at hev
  have hle : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g‖ ≤ 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz g (hasBoundedCoeffs_of_isRestricted hgr)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hgi)
  have h1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g‖ = 1 := (residue_ne_zero_iff hle).1 hev
  rw [hgdef, evalTsum_smul, norm_mul, norm_inv, hI₀] at h1
  field_simp at h1
  linarith

theorem supNorm_le_of_norm_evalTsum_le {A : Subfield P} (hsmall : max #(residueSubfieldOfUnitBall A) ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hval : ∀ r : ℝ, 0 < r → r < 1 → ∃ c ∈ A, ‖c‖ = r) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f)
    (hA : ∀ I, coeff I f ∈ A) {C : ℝ} (hC : ∀ z : Fin m → P, (∀ l, ‖z l‖ < 1) → ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ C) :
    Desingularization.NonarchimedeanAnalysis.supNorm f ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 fun l => by simp)
  obtain ⟨ub, hub⟩ := exists_isGeneric (residueSubfieldOfUnitBall A) hsmall m
  choose u hu1 hu using fun l => exists_norm_le_one_residue_eq (ub l)
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hC0 fun I => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.le_of_forall_mul_pow_le (n := I.degree) fun r hr0 hr1 => ?_
  obtain ⟨c, hcA, hcr⟩ := hval r hr0 hr1
  have hz : ∀ l, ‖c * u l‖ < 1 := fun l => by
    rw [norm_mul, hcr]; nlinarith [hu1 l, norm_nonneg (u l)]
  have h1 := hC _ hz
  rw [evalTsum_mul_point_eq_evalTsum_rescale] at h1
  have hsr : Desingularization.NonarchimedeanAnalysis.IsRestricted (rescale c f) := isRestricted_rescale (by rw [hcr]; exact hr1.le) hf
  have hug : IsGeneric (residueSubfieldOfUnitBall A) (fun l => residue (u l)) := by
    have : (fun l => residue (u l)) = ub := funext hu
    rw [this]; exact hub
  rw [norm_evalTsum_of_isGeneric hsr (fun J => A.mul_mem (A.pow_mem hcA _) (hA J)) hu1 hug] at h1
  have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hsr) I
  rw [coeff_rescale, norm_mul, norm_pow, hcr] at h2
  linarith [mul_comm (r ^ I.degree) ‖coeff I f‖]

end

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion
