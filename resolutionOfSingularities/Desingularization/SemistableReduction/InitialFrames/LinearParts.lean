import Desingularization.SemistableReduction.OrthonormalFrames.FieldHull
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.IsometricConjugation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def linearPart (ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Matrix (Fin m) (Fin m) P :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (ρ a)

lemma coeff_single_one_monomialSubst_eq_zero {ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ a, constantCoeff (ρ a) = 0)
    (d : Fin m →₀ ℕ) (b : Fin m) (hd : ∀ a, d ≠ Finsupp.single a 1) :
    coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ρ d) = 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, coeff_one, if_neg]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  · apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 d
    rw [Finsupp.degree_single]
    have h1 : d.degree ≠ 0 := fun h => hd0 ((Finsupp.degree_eq_zero_iff d).1 h)
    have h2 : d.degree ≠ 1 := fun h => by
      have : d ∈ {d : Fin m →₀ ℕ | d.degree = 1} := h
      rw [← Finsupp.range_single_one] at this
      obtain ⟨a, rfl⟩ := this
      exact hd a rfl
    omega

lemma coeff_single_one_subst {ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ a, constantCoeff (ρ a) = 0)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (b : Fin m) :
    coeff (Finsupp.single b 1) (subst ρ f) =
      ∑ a, coeff (Finsupp.single a 1) f * coeff (Finsupp.single b 1) (ρ a) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero h0)]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image fun a : Fin m => Finsupp.single a 1)]
  · rw [Finset.sum_image (fun a _ a' _ h => Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.prod_single_index (by simp), pow_one, smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    push Not at hne
    exact hd (by
      rw [show (d.prod fun s e => ρ s ^ e) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ρ d from rfl,
        coeff_single_one_monomialSubst_eq_zero h0 d b (fun a h => hne a h.symm), smul_zero])

lemma linearPart_subst {σ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ a, constantCoeff (σ a) = 0) :
    linearPart (fun l => subst σ (τ l)) = linearPart τ * linearPart σ := by
  ext l b
  rw [Matrix.mul_apply]
  simp only [linearPart, Matrix.of_apply]
  exact coeff_single_one_subst h0 (τ l) b

lemma constantCoeff_partialDeriv (b : Fin m) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma constantCoeff_jacobian_eq_det_linearPart (ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian ρ) = (linearPart ρ).det := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, linearPart, constantCoeff_partialDeriv]

lemma norm_det_linearPart_le_one {ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (ρ a)) : ‖(linearPart ρ).det‖ ≤ 1 := by
  rw [← constantCoeff_jacobian_eq_det_linearPart]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian hi)

lemma isIntegral_subst {ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (ρ a)) (h0 : ∀ a, constantCoeff (ρ a) = 0)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst ρ f) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 ρ := fun a => ⟨hi a, by rw [h0, norm_zero]⟩
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_iff_isCoeffBoundedPow.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hA le_rfl zero_le_one zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_iff_isCoeffBoundedPow.1 hf))

lemma linearPart_eq_one_of_eq_subst {F ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ a, constantCoeff (ρ a) = 0)
    (hF : ∀ l, F l = subst ρ (F l)) (hdet : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) ≠ 0) : linearPart ρ = 1 := by
  have hA : linearPart F * 1 = linearPart F * linearPart ρ := by
    rw [mul_one]
    ext l b
    rw [Matrix.mul_apply]
    simp only [linearPart, Matrix.of_apply]
    conv_lhs => rw [hF l]
    exact coeff_single_one_subst h0 (F l) b
  rw [constantCoeff_jacobian_eq_det_linearPart] at hdet
  have hu : IsUnit (linearPart F) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  exact (hu.mul_left_cancel hA).symm

end

end Desingularization.SemistableReduction.AffinoidFrames.IsometricConjugation
