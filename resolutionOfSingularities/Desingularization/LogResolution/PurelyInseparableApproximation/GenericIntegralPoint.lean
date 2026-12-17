import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralRestrictedSeries
import Desingularization.CompleteValuedFields.TranslateSubst
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma exists_polynomial_norm_coeff_sub_lt {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E), ∀ I, ‖coeff I (f - ((MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype g :
      MvPolynomial σ E) : MvPowerSeries σ E))‖ < δ := by
  classical
  set S := ((mem_integralRestrictedSeries_iff.1 hf).2 δ hδ).toFinset
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I ⟨coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 ((mem_integralRestrictedSeries_iff.1 hf).1 I)⟩, fun I => ?_⟩
  rw [map_sub, MvPolynomial.coeff_coe, map_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial]
  by_cases hI : I ∈ S
  · rw [Finset.sum_eq_single I (fun b _ hb => if_neg hb) (fun h => absurd hI h), if_pos rfl]
    simpa using hδ
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (by intro h; subst h; exact hI hb)), sub_zero]
    have : ¬ δ ≤ ‖coeff I f‖ := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
    exact not_le.1 this

end

section
variable {m : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

lemma residueOrZero_eval_map_subtype (g : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) (z : Fin m → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) :
    residueOrZero (MvPolynomial.eval (fun l => (z l : E)) (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype g)) =
      MvPolynomial.eval (fun l => IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) (z l))
        (MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) g) := by
  have h1 : MvPolynomial.eval (fun l => (z l : E)) (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype g) =
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype (MvPolynomial.eval z g) := by
    rw [MvPolynomial.eval_map]
    show _ = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype (MvPolynomial.eval₂ (RingHom.id _) z g)
    rw [MvPolynomial.hom_eval₂]; rfl
  have h2 : MvPolynomial.eval (fun l => IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) (z l))
      (MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) g) =
      IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) (MvPolynomial.eval z g) := by
    rw [MvPolynomial.eval_map]
    show _ = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) (MvPolynomial.eval₂ (RingHom.id _) z g)
    rw [MvPolynomial.hom_eval₂]; rfl
  rw [h1, h2]; exact residueOrZero_coe _

theorem residueOrZero_evalTsum {f : MvPowerSeries (Fin m) E} (hf : f ∈ integralRestrictedSeries (Fin m) E) {z : Fin m → E}
    (hz : ∀ l, ‖z l‖ ≤ 1) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ 1 ∧ residueOrZero (Desingularization.NonarchimedeanAnalysis.evalTsum z f) = MvPolynomial.eval (fun l => residueOrZero (z l)) (reduction f) := by
  have hle : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ 1 :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz f (hasBoundedCoeffs_of_isRestricted (mem_integralRestrictedSeries_iff.1 hf).2)).trans (supNorm_le_one_of_mem hf)
  refine ⟨hle, ?_⟩
  obtain ⟨g, hg⟩ := exists_polynomial_norm_coeff_sub_lt hf (by norm_num : (0 : ℝ) < 1 / 2)
  set G : MvPowerSeries (Fin m) E := ((MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype g : MvPolynomial (Fin m) E) :
    MvPowerSeries (Fin m) E)
  have hG : G ∈ integralRestrictedSeries (Fin m) E := coe_mem_integralRestrictedSeries (isIntegralCoeffs_map_subtype g)
  have hd : f - G ∈ integralRestrictedSeries (Fin m) E := (integralRestrictedSeries (Fin m) E).sub_mem hf hG
  have hsd : Desingularization.NonarchimedeanAnalysis.supNorm (f - G) < 1 :=
    lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by norm_num) fun I => (hg I).le) (by norm_num)
  have hrd : reduction f = MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) g := by
    rw [reduction_congr_of_supNorm_sub_lt_one hf hG hsd]; exact reduction_coe_map_subtype g
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum z f = Desingularization.NonarchimedeanAnalysis.evalTsum z G + Desingularization.NonarchimedeanAnalysis.evalTsum z (f - G) := by
    rw [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hz (mem_integralRestrictedSeries_iff.1 hf).2 (mem_integralRestrictedSeries_iff.1 hG).2]; ring
  have hsmall : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (f - G)‖ < 1 :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz _ (hasBoundedCoeffs_of_isRestricted (mem_integralRestrictedSeries_iff.1 hd).2)).trans_lt hsd
  have hGv : Desingularization.NonarchimedeanAnalysis.evalTsum z G = MvPolynomial.eval z (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype g) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe]; rfl
  have hGle : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z G‖ ≤ 1 :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz G (hasBoundedCoeffs_of_isRestricted (mem_integralRestrictedSeries_iff.1 hG).2)).trans (supNorm_le_one_of_mem hG)
  rw [residueOrZero_eq_of_norm_sub_lt_one hle hGle (by rw [hev]; simpa using hsmall), hGv, hrd]
  have := residueOrZero_eval_map_subtype g (fun l => ⟨z l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hz l)⟩)
  simp only at this
  rw [this]
  congr 2
  funext l
  exact (residueOrZero_coe _).symm

end

section
variable {m : ℕ} {E F : Type u} [NormedField E] [IsUltrametricDist E] [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] (i : E →+* F) (hi : ∀ x, ‖i x‖ = ‖x‖)

def IsGenericIntegralPoint (z : Fin m → F) : Prop :=
  (∀ l, ‖z l‖ ≤ 1) ∧ ∀ G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E), G ≠ 0 →
    MvPolynomial.eval (fun l => residueOrZero (z l)) (MvPolynomial.map (residueFieldMap i hi) G) ≠ 0

lemma exists_coeff_ne_zero_norm_coeff_le {σ : Type} {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (h0 : f ≠ 0) :
    ∃ I₀, coeff I₀ f ≠ 0 ∧ ∀ I, ‖coeff I f‖ ≤ ‖coeff I₀ f‖ := by
  classical
  obtain ⟨I₁, hI₁⟩ : ∃ I, coeff I f ≠ 0 := by
    by_contra h; push_neg at h; exact h0 (MvPowerSeries.ext fun I => by simp [h I])
  have hpos : 0 < ‖coeff I₁ f‖ := norm_pos_iff.2 hI₁
  set S := (hf _ hpos).toFinset
  have hS : S.Nonempty := ⟨I₁, (Set.Finite.mem_toFinset _).2 (Set.mem_setOf.2 le_rfl)⟩
  obtain ⟨I₀, hI₀S, hmax⟩ := S.exists_max_image (fun I => ‖coeff I f‖) hS
  have h₀ : ‖coeff I₁ f‖ ≤ ‖coeff I₀ f‖ := Set.mem_setOf.1 ((Set.Finite.mem_toFinset (hf _ hpos)).1 hI₀S)
  refine ⟨I₀, norm_pos_iff.1 (hpos.trans_le h₀), fun I => ?_⟩
  by_cases hI : I ∈ S
  · exact hmax I hI
  · have : ¬ ‖coeff I₁ f‖ ≤ ‖coeff I f‖ := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
    exact (not_le.1 this).le.trans h₀

include hi in
theorem norm_evalTsum_map_eq_supNorm {f : MvPowerSeries (Fin m) E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) {z : Fin m → F}
    (hz : IsGenericIntegralPoint i hi z) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (map i f)‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  by_cases h0 : f = 0
  · subst h0; rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero, norm_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]
  obtain ⟨I₀, hI₀, hmax⟩ := exists_coeff_ne_zero_norm_coeff_le hf h0
  set c := coeff I₀ f
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm f = ‖c‖ :=
    le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hmax) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hf) I₀)
  set f' := c⁻¹ • f
  have hf' : f' ∈ integralRestrictedSeries (Fin m) E := by
    refine ⟨fun I => ?_, isRestricted_smul _ hf⟩
    rw [coeff_smul, norm_mul, norm_inv]
    rw [inv_mul_le_one₀ (norm_pos_iff.2 hI₀)]; exact hmax I
  have hrd : reduction f' ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.coeff I₀) h
    rw [coeff_reduction hf'.2, MvPolynomial.coeff_zero_apply, coeff_smul, inv_mul_cancel₀ hI₀] at this
    exact residueOrZero_ne_zero_of_norm_eq_one (norm_one) this
  have hQ : map i f' ∈ integralRestrictedSeries (Fin m) F := map_mem_integralRestrictedSeries i hi hf'
  obtain ⟨hle, hrc⟩ := residueOrZero_evalTsum hQ hz.1
  rw [reduction_map i hi hf'.2] at hrc
  have hne : residueOrZero (Desingularization.NonarchimedeanAnalysis.evalTsum z (map i f')) ≠ 0 := by rw [hrc]; exact hz.2 _ hrd
  have h1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (map i f')‖ = 1 := norm_eq_one_of_residueOrZero_ne_zero hne
  have h2 : Desingularization.NonarchimedeanAnalysis.evalTsum z (map i f') = i c⁻¹ * Desingularization.NonarchimedeanAnalysis.evalTsum z (map i f) := by
    have : map i f' = i c⁻¹ • map i f := by
      ext I; simp [f', coeff_map]
    rw [this, evalTsum_smul hz.1]
  rw [h2, norm_mul, hi, norm_inv] at h1
  rw [hsup]
  have hc : 0 < ‖c‖ := norm_pos_iff.2 hI₀
  field_simp at h1
  linarith

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
