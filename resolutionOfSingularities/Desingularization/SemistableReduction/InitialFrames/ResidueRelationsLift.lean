import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentations
import Desingularization.SemistableReduction.OrthonormalFrames.PolynomialApproximation
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TateDivision
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.AdjoinClosureBoundedHom
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan

lemma exists_norm_coeff_le_lt_one {σ : Type} {F : Type u} [NormedField F] (D : MvPolynomial σ F)
    (h : ∀ I, ‖D.coeff I‖ < 1) : ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∀ I, ‖D.coeff I‖ ≤ θ := by
  classical
  rcases D.support.eq_empty_or_nonempty with he | hne
  · refine ⟨0, le_rfl, one_pos, fun I => ?_⟩
    have hI : I ∉ D.support := by rw [he]; exact Finset.notMem_empty I
    rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]
  · obtain ⟨I0, hI0, hmax⟩ := D.support.exists_max_image (fun I => ‖D.coeff I‖) hne
    refine ⟨‖D.coeff I0‖, norm_nonneg _, h I0, fun I => ?_⟩
    by_cases hI : I ∈ D.support
    · exact hmax I hI
    · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]
      exact norm_nonneg _

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {K' : Subfield P}
  {M : ℕ} {x : Fin M → P}
  {R : Type u} [NormedField R] [IsUltrametricDist R] [CompleteSpace R] {φ : K' →+* R} {z : Fin M → R}

def ResidueRelationsLift (K' : Subfield P) (x : Fin M → P) : Prop :=
  ∀ G : MvPolynomial (Fin M) K', (∀ I, ‖G.coeff I‖ ≤ 1) →
    ‖MvPolynomial.eval₂ K'.subtype x G‖ < 1 → ∃ (r : ℕ) (Rs Hs : Fin r → MvPolynomial (Fin M) K'),
      (∀ s, MvPolynomial.eval₂ K'.subtype x (Rs s) = 0) ∧ ∀ I, ‖(G - ∑ s, Hs s * Rs s).coeff I‖ < 1

lemma norm_subtype_le (c : K') : ‖(K'.subtype c)‖ ≤ ‖c‖ := le_rfl

lemma exists_kernel_series_norm_coeff_le_lt_one (hx : ∀ a, ‖x a‖ ≤ 1) (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (hz : ∀ a, ‖z a‖ ≤ 1)
    (hrel : ResidueRelationsLift K' x)
    (hzr : ∀ G : MvPolynomial (Fin M) K', MvPolynomial.eval₂ K'.subtype x G = 0 →
      MvPolynomial.eval₂ φ z G = 0)
    {g : MvPowerSeries (Fin M) K'} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hg0 : evalSeries K'.subtype x g = 0)
    (hg1 : ∀ I, ‖coeff I g‖ ≤ 1) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∃ g', Desingularization.NonarchimedeanAnalysis.IsRestricted g' ∧ evalSeries K'.subtype x g' = 0 ∧ (∀ I, ‖coeff I g'‖ ≤ θ) ∧
      evalSeries φ z g' = evalSeries φ z g := by
  classical
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  have h1R : ‖(1 : R)‖ ≤ 1 := by rw [norm_one]
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_norm_coeff_sub_le hg (ε := 1 / 2) (by norm_num)
  have hQ1 : ∀ I, ‖Q.coeff I‖ ≤ 1 := fun I => by
    have e : Q.coeff I = coeff I g - (coeff I g - coeff I (Q : MvPowerSeries (Fin M) K')) := by
      rw [MvPolynomial.coeff_coe]; ring
    rw [e, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg1 I) ?_)
    rw [norm_neg]; exact (hQ I).trans (by norm_num)
  have hQx : ‖MvPolynomial.eval₂ K'.subtype x Q‖ < 1 := by
    rw [← evalSeries_coe, ← sub_zero (evalSeries _ _ _), ← hg0,
      ← evalSeries_sub (norm_subtype_le) h1P hx (isRestricted_coe Q) hg]
    refine (norm_evalSeries_le norm_subtype_le h1P hx (C := 1 / 2) (by norm_num) fun I => ?_).trans_lt (by norm_num)
    rw [map_sub, norm_sub_rev]; exact hQ I
  obtain ⟨r, Rs, Hs, hR0, hlt⟩ := hrel Q hQ1 hQx
  obtain ⟨θ₀, hθ0, hθ1, hθ⟩ := exists_norm_coeff_le_lt_one _ hlt
  set S := ∑ s, Hs s * Rs s with hS
  have hSx : MvPolynomial.eval₂ K'.subtype x S = 0 := by
    simp [hS, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, hR0]
  have hSz : MvPolynomial.eval₂ φ z S = 0 := by
    simp [hS, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, hzr _ (hR0 _)]
  refine ⟨max (1 / 2) θ₀, le_max_of_le_right hθ0, max_lt (by norm_num) hθ1,
    g - (S : MvPowerSeries (Fin M) K'), isRestricted_sub hg (isRestricted_coe S), ?_, ?_, ?_⟩
  · rw [evalSeries_sub norm_subtype_le h1P hx hg (isRestricted_coe S), hg0, evalSeries_coe, hSx, sub_zero]
  · intro I
    have e : coeff I (g - (S : MvPowerSeries (Fin M) K')) =
        (coeff I g - coeff I (Q : MvPowerSeries (Fin M) K')) + (Q - S).coeff I := by
      rw [map_sub, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_sub]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (hQ I) (hθ I))
  · rw [evalSeries_sub hφ h1R hz hg (isRestricted_coe S), evalSeries_coe, hSz, sub_zero]
end

end Desingularization.SemistableReduction.AffinoidFrames.AdjoinClosureBoundedHom
