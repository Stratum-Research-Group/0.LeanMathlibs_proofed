import Desingularization.LogResolution.IsometricExtensions.OrderOfDifference
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {N : ℕ} {ε ε' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K}

lemma coeff_comp_sub_coeff_comp_of_degree_eq_succ (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + 1) (ε m - ε' m)) (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) (J : Fin j →₀ ℕ) (hJ : J.degree = N + 1) :
    coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε H) - coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε' H) =
      ∑ b, coeff (Finsupp.single b 1) H * coeff J (ε b - ε' b) := by
  rw [coeff_comp_eq_sum_degree_le h0, coeff_comp_eq_sum_degree_le h0', ← Finset.sum_sub_distrib]
  set T := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) J.degree).toFinset
  have hterm : ∀ I ∈ T, coeff I H * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε I) - coeff I H * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε' I) =
      ∑ b, if Finsupp.single b 1 = I then coeff I H * coeff J (ε b - ε' b) else 0 := by
    intro I _
    by_cases h1 : I.degree = 1
    · obtain ⟨b0, rfl⟩ := exists_eq_single_of_degree_eq_one h1
      rw [Finset.sum_eq_single b0]
      · rw [if_pos rfl, monomialSubst_single, monomialSubst_single, pow_one, pow_one, map_sub, mul_sub]
      · intro b _ hb
        rw [if_neg]
        intro he
        exact hb (Finsupp.single_left_injective one_ne_zero he)
      · intro h; exact absurd (Finset.mem_univ b0) h
    · rw [Finset.sum_eq_zero]
      · rw [← mul_sub, ← map_sub]
        by_cases h2 : I.degree = 0
        · rw [Finsupp.degree_eq_zero_iff] at h2
          rw [h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, sub_self, map_zero, mul_zero]
        · rw [(hasOrderAtLeast_monomialSubst_sub h0 h0' hd I).2.2 J (by omega), mul_zero]
      · intro b _
        rw [if_neg]
        rintro rfl
        exact h1 (Finsupp.degree_single b 1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq, if_pos]
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finsupp.degree_single, hJ]
  omega

lemma eq_of_forall_hasOrderAtLeast_sub (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (h : ∀ N, ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + 1) (ε m - ε' m)) : ε = ε' := by
  funext m; ext J
  have := h J.degree m J (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

theorem eq_of_comp_eq_of_det_linearCoeff_ne_zero (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (H : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K)
    (hL : (Matrix.of fun x b => coeff (Finsupp.single b 1) (H x)).det ≠ 0)
    (he : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε (H x) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε' (H x)) : ε = ε' := by
  refine eq_of_forall_hasOrderAtLeast_sub h0 h0' fun N => ?_
  induction N with
  | zero => exact fun m => hasOrderAtLeast_sub (hasOrderAtLeast_one_of_constantCoeff_eq_zero (h0 m)) (hasOrderAtLeast_one_of_constantCoeff_eq_zero (h0' m))
  | succ N ih =>
    intro m J hJ
    by_cases hJ' : J.degree < N + 1
    · exact ih m J hJ'
    have hJe : J.degree = N + 1 := by omega
    have hv : (Matrix.of fun x b => coeff (Finsupp.single b 1) (H x)).mulVec
        (fun b => coeff J (ε b - ε' b)) = 0 := by
      funext x
      have := coeff_comp_sub_coeff_comp_of_degree_eq_succ h0 h0' ih (H x) J hJe
      rw [he x, sub_self] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      exact this.symm
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hL hv) m

end
end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
