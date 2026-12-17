import Desingularization.LogResolution.ThickLocalUniformization.ActionFactorization
import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

theorem existsHenselFactorOfAction : ExistsHenselFactorOfAction.{u} := by
  intro p e' hp κ _ _ t₀ K _ _ _ v _ hκ hF hx D t ht F _ _ _ e act τ R hR ⟨P₀, s₀, g₀, hG₀⟩ hτ hl h1 h2 x hx0
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap κ K).injective p
  obtain ⟨s, f, M, h, σ, P, hf, hσ, hP, hfr⟩ := Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox.exists_generators_frobenius_presentation p κ K hF t ht
  let H : Fin M ⊕ Fin e' → K := Sum.elim h fun b => algebraMap κ K (t₀.s b)
  let P' : Fin M ⊕ Fin e' → (Fin D → Fin p) → MvPolynomial (Fin M) κ :=
    Sum.elim P fun b I => ∑ u ∈ s, C (f (t₀.s b) u) * P (σ u) I
  have hH : ∀ v, H v = ∑ I, pMonomial p t I * aeval h (P' v I) ^ p := by
    rintro (i | b)
    · exact hP i
    · change algebraMap κ K (t₀.s b) = ∑ I, pMonomial p t I * aeval h (∑ u ∈ s, C (f (t₀.s b) u) * P (σ u) I) ^ p
      conv_lhs => rw [hf (t₀.s b), map_sum]
      simp only [map_sum, map_mul, aeval_C, sum_pow_char, mul_pow, Finset.mul_sum, map_pow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← hσ u hu, hP (σ u), Finset.mul_sum]
      exact Finset.sum_congr rfl fun I _ => by ring
  have key : ∀ a ∈ Algebra.adjoin κ (Set.range h), a ≠ 0 →
      ∃ g : (MvPolynomial (Fin e) v.integer →+* F) → F, IsPresentedFunctionWithResidue κ (smallConstantsIdeal v e) g 1 ∧
        ∀ P s, IsIsometricPolydiscPoint v P s → act P s a = P a * g (eval₂Hom (P.comp v.integer.subtype) s) := fun a ha ha0 => by
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨G, hG⟩ := ha
    exact GaussBounds.exists_act_eq_mul_isPresentedFunctionWithResidue_one p e' κ t₀ K v hκ hx t F e act τ P₀ s₀ g₀ hG₀ hτ hl (fun f => (GaussBounds.isUniformPolynomialLimit_and_isUniformlyGradedTrivial_of_subring R hR h1 h2 f).1)
      (fun f => (GaussBounds.isUniformPolynomialLimit_and_isUniformlyGradedTrivial_of_subring R hR h1 h2 f).2) H (fun _ => rfl) P' hH G a hG.symm ha0
  obtain ⟨a, ha, b, hb, hb0, hxb⟩ := hfr x
  obtain ⟨ga, hga, ea⟩ := key a ha (hxb ▸ mul_ne_zero hx0 hb0)
  obtain ⟨gb, hgb, eb⟩ := key b hb hb0
  have hRing : ClosedUnderRingOperations κ (smallConstantsIdeal v e) (F := F) := RingOperations.closedUnderRingOperations_of_existsUniqueSolution fun P π hπ => UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ
  refine ⟨1, by simp, fun π => ga π * (gb π)⁻¹, ?_, fun P s g => ?_⟩
  · simpa using (hRing.2.1 _ _ _ _ hga (hRing.2.2.2.2.2 _ _ 1 hgb (by simp))).2.1
  · have n1 : act P s b ≠ 0 := (map_ne_zero _).2 hb0
    have n2 : P b ≠ 0 := (map_ne_zero _).2 hb0
    have n3 : gb (eval₂Hom (P.comp v.integer.subtype) s) ≠ 0 := fun h0 => n1 (by rw [eb P s g, h0, mul_zero])
    have e1 := ea P s g
    rw [← hxb, map_mul, map_mul, eb P s g] at e1
    rw [← mul_assoc, eq_mul_inv_iff_mul_eq₀ n3]
    exact mul_left_cancel₀ n2 (by linear_combination e1)

theorem isUniformPolynomialLimit_and_isUniformlyGradedTrivial_of_hasSum {K : Type u} [Field K] (v : Valuation K ℝ≥0) {F : Type u} [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] {e : ℕ} (act : (K →+* F) → (Fin e → F) → (K →+* F)) (f : K) (c : (Fin e →₀ ℕ) → K) (h0 : c 0 = f)
    (hlt : ∀ d, d ≠ 0 → c d = 0 ∨ v (c d) < v f) (hlim : ∀ ε : ℝ≥0, 0 < ε → {d | ε ≤ v (c d)}.Finite)
    (hs : ∀ P s, IsIsometricPolydiscPoint v P s → HasSum (fun d => P (c d) * ∏ i, s i ^ d i) (act P s f)) :
    IsUniformPolynomialLimit v act f ∧ IsUniformlyGradedTrivial v act f := by
  classical
  have tail : ∀ (T : Finset (Fin e →₀ ℕ)) (r : ℝ), 0 ≤ r → (∀ d ∉ T, (v (c d) : ℝ) ≤ r) → ∀ P s, IsIsometricPolydiscPoint v P s →
      ‖act P s f - ∑ d ∈ T, P (c d) * ∏ i, s i ^ d i‖ ≤ r := fun T r hr hT P s g => by
    have h1 : HasSum (fun d => if d ∈ T then P (c d) * ∏ i, s i ^ d i else 0) (∑ d ∈ T, P (c d) * ∏ i, s i ^ d i) := by
      have := hasSum_sum_of_ne_finset_zero (s := T) (L := SummationFilter.unconditional _)
        (f := fun d => if d ∈ T then P (c d) * ∏ i, s i ^ d i else 0) (fun d hd => if_neg hd)
      rwa [Finset.sum_congr rfl fun d hd => if_pos hd] at this
    rw [← ((hs P s g).sub h1).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr fun d => ?_
    split_ifs with hd
    · simpa using hr
    · simpa using CoefficientNormBounds.norm_mul_le_mul_of_norm_le ((g.1 _).le.trans (hT d hd)) (CoefficientNormBounds.norm_prod_pow_le_pow_sum (θ := 1) s g.2 d)
  refine ⟨fun ε hε => ⟨∑ d ∈ (hlim ⟨ε, hε.le⟩ hε).toFinset, monomial d (c d), fun P s g => ?_⟩, ?_⟩
  · rw [eval₂_sum]
    simp only [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    exact tail _ _ hε.le (fun d hd => le_of_lt (not_le.1 (by simpa using hd) : v (c d) < ⟨ε, hε.le⟩)) P s g
  · by_cases hf : f = 0
    · exact ⟨0, one_pos, fun P s g => by simp [hf]⟩
    have hv : 0 < v f := (Valuation.pos_iff v).2 hf
    let T := (hlim (v f / 2) (half_pos hv)).toFinset.erase 0
    let r : ℝ≥0 := max (v f / 2) (T.sup fun d => v (c d))
    have hr : r < v f := max_lt (half_lt_self hv) ((Finset.sup_lt_iff hv).2 fun d hd =>
      (hlt d (Finset.ne_of_mem_erase hd)).elim (fun h => by simpa [h] using hv) id)
    have hv' : (0 : ℝ) < v f := hv
    refine ⟨r / v f, (div_lt_one hv').2 hr, fun P s g => ?_⟩
    rw [div_mul_cancel₀ _ hv'.ne']
    have := tail {0} r r.2 (fun d hd => ?_) P s g
    · simpa [h0] using this
    · have hd0 : d ≠ 0 := by simpa using hd
      by_cases hT : d ∈ T
      · exact_mod_cast (Finset.le_sup (f := fun d => v (c d)) hT).trans (le_max_right _ _ : _ ≤ r)
      · have : v (c d) < v f / 2 := by simpa [T, hd0] using hT
        exact_mod_cast this.le.trans (le_max_left _ _ : _ ≤ r)

end Desingularization.LogResolution.ThickLocalUniformization
