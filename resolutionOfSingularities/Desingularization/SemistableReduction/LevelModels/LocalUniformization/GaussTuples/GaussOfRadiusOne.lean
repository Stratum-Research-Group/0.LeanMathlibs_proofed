import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdditiveSystem
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def IsGaussOfRadiusOne {e : ℕ} (S : Set Ω) (x : Fin e → Ω) : Prop :=
  ∀ q : MvPolynomial (Fin e) Ω, (∀ d, q.coeff d ∈ S) → ∀ d, ‖q.coeff d‖ ≤ ‖eval x q‖

theorem le_norm_of_norm_sub_lt {a b : Ω} {r : ℝ} (ha : r ≤ ‖a‖) (hab : ‖b - a‖ < r) : r ≤ ‖b‖ := by
  have hmax := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel, norm_sub_rev a b] at hmax
  rcases le_max_iff.1 hmax with h1 | h1
  · exact absurd (ha.trans h1) (not_le.2 hab)
  · exact ha.trans h1

theorem norm_eval_monomial_le {e : ℕ} {x : Fin e → Ω} (hx : ∀ i, ‖x i‖ ≤ 1) (d : Fin e →₀ ℕ) (c : Ω) :
    ‖eval x (monomial d c)‖ ≤ ‖c‖ := by
  rw [eval_monomial, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Finsupp.prod, norm_prod]
  refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem isGaussOfRadiusOne_of_subset_closure {e : ℕ} {S T : Set Ω} (h0 : (0 : Ω) ∈ S) {x : Fin e → Ω} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hG : IsGaussOfRadiusOne S x) (hT : ∀ z ∈ T, ∀ ε : ℝ, 0 < ε → ∃ c ∈ S, ‖z - c‖ < ε) : IsGaussOfRadiusOne T x := by
  classical
  intro q hq d
  rcases eq_or_ne (q.coeff d) 0 with h | h
  · rw [h, norm_zero]
    exact norm_nonneg _
  have hc : 0 < ‖q.coeff d‖ := norm_pos_iff.2 h
  choose c hcS hcl using fun d' => hT _ (hq d') _ hc
  set q₀ : MvPolynomial (Fin e) Ω := ∑ d' ∈ q.support, monomial d' (c d') with hq₀def
  have hq₀ : ∀ d', q₀.coeff d' = if d' ∈ q.support then c d' else 0 := by
    intro d'
    rw [hq₀def, coeff_sum]
    simp only [coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have h1 : ‖q.coeff d‖ ≤ ‖eval x q₀‖ := by
    have hb := hG q₀ (fun d' => by rw [hq₀]; split_ifs; exacts [hcS d', h0]) d
    rw [hq₀, if_pos (mem_support_iff.2 h)] at hb
    refine le_trans ?_ hb
    have h2 : ‖c d - q.coeff d‖ < ‖q.coeff d‖ := by
      rw [← norm_neg, neg_sub]
      exact hcl d
    exact le_norm_of_norm_sub_lt le_rfl h2
  have h2 : ‖eval x q - eval x q₀‖ < ‖q.coeff d‖ := by
    have e1 : eval x q - eval x q₀ =
        ∑ d' ∈ q.support, eval x (monomial d' (q.coeff d' - c d')) := by
      conv_lhs => rw [q.as_sum]
      rw [hq₀def, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [← map_sub, ← map_sub]
    rw [e1]
    exact norm_sum_lt_of_forall_lt _ _ hc fun d' _ => lt_of_le_of_lt (norm_eval_monomial_le hx _ _) (hcl d')
  exact le_norm_of_norm_sub_lt h1 h2

theorem isGaussOfRadiusOne_map_algEquiv {k : Type*} [Field k] [Algebra k Ω] {e : ℕ} {S : Set Ω} (h0 : (0 : Ω) ∈ S)
    {x : Fin e → Ω} (hx : ∀ i, ‖x i‖ ≤ 1) (hG : IsGaussOfRadiusOne S x) (h : Ω ≃ₐ[k] Ω) (hi : ∀ z, ‖h z‖ = ‖z‖)
    (hS : ∀ z ∈ S, ∀ ε : ℝ, 0 < ε → ∃ c ∈ S, ‖h.symm z - c‖ < ε) : IsGaussOfRadiusOne S (fun i => h (x i)) := by
  intro q hq d
  have hG' := isGaussOfRadiusOne_of_subset_closure h0 hx hG (T := h.symm '' S) (by rintro _ ⟨z, hz, rfl⟩; exact hS z hz)
  have hb := hG' (map (h.symm : Ω →+* Ω) q) (fun d' => by rw [coeff_map]; exact ⟨_, hq d', rfl⟩) d
  rw [coeff_map] at hb
  have e1 : eval (fun i => h (x i)) q = h (eval x (map (h.symm : Ω →+* Ω) q)) := by
    rw [eval_map]
    show _ = (h : Ω →+* Ω) (eval₂ (h.symm : Ω →+* Ω) x q)
    rw [eval₂_comp_left]
    have hc : (h : Ω →+* Ω).comp (h.symm : Ω →+* Ω) = RingHom.id Ω := by
      ext z
      simp
    rw [hc]
    rfl
  rw [e1, hi]
  have e2 : ‖(h.symm : Ω →+* Ω) (q.coeff d)‖ = ‖q.coeff d‖ := by
    show ‖h.symm (q.coeff d)‖ = _
    rw [← hi, AlgEquiv.apply_symm_apply]
  rw [← e2]
  exact hb

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
