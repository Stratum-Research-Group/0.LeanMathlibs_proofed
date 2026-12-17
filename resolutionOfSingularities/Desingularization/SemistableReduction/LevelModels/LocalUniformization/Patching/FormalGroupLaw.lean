import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.WeightedGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GroupLawSeparablyGenerated
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientSubring
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FormalGroupLawGaussNorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationGroupLaw Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable def formalGroupLaw {σ : Type} (ε : σ → Bool) (T : K) : σ → MvPowerSeries (σ ⊕ σ) K := fun i =>
  X (Sum.inl i) + X (Sum.inr i) + (if ε i then C T * X (Sum.inl i) * X (Sum.inr i) else 0)

theorem constantCoeff_formalGroupLaw {σ : Type} (ε : σ → Bool) (T : K) (i : σ) : constantCoeff (formalGroupLaw ε T i) = 0 := by
  simp only [formalGroupLaw]; split_ifs <;> simp

theorem composeExpansions_eq_subst_formalGroupLaw (hA : CoeffSpanProperties vk) {σ ι : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) (h0 : IsDeformationMap τ) (x : σ → K) (ε : σ → Bool)
    (T : K) (v : ι → K) (hT : τ T = C T) (hsep : IsSeparablyGenerated vk (Sum.elim x v)) (htr : IsTranslationBy τ x ε X T)
    (hv : ∀ b, τ (v b) = C (v b)) : ∀ f, composeExpansions τ τ f = subst (formalGroupLaw ε T) (τ f) := by
  classical
  set L : σ → MvPowerSeries (σ ⊕ σ) K := formalGroupLaw ε T with hLdef
  have hL : ∀ i, constantCoeff (L i) = 0 := constantCoeff_formalGroupLaw ε T
  have hLs : HasSubst L := hasSubst_of_constantCoeff_zero hL
  obtain ⟨τd, hτd⟩ := hA.exists_powerSeriesHom_compose τ τ
  have key : τd = substCompAlgHom L hL τ := by
    refine eq_of_constantCoeff_eq_of_isSeparablyGenerated (Sum.elim x v) _ _ hsep (fun f => ?_) (fun j => ?_)
    · rw [substCompAlgHom_apply, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationGroupLaw.constantCoeff_subst L hL, h0, hτd]; exact hA.dbl_move h0 h0 f
    rw [hτd, substCompAlgHom_apply]
    rcases j with i | b
    · simp only [Sum.elim_inl]
      set s : σ →₀ ℕ := Finsupp.single i 1
      have hs : s ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have h1 : subst L (1 : MvPowerSeries σ K) = 1 := by
        rw [← substAlgHom_apply hLs, map_one]
      cases he : ε i
      · have hx : τ (x i) = monomial 0 (x i) + monomial s T := by
          rw [htr i, he, monomial_zero_eq_C_apply, C_mul_X_eq_monomial]; rfl
        have hR : subst L (τ (x i)) = monomial ((sumExponentEquiv _).symm (0, 0)) (x i) +
            monomial ((sumExponentEquiv _).symm (s, 0)) T + monomial ((sumExponentEquiv _).symm (0, s)) T := by
          rw [monomial_zero_zero_eq_C, monomial_single_zero_eq_C_mul_X_inl, monomial_zero_single_eq_C_mul_X_inr, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, formalGroupLaw, he]; ring
        refine ext_sumExponentEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquivProdFinsupp_symm_composeExpansions, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, coeff_sumExponentEquiv_symm_monomial, coeff_sumExponentEquiv_symm_monomial,
          coeff_sumExponentEquiv_symm_monomial]
        by_cases hb0 : b = 0
        · subst hb0; rw [if_pos rfl, hx, coeff_monomial_zero_add_monomial a s hs]
          by_cases ha0 : a = 0
          · subst ha0; simp [Ne.symm hs]
          · by_cases has : a = s <;> simp [ha0, has, hs, Ne.symm hs]
        · by_cases hbs : b = s
          · subst hbs; rw [if_neg hb0, if_pos rfl, hT, coeff_C]
            by_cases ha0 : a = 0 <;> simp [ha0, hb0]
          · rw [if_neg hb0, if_neg hbs, map_zero, map_zero]; simp [hb0, hbs]
      · have hx : τ (x i) = monomial 0 (x i) + monomial s (x i * T) := by
          rw [htr i, he, monomial_zero_eq_C_apply, C_mul_X_eq_monomial, ← C_mul_X_eq_monomial, ← C_mul_X_eq_monomial]
          simp only [if_true, map_mul]; ring
        have hR : subst L (τ (x i)) = monomial ((sumExponentEquiv _).symm (0, 0)) (x i) +
            monomial ((sumExponentEquiv _).symm (s, 0)) (x i * T) + monomial ((sumExponentEquiv _).symm (0, s)) (x i * T) +
            monomial ((sumExponentEquiv _).symm (s, s)) (x i * T * T) := by
          rw [monomial_zero_zero_eq_C, monomial_single_zero_eq_C_mul_X_inl, monomial_zero_single_eq_C_mul_X_inr, monomial_single_single_eq_C_mul_X_mul_X, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, formalGroupLaw, he, h1]; ring
        refine ext_sumExponentEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquivProdFinsupp_symm_composeExpansions, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, map_add, coeff_sumExponentEquiv_symm_monomial, coeff_sumExponentEquiv_symm_monomial,
          coeff_sumExponentEquiv_symm_monomial, coeff_sumExponentEquiv_symm_monomial]
        by_cases hb0 : b = 0
        · subst hb0; rw [if_pos rfl, hx, coeff_monomial_zero_add_monomial a s hs]
          by_cases ha0 : a = 0
          · subst ha0; simp [Ne.symm hs]
          · by_cases has : a = s <;> simp [ha0, has, hs, Ne.symm hs]
        · by_cases hbs : b = s
          · subst hbs; rw [if_neg hb0, if_pos rfl, map_mul, hT, coeff_mul_C, hx, coeff_monomial_zero_add_monomial a _ hs]
            by_cases ha0 : a = 0
            · subst ha0; simp [hb0, Ne.symm hs]
            · by_cases has : a = s <;> simp [ha0, has, hb0, hs, Ne.symm hs]
          · rw [if_neg hb0, if_neg hbs, map_zero, map_zero]; simp [hb0, hbs]
    · simp only [Sum.elim_inr, hv b, subst_C]
      refine ext_sumExponentEquiv_symm fun a b' => ?_
      rw [coeff_sumFinsuppEquivProdFinsupp_symm_composeExpansions, ← monomial_zero_zero_eq_C, coeff_sumExponentEquiv_symm_monomial, hv b, coeff_C]
      by_cases hb : b' = 0
      · subst hb; rw [if_pos rfl, hv b, coeff_C]; simp
      · rw [if_neg hb, map_zero, map_zero]; simp [hb]
  intro f
  rw [← hτd, key, substCompAlgHom_apply]

section
variable {σ : Type}

theorem seminormPoint_le_one_of_mem_bot (w : SeminormPoint vk K) {c : K} (hc : c ∈ (⊥ : Subring K)) : w.v c ≤ 1 := by
  obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hc
  have : ((n : ℤ) : K) = algebraMap k K (n : k) := by simp
  rw [this]
  rcases w.triv with h | h
  · rw [h]
    have h1 : ((n : vk.integer) : k) ∈ vk.integer := (n : vk.integer).2
    rw [Valuation.mem_integer_iff] at h1
    push_cast at h1
    exact_mod_cast h1
  · by_cases hn : (n : k) = 0
    · rw [hn, map_zero]
      have h0 := w.mul 0 (zero_mem _) 0 (zero_mem _)
      rw [mul_zero] at h0
      nlinarith [w.nonneg 0]
    · rw [h _ hn]

theorem mem_of_mem_bot (R : Subalgebra vk.integer K) {c : K} (hc : c ∈ (⊥ : Subring K)) : c ∈ R := by
  obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hc
  exact intCast_mem R n

theorem formalGroupLaw_mem_coeffSubring (ε : σ → Bool) (i : σ) : formalGroupLaw ε (1 : K) i ∈ coeffSubring (⊥ : Subring K) (σ ⊕ σ) := by
  simp only [formalGroupLaw]
  refine Subring.add_mem _ (Subring.add_mem _ (X_mem_coeffSubring _ _) (X_mem_coeffSubring _ _)) ?_
  split_ifs
  · rw [map_one, one_mul]; exact Subring.mul_mem _ (X_mem_coeffSubring _ _) (X_mem_coeffSubring _ _)
  · exact Subring.zero_mem _

theorem degree_sumExponentEquiv_symm [Finite σ] (a b : σ →₀ ℕ) : ((sumExponentEquiv σ).symm (a, b)).degree = a.degree + b.degree := by
  classical
  have := Fintype.ofFinite σ
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp

theorem coeff_subst_formalGroupLaw_mul_le_weightedGaussNorm (w : SeminormPoint vk K) {R : Subalgebra vk.integer K} (hw : w.HasCenter R) [Finite σ] (ε : σ → Bool)
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F) {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr0' : 0 ≤ r')
    (hr1' : r' ≤ 1) (a b : σ →₀ ℕ) :
    w.v (coeff ((sumExponentEquiv σ).symm (a, b)) (subst (formalGroupLaw ε (1 : K)) F)) * (r ^ a.degree * r' ^ b.degree) ≤
      weightedGaussNorm w.v (max r r') F := by
  classical
  have h := GaussNormMultiplicativity.isBoundedMulSeminorm_toFun_of_hasCenter hw
  set m := max r r' with hmdef
  have hm0 : 0 ≤ m := le_max_of_le_left hr0
  have hm1 : m ≤ 1 := max_le hr1 hr1'
  set d := (sumExponentEquiv σ).symm (a, b) with hd
  have hwt : r ^ a.degree * r' ^ b.degree ≤ m ^ d.degree := by
    rw [hd, degree_sumExponentEquiv_symm, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hr0 (le_max_left _ _) _) (pow_le_pow_left₀ hr0' (le_max_right _ _) _)
      (pow_nonneg hr0' _) (pow_nonneg hm0 _)
  have hA := weightedGaussNorm_nonneg h hF hm0 hm1
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_formalGroupLaw ε (1 : K))
  rcases (mul_nonneg (pow_nonneg hr0 a.degree) (pow_nonneg hr0' b.degree)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hA
  rw [← le_div_iff₀ hpos, coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs F d)]
  have hcb : ∀ e : σ →₀ ℕ, coeff d (e.prod fun s n => formalGroupLaw ε (1 : K) s ^ n) ∈ (⊥ : Subring K) :=
    fun e => finsuppProd_pow_mem_coeffSubring _ _ (formalGroupLaw_mem_coeffSubring ε) e d
  refine (GaussNormMultiplicativity.sum_mem_and_map_sum_le h _ _ (div_nonneg hA hpos.le) (fun e _ => ?_) (fun e _ => ?_)).2
  · rw [smul_eq_mul]; exact R.mul_mem (hF e) (mem_of_mem_bot R (hcb e))
  · rw [smul_eq_mul, le_div_iff₀ hpos]
    by_cases hdeg : d.degree < e.degree
    · have : coeff d (e.prod fun s n => formalGroupLaw ε (1 : K) s ^ n) = 0 := vanishesBelowDegree_finsuppProd_pow _ (constantCoeff_formalGroupLaw ε 1) e d hdeg
      rw [this, mul_zero, h.zero, zero_mul]; exact hA
    · rw [not_lt] at hdeg
      rw [h.mul _ (hF e) _ (mem_of_mem_bot R (hcb e))]
      calc w.v (coeff e F) * w.v (coeff d (e.prod fun s n => formalGroupLaw ε (1 : K) s ^ n)) *
            (r ^ a.degree * r' ^ b.degree) ≤ w.v (coeff e F) * 1 * m ^ e.degree :=
          mul_le_mul (mul_le_mul_of_nonneg_left (seminormPoint_le_one_of_mem_bot w (hcb e)) (h.nonneg _))
            (hwt.trans (pow_le_pow_of_le_one hm0 hm1 hdeg)) hpos.le (by rw [mul_one]; exact h.nonneg _)
        _ ≤ weightedGaussNorm w.v m F := by rw [mul_one]; exact coeff_mul_pow_le_weightedGaussNorm h hF hm0 hm1 e

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FormalGroupLawGaussNorm
