import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.WeightedGaussNorm
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GroupLawOfTranslates
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInSubring
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def mixedFormalGroupLaw {σ : Type} (ε : σ → Bool) (T : K) : σ → MvPowerSeries (σ ⊕ σ) K := fun i =>
  X (Sum.inl i) + X (Sum.inr i) + (if ε i then C T * X (Sum.inl i) * X (Sum.inr i) else 0)

theorem constantCoeff_mixedFormalGroupLaw {σ : Type} (ε : σ → Bool) (T : K) (i : σ) : constantCoeff (mixedFormalGroupLaw ε T i) = 0 := by
  simp only [mixedFormalGroupLaw]; split_ifs <;> simp

theorem compExpansion_eq_subst_mixedFormalGroupLaw (hA : PowerSeriesMapProperties k) {σ ι : Type} [Finite σ] (τ : PowerSeriesHom k K σ) (h0 : IsConstantCoeffSection τ) (x : σ → K) (ε : σ → Bool)
    (T : K) (v : ι → K) (hT : τ T = C T) (hsep : GeneratesOverPthPowers k (Sum.elim x v)) (htr : Translates τ x ε X T)
    (hv : ∀ b, τ (v b) = C (v b)) : ∀ f, compExpansion τ τ f = subst (mixedFormalGroupLaw ε T) (τ f) := by
  classical
  set L : σ → MvPowerSeries (σ ⊕ σ) K := mixedFormalGroupLaw ε T with hLdef
  have hL : ∀ i, constantCoeff (L i) = 0 := constantCoeff_mixedFormalGroupLaw ε T
  have hLs : HasSubst L := hasSubst_of_constantCoeff_zero hL
  obtain ⟨τd, hτd⟩ := hA.exists_powerSeriesHom_compose τ τ
  have key : τd = substAlgHomComp L hL τ := by
    refine ext_of_generatesOverPthPowers (Sum.elim x v) _ _ hsep (fun f => ?_) (fun j => ?_)
    · rw [substAlgHomComp_apply, constantCoeff_subst_of_constantCoeff_eq_zero L hL, h0, hτd]; exact hA.dbl_move h0 h0 f
    rw [hτd, substAlgHomComp_apply]
    rcases j with i | b
    · simp only [Sum.elim_inl]
      set s : σ →₀ ℕ := Finsupp.single i 1
      have hs : s ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have h1 : subst L (1 : MvPowerSeries σ K) = 1 := by
        rw [← substAlgHom_apply hLs, map_one]
      cases he : ε i
      · have hx : τ (x i) = monomial 0 (x i) + monomial s T := by
          rw [htr i, he, monomial_zero_eq_C_apply, C_mul_X_eq_monomial]; rfl
        have hR : subst L (τ (x i)) = monomial ((sumFinsuppEquiv _).symm (0, 0)) (x i) +
            monomial ((sumFinsuppEquiv _).symm (s, 0)) T + monomial ((sumFinsuppEquiv _).symm (0, s)) T := by
          rw [monomial_sumFinsuppEquiv_symm_zero_zero, monomial_sumFinsuppEquiv_symm_single_zero, monomial_sumFinsuppEquiv_symm_zero_single, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, mixedFormalGroupLaw, he]; ring
        refine ext_sumFinsuppEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquiv_symm_compExpansion, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial,
          coeff_sumFinsuppEquiv_symm_monomial]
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
        have hR : subst L (τ (x i)) = monomial ((sumFinsuppEquiv _).symm (0, 0)) (x i) +
            monomial ((sumFinsuppEquiv _).symm (s, 0)) (x i * T) + monomial ((sumFinsuppEquiv _).symm (0, s)) (x i * T) +
            monomial ((sumFinsuppEquiv _).symm (s, s)) (x i * T * T) := by
          rw [monomial_sumFinsuppEquiv_symm_zero_zero, monomial_sumFinsuppEquiv_symm_single_zero, monomial_sumFinsuppEquiv_symm_zero_single, monomial_sumFinsuppEquiv_symm_single_single, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, mixedFormalGroupLaw, he, h1]; ring
        refine ext_sumFinsuppEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquiv_symm_compExpansion, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, map_add, coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial,
          coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial]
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
      refine ext_sumFinsuppEquiv_symm fun a b' => ?_
      rw [coeff_sumFinsuppEquiv_symm_compExpansion, ← monomial_sumFinsuppEquiv_symm_zero_zero, coeff_sumFinsuppEquiv_symm_monomial, hv b, coeff_C]
      by_cases hb : b' = 0
      · subst hb; rw [if_pos rfl, hv b, coeff_C]; simp
      · rw [if_neg hb, map_zero, map_zero]; simp [hb]
  intro f
  rw [← hτd, key, substAlgHomComp_apply]

section
variable {σ : Type}

theorem toFun_le_one_of_mem_bot (w : SeminormPoint k K) {c : K} (hc : c ∈ (⊥ : Subring K)) : w.v c ≤ 1 := by
  obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hc
  have : ((n : ℤ) : K) = algebraMap k K (n : k) := by simp
  rw [this]; exact w.triv _

theorem mem_of_mem_bot (R : Subalgebra k K) {c : K} (hc : c ∈ (⊥ : Subring K)) : c ∈ R := by
  obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hc
  have : ((n : ℤ) : K) = algebraMap k K (n : k) := by simp
  rw [this]; exact R.algebraMap_mem _

theorem mixedFormalGroupLaw_one_mem_coeffsInSubring (ε : σ → Bool) (i : σ) : mixedFormalGroupLaw ε (1 : K) i ∈ coeffsInSubring (⊥ : Subring K) (σ ⊕ σ) := by
  simp only [mixedFormalGroupLaw]
  refine Subring.add_mem _ (Subring.add_mem _ (X_mem_coeffsInSubring _ _) (X_mem_coeffsInSubring _ _)) ?_
  split_ifs
  · rw [map_one, one_mul]; exact Subring.mul_mem _ (X_mem_coeffsInSubring _ _) (X_mem_coeffsInSubring _ _)
  · exact Subring.zero_mem _

theorem degree_sumFinsuppEquiv_symm [Finite σ] (a b : σ →₀ ℕ) : ((sumFinsuppEquiv σ).symm (a, b)).degree = a.degree + b.degree := by
  classical
  have := Fintype.ofFinite σ
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp

theorem coeff_subst_mixedFormalGroupLaw_le_weightedGaussNorm_max (w : SeminormPoint k K) {R : Subalgebra k K} (hw : w.HasCenterOn R) [Finite σ] (ε : σ → Bool)
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F) {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr0' : 0 ≤ r')
    (hr1' : r' ≤ 1) (a b : σ →₀ ℕ) :
    w.v (coeff ((sumFinsuppEquiv σ).symm (a, b)) (subst (mixedFormalGroupLaw ε (1 : K)) F)) * (r ^ a.degree * r' ^ b.degree) ≤
      weightedGaussNorm w.v (max r r') F := by
  classical
  have h := GaussNorms.isNonarchimedeanMulSeminorm_toFun hw
  set m := max r r' with hmdef
  have hm0 : 0 ≤ m := le_max_of_le_left hr0
  have hm1 : m ≤ 1 := max_le hr1 hr1'
  set d := (sumFinsuppEquiv σ).symm (a, b) with hd
  have hwt : r ^ a.degree * r' ^ b.degree ≤ m ^ d.degree := by
    rw [hd, degree_sumFinsuppEquiv_symm, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hr0 (le_max_left _ _) _) (pow_le_pow_left₀ hr0' (le_max_right _ _) _)
      (pow_nonneg hr0' _) (pow_nonneg hm0 _)
  have hA := weightedGaussNorm_nonneg h hF hm0 hm1
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_mixedFormalGroupLaw ε (1 : K))
  rcases (mul_nonneg (pow_nonneg hr0 a.degree) (pow_nonneg hr0' b.degree)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hA
  rw [← le_div_iff₀ hpos, coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs F d)]
  have hcb : ∀ e : σ →₀ ℕ, coeff d (e.prod fun s n => mixedFormalGroupLaw ε (1 : K) s ^ n) ∈ (⊥ : Subring K) :=
    fun e => prod_pow_mem_coeffsInSubring _ _ (mixedFormalGroupLaw_one_mem_coeffsInSubring ε) e d
  refine (GaussNorms.sum_mem_and_apply_sum_le h _ _ (div_nonneg hA hpos.le) (fun e _ => ?_) (fun e _ => ?_)).2
  · rw [smul_eq_mul]; exact R.mul_mem (hF e) (mem_of_mem_bot R (hcb e))
  · rw [smul_eq_mul, le_div_iff₀ hpos]
    by_cases hdeg : d.degree < e.degree
    · have : coeff d (e.prod fun s n => mixedFormalGroupLaw ε (1 : K) s ^ n) = 0 := coeffsVanishBelow_degree_prod_pow _ (constantCoeff_mixedFormalGroupLaw ε 1) e d hdeg
      rw [this, mul_zero, h.zero, zero_mul]; exact hA
    · rw [not_lt] at hdeg
      rw [h.mul _ (hF e) _ (mem_of_mem_bot R (hcb e))]
      calc w.v (coeff e F) * w.v (coeff d (e.prod fun s n => mixedFormalGroupLaw ε (1 : K) s ^ n)) *
            (r ^ a.degree * r' ^ b.degree) ≤ w.v (coeff e F) * 1 * m ^ e.degree :=
          mul_le_mul (mul_le_mul_of_nonneg_left (toFun_le_one_of_mem_bot w (hcb e)) (h.nonneg _))
            (hwt.trans (pow_le_pow_of_le_one hm0 hm1 hdeg)) hpos.le (by rw [mul_one]; exact h.nonneg _)
        _ ≤ weightedGaussNorm w.v m F := by rw [mul_one]; exact coeff_mul_pow_degree_le_weightedGaussNorm h hF hm0 hm1 e

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm
