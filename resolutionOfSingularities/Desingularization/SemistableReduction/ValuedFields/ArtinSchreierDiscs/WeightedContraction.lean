import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.HigherOrderTerms
open MvPowerSeries

namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HigherOrderTerms

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ] (p : ℕ) (i : σ)

def weight (s : σ) : ℕ := if s = i then p else 1

noncomputable def nilpotentMap : σ → MvPowerSeries σ R := fun s => X s ^ weight p i s

noncomputable def scaling (d : σ →₀ ℕ) : σ →₀ ℕ := ∑ s, Finsupp.single s (weight p i s * d s)

lemma scale_apply (d : σ →₀ ℕ) (k : σ) : scaling p i d k = weight p i k * d k := by
  simp [scaling, Finsupp.single_apply]

variable [hp : Fact p.Prime]

lemma weight_pos (s : σ) : 0 < weight p i s := by
  unfold weight
  split_ifs
  · exact hp.out.pos
  · exact Nat.one_pos

lemma scale_injective : Function.Injective (scaling p i) := by
  intro d d' h
  ext k
  have hk := DFunLike.congr_fun h k
  rw [scale_apply, scale_apply] at hk
  exact Nat.eq_of_mul_eq_mul_left (weight_pos p i k) hk

lemma prod_monomial (t : Finset σ) (m : σ → σ →₀ ℕ) :
    ∏ s ∈ t, (monomial (m s) (1 : R)) = monomial (∑ s ∈ t, m s) 1 := by
  induction t using Finset.induction_on with
  | empty => simp [monomial_zero_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, mul_one]

lemma subst_higherOrder (s : σ) : higherOrderTerms 1 (nilpotentMap (R := R) p i s) :=
  isHigherOrder_mono (weight_pos p i s) (isHigherOrder_pow (isHigherOrder_X s) _)

lemma hasSubst : HasSubst (nilpotentMap (R := R) p i) := hasSubst_of_isHigherOrder (subst_higherOrder p i)

lemma prod_subst (d : σ →₀ ℕ) :
    (d.prod fun s e => nilpotentMap (R := R) p i s ^ e) = monomial (scaling p i d) (1 : R) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have h : ∀ s e, (X s ^ weight p i s : MvPowerSeries σ R) ^ e =
      monomial (Finsupp.single s (weight p i s * e)) 1 := fun s e => by
    rw [← pow_mul, X_pow_eq]
  simp only [nilpotentMap, h]
  rw [prod_monomial]
  simp only [scaling]

lemma coeff_subst_eq_scale (g : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff (scaling p i d) (subst (nilpotentMap (R := R) p i) g) = coeff d g := by
  rw [coeff_subst (hasSubst (R := R) p i)]
  simp only [prod_subst, coeff_monomial]
  rw [finsum_eq_single _ d]
  · simp
  · intro d' hd'
    rw [if_neg (fun h => hd' (scale_injective p i h).symm), smul_zero]

lemma coeff_subst_of_ne (g : MvPowerSeries σ R) (e : σ →₀ ℕ) (he : ∀ d, scaling p i d ≠ e) :
    coeff e (subst (nilpotentMap (R := R) p i) g) = 0 := by
  rw [coeff_subst (hasSubst (R := R) p i)]
  simp only [prod_subst, coeff_monomial]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rw [if_neg (fun h => he d h.symm), smul_zero]

lemma subst_injective (g : MvPowerSeries σ R) (hg : subst (nilpotentMap (R := R) p i) g = 0) : g = 0 := by
  ext d
  rw [← coeff_subst_eq_scale p i, hg]
  simp

lemma isUnit_natCast {O : Type*} [CommRing O] [CharP O p] (n : ℕ) (hn : ¬ p ∣ n) :
    IsUnit (n : O) := by
  have h1 : (n : ZMod p) ≠ 0 := (CharP.cast_eq_zero_iff (ZMod p) p n).not.mpr hn
  have h2 := (Ne.isUnit h1).map (ZMod.castHom (dvd_refl p) O)
  simpa using h2

noncomputable def contraction (f : MvPowerSeries σ R) : MvPowerSeries σ R := fun d => coeff (scaling p i d) f

lemma coeff_contraction (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (contraction p i f) = coeff (scaling p i d) f := by
  rw [coeff_apply (contraction p i f)]
  unfold contraction
  rfl

variable [CharP R p]

lemma ker_pderiv (f : MvPowerSeries σ R) (hf : MvPowerSeries.pderiv (R := R) i f = 0) :
    ∃ g : MvPowerSeries σ R, f = subst (nilpotentMap (R := R) p i) g := by
  refine ⟨contraction p i f, ?_⟩
  ext e
  by_cases he : ∃ d, scaling p i d = e
  · obtain ⟨d, rfl⟩ := he
    rw [coeff_subst_eq_scale, coeff_contraction]
  · push Not at he
    rw [coeff_subst_of_ne p i _ e he]
    have hpi : ¬ p ∣ e i := by
      rintro ⟨m, hm⟩
      apply he (Finsupp.update e i m)
      ext k
      rw [scale_apply]
      by_cases hk : k = i
      · subst hk
        simp [weight, hm]
      · simp [weight, hk, Finsupp.update_apply]
    have hpos : 0 < e i := Nat.pos_of_ne_zero (fun h => hpi (h ▸ dvd_zero p))
    set e' := e - Finsupp.single i 1 with he'def
    have h1 : e' i + 1 = e i := by
      simp [e']
      omega
    have he' : e' + Finsupp.single i 1 = e := by
      ext k
      by_cases hk : k = i
      · subst hk
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        exact h1
      · simp [e', Finsupp.single_apply, Ne.symm hk]
    have hc := congrArg (coeff e') hf
    rw [coeff_pderiv, he', map_zero] at hc
    have hu : IsUnit ((e' i : R) + 1) := by
      rw [show ((e' i : R) + 1) = ((e' i + 1 : ℕ) : R) by push_cast; ring, h1]
      exact isUnit_natCast p _ hpi
    exact hu.mul_left_eq_zero.mp hc

lemma pderiv_subst (g : MvPowerSeries σ R) :
    MvPowerSeries.pderiv (R := R) i (subst (nilpotentMap (R := R) p i) g) = 0 := by
  let Φ := substAlgHom (R := R) (hasSubst (R := R) p i)
  let E : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
    (MvPowerSeries.pderiv (R := R) i).toLinearMap ∘ₗ Φ.toLinearMap
  have hE : ∀ f g, E (f * g) = Φ f * E g + Φ g * E f := by
    intro f g
    simp only [E, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  have hX : ∀ k, E (X k) = 0 := by
    intro k
    simp only [E, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Derivation.coeFn_coe, Φ, substAlgHom_X]
    simp only [nilpotentMap, Derivation.leibniz_pow]
    by_cases hk : k = i
    · subst hk
      simp only [weight, if_true]
      rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero R p, zero_smul]
    · rw [pderiv_X_of_ne hk, smul_zero, smul_zero]
  have hΦ : ∀ k, higherOrderTerms 1 (Φ (X k)) := fun k => by
    simp only [Φ, substAlgHom_X]
    exact subst_higherOrder p i k
  have key := deriv_ext Φ hΦ E hE hX g
  simpa [E, Φ, substAlgHom_apply] using key

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HigherOrderTerms
