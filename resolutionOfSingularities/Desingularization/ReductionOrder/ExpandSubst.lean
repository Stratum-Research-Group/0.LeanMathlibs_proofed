import Desingularization.ReductionOrder.PowerSeriesOrder

open MvPowerSeries

namespace Desingularization.NilpotentDerivations.OrderFiltration

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ] (p : ℕ) (i : σ)

def expandWeight (s : σ) : ℕ := if s = i then p else 1

noncomputable def expandSubst : σ → MvPowerSeries σ R := fun s => X s ^ expandWeight p i s

noncomputable def expandExponent (d : σ →₀ ℕ) : σ →₀ ℕ := ∑ s, Finsupp.single s (expandWeight p i s * d s)

lemma expandExponent_apply (d : σ →₀ ℕ) (k : σ) : expandExponent p i d k = expandWeight p i k * d k := by
  simp [expandExponent, Finsupp.single_apply]

variable [hp : Fact p.Prime]

lemma expandWeight_pos (s : σ) : 0 < expandWeight p i s := by
  unfold expandWeight; split_ifs
  · exact hp.out.pos
  · exact Nat.one_pos

lemma expandExponent_injective : Function.Injective (expandExponent p i) := by
  intro d d' h
  ext k
  have := DFunLike.congr_fun h k
  rw [expandExponent_apply, expandExponent_apply] at this
  exact Nat.eq_of_mul_eq_mul_left (expandWeight_pos p i k) this

lemma prod_monomial_one (t : Finset σ) (m : σ → σ →₀ ℕ) :
    ∏ s ∈ t, (monomial (m s) (1 : R)) = monomial (∑ s ∈ t, m s) 1 := by
  induction t using Finset.induction_on with
  | empty => simp [monomial_zero_one]
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial,
      mul_one]

lemma hasOrderGE_one_expandSubst (s : σ) : HasOrderGE 1 (expandSubst (R := R) p i s) :=
  hasOrderGE_mono (expandWeight_pos p i s) (hasOrderGE_pow (hasOrderGE_X s) _)

lemma hasSubst_expandSubst : HasSubst (expandSubst (R := R) p i) := hasSubst_of_hasOrderGE_one (hasOrderGE_one_expandSubst p i)

lemma finsuppProd_expandSubst_pow (d : σ →₀ ℕ) :
    (d.prod fun s e => expandSubst (R := R) p i s ^ e) = monomial (expandExponent p i d) (1 : R) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have h : ∀ s e, (X s ^ expandWeight p i s : MvPowerSeries σ R) ^ e =
      monomial (Finsupp.single s (expandWeight p i s * e)) 1 := fun s e => by rw [← pow_mul, X_pow_eq]
  simp only [expandSubst, h]
  rw [prod_monomial_one]; simp only [expandExponent]

lemma coeff_expandExponent_subst_expandSubst (g : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff (expandExponent p i d) (subst (expandSubst (R := R) p i) g) = coeff d g := by
  rw [coeff_subst (hasSubst_expandSubst (R := R) p i)]
  simp only [finsuppProd_expandSubst_pow, coeff_monomial]
  rw [finsum_eq_single _ d]
  · simp
  · intro d' hd'
    rw [if_neg (fun h => hd' (expandExponent_injective p i h).symm), smul_zero]

lemma coeff_subst_expandSubst_of_ne (g : MvPowerSeries σ R) (e : σ →₀ ℕ) (he : ∀ d, expandExponent p i d ≠ e) :
    coeff e (subst (expandSubst (R := R) p i) g) = 0 := by
  rw [coeff_subst (hasSubst_expandSubst (R := R) p i)]
  simp only [finsuppProd_expandSubst_pow, coeff_monomial]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rw [if_neg (fun h => he d h.symm), smul_zero]

lemma eq_zero_of_subst_expandSubst_eq_zero (g : MvPowerSeries σ R) (hg : subst (expandSubst (R := R) p i) g = 0) : g = 0 := by
  ext d; rw [← coeff_expandExponent_subst_expandSubst p i, hg]; simp

lemma isUnit_natCast_of_not_dvd {O : Type*} [CommRing O] [CharP O p] (n : ℕ) (hn : ¬ p ∣ n) :
    IsUnit (n : O) := by
  have h1 : (n : ZMod p) ≠ 0 := (CharP.cast_eq_zero_iff (ZMod p) p n).not.mpr hn
  have := (Ne.isUnit h1).map (ZMod.castHom (dvd_refl p) O)
  simpa using this

noncomputable def expandPreimage (f : MvPowerSeries σ R) : MvPowerSeries σ R := fun d => coeff (expandExponent p i d) f

lemma coeff_expandPreimage (f : MvPowerSeries σ R) (d : σ →₀ ℕ) : coeff d (expandPreimage p i f) = coeff (expandExponent p i d) f := by
  rw [coeff_apply (expandPreimage p i f)]; unfold expandPreimage; rfl

variable [CharP R p]

lemma exists_eq_subst_expandSubst_of_pderiv_eq_zero (f : MvPowerSeries σ R) (hf : MvPowerSeries.pderiv (R := R) i f = 0) :
    ∃ g : MvPowerSeries σ R, f = subst (expandSubst (R := R) p i) g := by
  refine ⟨expandPreimage p i f, ?_⟩
  ext e
  by_cases he : ∃ d, expandExponent p i d = e
  · obtain ⟨d, rfl⟩ := he
    rw [coeff_expandExponent_subst_expandSubst, coeff_expandPreimage]
  · push Not at he
    rw [coeff_subst_expandSubst_of_ne p i _ e he]
    have hpi : ¬ p ∣ e i := by
      rintro ⟨m, hm⟩
      apply he (Finsupp.update e i m)
      ext k
      rw [expandExponent_apply]
      by_cases hk : k = i
      · subst hk; simp [expandWeight, hm]
      · simp [expandWeight, hk, Finsupp.update_apply]
    have hpos : 0 < e i := Nat.pos_of_ne_zero (fun h => hpi (h ▸ dvd_zero p))
    set e' := e - Finsupp.single i 1 with he'def
    have h1 : e' i + 1 = e i := by simp [e']; omega
    have he' : e' + Finsupp.single i 1 = e := by
      ext k
      by_cases hk : k = i
      · subst hk; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; exact h1
      · simp [e', Finsupp.single_apply, Ne.symm hk]
    have := congrArg (coeff e') hf
    rw [coeff_pderiv, he', map_zero] at this
    have hu : IsUnit ((e' i : R) + 1) := by
      rw [show ((e' i : R) + 1) = ((e' i + 1 : ℕ) : R) by push_cast; ring, h1]
      exact isUnit_natCast_of_not_dvd p _ hpi
    exact hu.mul_left_eq_zero.mp this

lemma pderiv_subst_expandSubst (g : MvPowerSeries σ R) : MvPowerSeries.pderiv (R := R) i (subst (expandSubst (R := R) p i) g) = 0 := by
  let Φ := substAlgHom (R := R) (hasSubst_expandSubst (R := R) p i)
  let E : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R := (MvPowerSeries.pderiv (R := R) i).toLinearMap ∘ₗ Φ.toLinearMap
  have hE : ∀ f g, E (f * g) = Φ f * E g + Φ g * E f := by
    intro f g
    simp only [E, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  have hX : ∀ k, E (X k) = 0 := by
    intro k
    simp only [E, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Derivation.coeFn_coe, Φ, substAlgHom_X]
    simp only [expandSubst, Derivation.leibniz_pow]
    by_cases hk : k = i
    · subst hk
      simp only [expandWeight, if_true]
      rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero R p, zero_smul]
    · rw [pderiv_X_of_ne hk, smul_zero, smul_zero]
  have hΦ : ∀ k, HasOrderGE 1 (Φ (X k)) := fun k => by
    simp only [Φ, substAlgHom_X]; exact hasOrderGE_one_expandSubst p i k
  have := eq_zero_of_isDerivation_of_map_X_eq_zero Φ hΦ E hE hX g
  simpa [E, Φ, substAlgHom_apply] using this

end Desingularization.NilpotentDerivations.OrderFiltration
