import Desingularization.LogResolution.ContractionFlows.DeterminantNormBounds
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {R : Type u} [CommRing R] {n : ℕ} (p : ℕ) (i : Fin n)

noncomputable def substPowVar : Fin n → MvPowerSeries (Fin n) R := fun m => if m = i then X m ^ p else X m

noncomputable def substPowVarExponent (J : Fin n →₀ ℕ) : Fin n →₀ ℕ := J + Finsupp.single i ((p - 1) * J i)

variable {p i}

lemma substPowVarExponent_apply (hp : 1 ≤ p) (J : Fin n →₀ ℕ) (t : Fin n) :
    substPowVarExponent p i J t = if t = i then p * J i else J t := by
  classical
  simp only [substPowVarExponent, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · subst h2; have : p = (p - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

lemma substPowVarExponent_injective (hp : 1 ≤ p) : Function.Injective (substPowVarExponent (n := n) p i) := by
  intro J J' h
  ext t
  have := congrArg (fun K => K t) h
  simp only [substPowVarExponent_apply hp] at this
  by_cases ht : t = i
  · subst ht; simp only [if_pos rfl] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · simpa [if_neg ht] using this

lemma hasSubst_substPowVar (hp : 1 ≤ p) : HasSubst (substPowVar (R := R) p i) := by
  apply hasSubst_of_constantCoeff_zero
  intro m; simp only [substPowVar]; split_ifs
  · rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  · exact constantCoeff_X m

lemma constantCoeff_substPowVar (hp : 1 ≤ p) (m : Fin n) : constantCoeff (substPowVar (R := R) p i m) = 0 := by
  simp only [substPowVar]; split_ifs
  · rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  · exact constantCoeff_X m

lemma substPowVar_pow_eq_monomial (hp : 1 ≤ p) (s : Fin n) (e : ℕ) :
    substPowVar (R := R) p i s ^ e = monomial (Finsupp.single s (if s = i then p * e else e)) 1 := by
  simp only [substPowVar]; split_ifs
  · rw [← pow_mul, X_pow_eq]
  · rw [X_pow_eq]

lemma prod_substPowVar_pow_eq_monomial (hp : 1 ≤ p) (d : Fin n →₀ ℕ) :
    (d.prod fun s e => substPowVar (R := R) p i s ^ e) = monomial (substPowVarExponent p i d) 1 := by
  classical
  unfold Finsupp.prod
  simp_rw [substPowVar_pow_eq_monomial hp]
  rw [prod_monomial, Finset.prod_const_one]
  refine congrArg (fun J => monomial J (1 : R)) ?_
  ext t
  rw [Finsupp.finsetSum_apply, substPowVarExponent_apply hp]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_eq_single t]
  · by_cases ht : t = i
    · subst ht; simp
    · simp [ht]
  · intro b _ hb; rw [if_neg hb]
  · intro ht; rw [Finsupp.notMem_support_iff] at ht; simp [ht]

lemma coeff_substPowVarExponent_subst_substPowVar (hp : 1 ≤ p) (G : MvPowerSeries (Fin n) R) (J : Fin n →₀ ℕ) :
    coeff (substPowVarExponent p i J) (subst (substPowVar p i) G) = coeff J G := by
  classical
  rw [coeff_subst (hasSubst_substPowVar hp)]
  simp_rw [prod_substPowVar_pow_eq_monomial hp, coeff_monomial]
  rw [finsum_eq_single _ J]
  · simp
  · intro d hd; rw [if_neg, smul_zero]; intro h; exact hd (substPowVarExponent_injective hp h).symm

lemma coeff_subst_substPowVar_eq_zero_of_ne (hp : 1 ≤ p) (G : MvPowerSeries (Fin n) R) (K : Fin n →₀ ℕ)
    (hK : ∀ J, substPowVarExponent p i J ≠ K) : coeff K (subst (substPowVar (R := R) p i) G) = 0 := by
  classical
  rw [coeff_subst (hasSubst_substPowVar (R := R) hp)]
  simp_rw [prod_substPowVar_pow_eq_monomial hp, coeff_monomial]
  exact finsum_eq_zero_of_forall_eq_zero fun d => by rw [if_neg (Ne.symm (hK d)), smul_zero]

lemma substPowVarExponent_apply_self (hp : 1 ≤ p) (J : Fin n →₀ ℕ) : substPowVarExponent p i J i = p * J i := by
  rw [substPowVarExponent_apply hp, if_pos rfl]

lemma exists_substPowVarExponent_eq_of_dvd (hp : 1 ≤ p) (K : Fin n →₀ ℕ) (hK : p ∣ K i) : ∃ J, substPowVarExponent p i J = K := by
  classical
  refine ⟨K.update i (K i / p), ?_⟩
  ext t
  rw [substPowVarExponent_apply hp]
  by_cases ht : t = i
  · subst ht; rw [if_pos rfl, Finsupp.update_apply, if_pos rfl]; exact Nat.mul_div_cancel' hK
  · rw [if_neg ht, Finsupp.update_apply, if_neg ht]

lemma substPowVarExponent_ne_of_not_dvd (hp : 1 ≤ p) (K : Fin n →₀ ℕ) (hK : ¬ p ∣ K i) (J : Fin n →₀ ℕ) :
    substPowVarExponent p i J ≠ K := by
  intro h; apply hK; rw [← h, substPowVarExponent_apply_self hp]; exact dvd_mul_right p _

lemma substPowVarExponent_ne_single_one (hp : 2 ≤ p) (J : Fin n →₀ ℕ) : substPowVarExponent p i J ≠ Finsupp.single i 1 := by
  apply substPowVarExponent_ne_of_not_dvd (by omega)
  rw [Finsupp.single_eq_same]; intro h; exact absurd (Nat.le_of_dvd one_pos h) (by omega)

end

end Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution
