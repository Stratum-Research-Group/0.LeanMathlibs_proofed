import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AbhyankarInequality.DerivationBounds
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.DerivationExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

section
variable (C F : IntermediateField k Ω) (hCF : C ≤ F) (D : Derivation k F Ω) (S : F)
  (hDC : ∀ a : F, (a : Ω) ∈ C → D a = 0)
include hCF hDC

theorem derivation_apply_eq_aeval_derivative_mul (P : Polynomial C) (x : F) (hx : (x : Ω) = aeval (S : Ω) P) :
    D x = aeval (S : Ω) (derivative P) * D S := by
  induction P using Polynomial.induction_on' generalizing x with
  | add p q hp hq =>
    let x₁ : F := ⟨aeval (S : Ω) p, aeval_mem_of_le C F hCF S S.2 p⟩
    let x₂ : F := ⟨aeval (S : Ω) q, aeval_mem_of_le C F hCF S S.2 q⟩
    have : x = x₁ + x₂ := Subtype.ext (by rw [hx, map_add]; rfl)
    rw [this, map_add, hp x₁ rfl, hq x₂ rfl, derivative_add, map_add, add_mul]
  | monomial n c =>
    let c' : F := ⟨c, hCF c.2⟩
    have : x = c' * S ^ n := Subtype.ext (by rw [hx, aeval_monomial]; rfl)
    rw [this, D.leibniz, D.leibniz_pow, hDC c' c.2, smul_zero, add_zero, derivative_monomial,
      aeval_monomial]
    rcases n with _ | n
    · simp
    · simp only [nsmul_eq_mul]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
      push_cast
      ring

theorem exists_derivation_apply_eq_mul (a : F) (ha : (a : Ω) ∈ C ⊔ k⟮(S : Ω)⟯) :
    ∃ r ∈ C ⊔ k⟮(S : Ω)⟯, D a = r * D S := by
  set K := C ⊔ k⟮(S : Ω)⟯
  have hCK : C ≤ K := le_sup_left
  have hSK : (S : Ω) ∈ K := (le_sup_right : k⟮(S : Ω)⟯ ≤ K) (mem_adjoin_simple_self k _)
  obtain ⟨P, Q, hPQ⟩ := exists_eq_div_of_mem_sup_adjoin C S a ha
  by_cases hq : aeval (S : Ω) Q = 0
  · refine ⟨0, zero_mem _, ?_⟩
    have : a = 0 := Subtype.ext (by rw [hPQ, hq, div_zero]; rfl)
    rw [this]; simp
  let pF : F := ⟨aeval (S : Ω) P, aeval_mem_of_le C F hCF S S.2 P⟩
  let qF : F := ⟨aeval (S : Ω) Q, aeval_mem_of_le C F hCF S S.2 Q⟩
  have hapq : a * qF = pF := Subtype.ext (by
    simp only [MulMemClass.coe_mul, pF, qF]; rw [hPQ]; field_simp)
  have e := congrArg D hapq
  rw [D.leibniz, derivation_apply_eq_aeval_derivative_mul C F hCF D S hDC Q qF rfl, derivation_apply_eq_aeval_derivative_mul C F hCF D S hDC P pF rfl] at e
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at e
  refine ⟨(aeval (S : Ω) (derivative P) - a * aeval (S : Ω) (derivative Q)) / aeval (S : Ω) Q,
    div_mem (sub_mem (aeval_mem_of_le C K hCK _ hSK _) (mul_mem ha (aeval_mem_of_le C K hCK _ hSK _)))
      (aeval_mem_of_le C K hCK _ hSK _), ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hq]
  simp only [qF] at e
  linear_combination e

theorem exists_eq_pow_of_derivation_eq_zero (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed C] (a : F)
    (ha : (a : Ω) ∈ C ⊔ k⟮(S : Ω)⟯) (hDa : D a = 0) (hDS : D S ≠ 0) :
    ∃ b ∈ C ⊔ k⟮(S : Ω)⟯, (a : Ω) = b ^ p := by
  set K := C ⊔ k⟮(S : Ω)⟯
  have hCK : C ≤ K := le_sup_left
  have hSK : (S : Ω) ∈ K := (le_sup_right : k⟮(S : Ω)⟯ ≤ K) (mem_adjoin_simple_self k _)
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨P, Q, hPQ⟩ := exists_eq_div_of_mem_sup_adjoin C S a ha
  by_cases hq : aeval (S : Ω) Q = 0
  · refine ⟨0, zero_mem _, ?_⟩
    rw [hPQ, hq, div_zero, zero_pow hp0]
  let pF : F := ⟨aeval (S : Ω) P, aeval_mem_of_le C F hCF S S.2 P⟩
  let qF : F := ⟨aeval (S : Ω) Q, aeval_mem_of_le C F hCF S S.2 Q⟩
  have hapq : a * qF = pF := Subtype.ext (by
    simp only [MulMemClass.coe_mul, pF, qF]; rw [hPQ]; field_simp)
  have e := congrArg D hapq
  rw [D.leibniz, derivation_apply_eq_aeval_derivative_mul C F hCF D S hDC Q qF rfl, derivation_apply_eq_aeval_derivative_mul C F hCF D S hDC P pF rfl, hDa] at e
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_zero, add_zero] at e
  have hPa : aeval (S : Ω) P = (a : Ω) * aeval (S : Ω) Q := by rw [hPQ]; field_simp
  have h2 : aeval (S : Ω) (derivative P) - a * aeval (S : Ω) (derivative Q) = 0 := by
    have : (aeval (S : Ω) (derivative P) - a * aeval (S : Ω) (derivative Q)) * D S = 0 := by
      linear_combination -e
    exact (mul_eq_zero.1 this).resolve_right hDS
  have hSC : (S : Ω) ∉ C := fun h => hDS (hDC S h)
  have hTr := transcendental_of_not_mem C (S : Ω) hSC
  have hzero : derivative P * Q - P * derivative Q = 0 := by
    apply transcendental_iff_injective.1 hTr
    rw [map_zero]
    simp only [map_sub, map_mul]
    linear_combination (aeval (S : Ω) Q) * h2 - (aeval (S : Ω) (derivative Q)) * hPa
  haveI : CharP C p := charP_of_injective_algebraMap (algebraMap k C).injective p
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  set R := P * Q ^ (m + 1)
  have hQ0 : Q ≠ 0 := fun h => hq (by rw [h, map_zero])
  have hcast : ((m : C) + 1) = -1 := by
    have := CharP.cast_eq_zero C (m + 2); push_cast at this; linear_combination this
  have hR : derivative R = 0 := by
    have : Q * derivative R = 0 := by
      calc Q * derivative R = Q * (derivative P * Q ^ (m + 1) +
            P * (Polynomial.C ((m : C) + 1) * Q ^ m * derivative Q)) := by
            simp only [R, derivative_mul, derivative_pow_succ]
        _ = Q ^ (m + 1) * (derivative P * Q - P * derivative Q) := by
            rw [hcast, Polynomial.C_neg, Polynomial.C_1]; ring
        _ = 0 := by rw [hzero, mul_zero]
    exact (mul_eq_zero.1 this).resolve_left hQ0
  have hexp : expand C (m + 2) (contract (m + 2) R) = R := expand_contract (m + 2) hR hp0
  set R₁ := (contract (m + 2) R).map ((frobeniusEquiv C (m + 2)).symm : C →+* C)
  have hR1 : R = R₁ ^ (m + 2) := by rw [← hexp]; exact polynomial_expand_eq C (m + 2) _
  refine ⟨aeval (S : Ω) R₁ / aeval (S : Ω) Q,
    div_mem (aeval_mem_of_le C K hCK _ hSK _) (aeval_mem_of_le C K hCK _ hSK _), ?_⟩
  calc (a : Ω) = aeval (S : Ω) P / aeval (S : Ω) Q := hPQ
    _ = aeval (S : Ω) R / aeval (S : Ω) Q ^ (m + 2) := by
        simp only [R, map_mul, map_pow]; field_simp; ring
    _ = _ := by rw [hR1, map_pow, div_pow]

end

theorem isSeparable_sup_adjoin_of_derivation_ne_zero (p : ℕ) [Fact p.Prime] [CharP k p] (C F : IntermediateField k Ω)
    (D : Derivation k F Ω) (S T : F) (hC : IsAlgClosed C) (hCF : C ≤ F)
    (hDC : ∀ a : F, (a : Ω) ∈ C → D a = 0) (hDS : D S ≠ 0)
    (hint : IsIntegral (C ⊔ k⟮(S : Ω)⟯ : IntermediateField k Ω) (T : Ω)) :
    IsSeparable (C ⊔ k⟮(S : Ω)⟯ : IntermediateField k Ω) (T : Ω) := by
  set K : IntermediateField k Ω := C ⊔ k⟮(S : Ω)⟯
  have hKF : K ≤ F := sup_le hCF (adjoin_simple_le_iff.2 S.2)
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  by_contra hns
  set m := minpoly K (T : Ω)
  have hirr := minpoly.irreducible hint
  have hmon : m.Monic := minpoly.monic hint
  have hm' : derivative m = 0 := by
    by_contra h; exact hns ((separable_iff_derivative_ne_zero hirr).2 h)
  set φ : K →+* F := (inclusion hKF).toRingHom
  set pF := m.map φ
  set N := m.natDegree
  have hpT : eval T pF = 0 := Subtype.ext (by rw [coe_eval_map_inclusion]; simp [m])
  have hpF' : derivative pF = 0 := by rw [derivative_map, hm', Polynomial.map_zero]
  have hPd : eval (T : Ω) (derivationCoeffPolynomial D pF) = 0 := by
    have := derivation_apply_eval D pF T
    rw [hpT, hpF', eval_zero, map_zero] at this
    simpa using this.symm
  have hr : ∀ n, ∃ r : K, D (pF.coeff n) = (r : Ω) * D S := fun n => by
    obtain ⟨r, hrK, hr⟩ := exists_derivation_apply_eq_mul C F hCF D S hDC (pF.coeff n)
      (by rw [coeff_map]; exact (m.coeff n).2)
    exact ⟨⟨r, hrK⟩, hr⟩
  choose r hr using hr
  have hdegF : pF.natDegree = N := natDegree_map_eq_of_injective φ.injective m
  have htop : D (pF.coeff N) = 0 := by
    rw [coeff_map, hmon.coeff_natDegree, map_one, D.map_one_eq_zero]
  have hsum : eval (T : Ω) (derivationCoeffPolynomial D pF) = (∑ n ∈ Finset.range N, (r n : Ω) * (T : Ω) ^ n) * D S := by
    unfold derivationCoeffPolynomial
    rw [Polynomial.sum_over_range' _ (fun n => by simp) (N + 1) (by omega), eval_finsetSum,
      Finset.sum_range_succ, Finset.sum_mul]
    simp only [eval_monomial, htop, zero_mul, add_zero, hr]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hrsum : ∑ n ∈ Finset.range N, (r n : Ω) * (T : Ω) ^ n = 0 := by
    rw [hPd] at hsum; exact (mul_eq_zero.1 hsum.symm).resolve_right hDS
  set q : Polynomial K := ∑ n ∈ Finset.range N, monomial n (r n)
  have hqa : aeval (T : Ω) q = 0 := by
    simp only [q, map_sum, aeval_monomial, IntermediateField.algebraMap_apply]; exact hrsum
  have hqc : ∀ j, q.coeff j = if j < N then r j else 0 := by
    intro j
    simp only [q, finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
  have hqdeg : q.degree < N := (degree_lt_iff_coeff_zero q N).2 fun j hj => by
    rw [hqc, if_neg (by omega)]
  have hq0 : q = 0 := by
    by_contra hne
    have := minpoly.degree_le_of_ne_zero K (T : Ω) hne hqa
    rw [degree_eq_natDegree hmon.ne_zero] at this
    exact lt_irrefl _ (this.trans_lt hqdeg)
  have hD0 : ∀ j, D (pF.coeff j) = 0 := by
    intro j
    rcases lt_trichotomy j N with h | h | h
    · have := congrArg (fun f => Polynomial.coeff f j) hq0
      simp only [hqc, if_pos h, coeff_zero] at this
      rw [hr j, this]; simp
    · rw [h]; exact htop
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hpow : ∀ j, ∃ b : K, m.coeff j = b ^ p := by
    intro j
    obtain ⟨b, hbK, hb⟩ := exists_eq_pow_of_derivation_eq_zero C F hCF D S hDC p (pF.coeff j)
      (by rw [coeff_map]; exact (m.coeff j).2) (hD0 j) hDS
    refine ⟨⟨b, hbK⟩, Subtype.ext ?_⟩
    rw [coeff_map] at hb
    exact hb
  have hlift : contract p m ∈ lifts (frobenius K p) := (lifts_iff_coeff_lifts _).2 fun j => by
    rw [coeff_contract hp0]
    obtain ⟨b, hb⟩ := hpow (j * p)
    exact ⟨b, by rw [frobenius_def, hb]⟩
  obtain ⟨g, hg⟩ := (mem_lifts _).1 hlift
  have hmg : m = g ^ p := by
    calc m = expand K p (contract p m) := (expand_contract p hm' hp0).symm
      _ = expand K p (map (frobenius K p) g) := by rw [hg]
      _ = map (frobenius K p) (expand K p g) := map_expand.symm
      _ = g ^ p := map_frobenius_expand p g
  have hp1 : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hsplit : m = g ^ (p - 1) * g := by
    rw [hmg, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hgu : IsUnit g := by
    rcases hirr.isUnit_or_isUnit hsplit with h | h
    · exact (isUnit_pow_iff (by omega)).1 h
    · exact h
  exact hirr.not_isUnit (show IsUnit m by rw [hmg]; exact hgu.pow p)

end Desingularization.LogResolution.Henselization.DerivationExtension
