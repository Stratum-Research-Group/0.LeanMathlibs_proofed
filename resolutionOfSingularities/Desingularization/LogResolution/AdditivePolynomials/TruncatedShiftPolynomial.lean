import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.AdditiveSpan
namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
open MvPolynomial
variable {E : Type*} [Field E] (p : ℕ) [Fact p.Prime]

def exponentFinsupp {r : ℕ} (k : Fin r → Fin p) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (k j : ℕ))

theorem exponentFinsupp_injective {r : ℕ} : Function.Injective (exponentFinsupp p (r := r)) := by
  intro k k' h
  funext j
  have := congrArg (fun s => s j) h
  simp only [exponentFinsupp, Finsupp.equivFunOnFinite_symm_apply_apply] at this
  exact Fin.ext this

theorem eq_zero_of_aeval_eq_zero_of_linearIndependent_truncMonomial {S : Type*} [CommRing S] [Algebra E S] {r : ℕ} (β : Fin r → S)
    (hβ : LinearIndependent E (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β)) (Q : MvPolynomial (Fin r) E)
    (hQ : ∀ s ∈ Q.support, ∀ i, s i < p) (h0 : aeval β Q = 0) : Q = 0 := by
  classical
  let kt : (Fin r →₀ ℕ) → (Fin r → Fin p) := fun s i => ⟨s i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
  have hinj : Function.Injective fun s : Q.support => kt s := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    apply Subtype.ext
    ext i
    have := congrFun h i
    simp only [kt, Fin.mk.injEq] at this
    rwa [Nat.mod_eq_of_lt (hQ a ha i), Nat.mod_eq_of_lt (hQ b hb i)] at this
  have hmon : ∀ s ∈ Q.support, Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β (kt s) = ∏ i, β i ^ s i := by
    intro s hs
    simp only [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial, kt]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.mod_eq_of_lt (hQ s hs i)]
  have hli := hβ.comp _ hinj
  have hsum : ∑ s : Q.support, coeff s Q • Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β (kt s) = 0 := by
    rw [← h0, aeval_def, eval₂_eq', Finset.sum_coe_sort Q.support (fun s => coeff s Q • Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β (kt s))]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hmon s hs, Algebra.smul_def]
  have hc := Fintype.linearIndependent_iff.1 hli _ hsum
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  exact (mem_support_iff.1 hs) (hc ⟨s, hs⟩)

def truncatedShiftPoly {r : ℕ} (b : Fin r → E) (a : (Fin r → Fin p) → E) : MvPolynomial (Fin r) E :=
  ∑ k, C (a k) * ∏ j, (C (b j) + X j) ^ (k j : ℕ)

theorem degreeOf_truncatedShiftPoly_le {r : ℕ} (b : Fin r → E) (a : (Fin r → Fin p) → E) (i : Fin r) :
    degreeOf i (truncatedShiftPoly p b a) ≤ p - 1 := by
  classical
  unfold truncatedShiftPoly
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (degreeOf_C_mul_le _ i _).trans ((degreeOf_prod_le i _ _).trans ?_)
  have h1 : ∀ j, degreeOf i ((C (b j) + X j) ^ (k j : ℕ)) ≤ if i = j then (k j : ℕ) else 0 := by
    intro j
    refine (degreeOf_pow_le i _ _).trans ?_
    have h2 : degreeOf i (C (b j) + X j : MvPolynomial (Fin r) E) ≤ if i = j then 1 else 0 := by
      refine (degreeOf_add_le i _ _).trans ?_
      rw [degreeOf_C, degreeOf_X]
      simp
    split_ifs with h
    · rw [if_pos h] at h2
      calc (k j : ℕ) * degreeOf i (C (b j) + X j : MvPolynomial (Fin r) E) ≤ (k j : ℕ) * 1 :=
            Nat.mul_le_mul_left _ h2
        _ = _ := mul_one _
    · rw [if_neg h] at h2
      rw [Nat.le_zero.1 h2, mul_zero]
  calc ∑ j, degreeOf i ((C (b j) + X j) ^ (k j : ℕ)) ≤ ∑ j, (if i = j then (k j : ℕ) else 0) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = k i := by rw [Finset.sum_ite_eq]; simp
    _ ≤ p - 1 := by have := (k i).2; omega

theorem lt_of_mem_support_truncatedShiftPoly_sub_C {r : ℕ} (b : Fin r → E) (a : (Fin r → Fin p) → E) (c0 : E) :
    ∀ s ∈ (truncatedShiftPoly p b a - C c0).support, ∀ i, s i < p := by
  intro s hs i
  have h1 := monomial_le_degreeOf i hs
  have h2 := degreeOf_sub_le i (truncatedShiftPoly p b a) (C c0)
  rw [degreeOf_C] at h2
  have h3 := degreeOf_truncatedShiftPoly_le p b a i
  have hp := (Fact.out : p.Prime).pos
  omega

theorem coeff_eq_zero_of_truncatedShiftPoly_eq_C {r : ℕ} (b : Fin r → E) (a : (Fin r → Fin p) → E) (c0 : E) (h : truncatedShiftPoly p b a = C c0)
    (k : Fin r → Fin p) (hk : k ≠ 0) : a k = 0 := by
  classical
  let σ : Fin r → MvPolynomial (Fin r) E := fun j => X j - C (b j)
  have h1 : aeval σ (truncatedShiftPoly p b a) = ∑ k', C (a k') * monomial (exponentFinsupp p k') 1 := by
    simp only [truncatedShiftPoly, map_sum, map_mul, map_prod, map_pow, map_add, aeval_C, aeval_X, σ, algebraMap_eq,
      add_sub_cancel]
    refine Finset.sum_congr rfl fun k' _ => ?_
    congr 1
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), C_1, one_mul]
    simp [exponentFinsupp]
  have h2 : coeff (exponentFinsupp p k) (aeval σ (truncatedShiftPoly p b a)) = a k := by
    rw [h1, coeff_sum]
    simp only [coeff_C_mul, coeff_monomial]
    rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [if_neg (fun h => hk' (exponentFinsupp_injective p h)), mul_zero])
      (by simp)]
    simp
  have h3 : coeff (exponentFinsupp p k) (aeval σ (C c0 : MvPolynomial (Fin r) E)) = 0 := by
    rw [aeval_C, algebraMap_eq, coeff_C, if_neg]
    intro h0
    apply hk
    apply exponentFinsupp_injective p
    rw [← h0]
    ext j
    simp [exponentFinsupp]
  rw [← h2, h, h3]

end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan
