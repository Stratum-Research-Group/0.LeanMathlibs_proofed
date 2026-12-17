import Mathlib
import Foliation.Curves.GaloisCharts.WeightedOrderStatements

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open IsLocalRing MvPolynomial

universe u

section RI

variable {m : ℕ} (w : Fin (m + 1) → ℕ) (a : Fin (m + 1))

def denominatorWeight (β : Fin m →₀ ℕ) : ℕ := ∑ j, w (a.succAbove j) * β j

noncomputable def residueMonomialExponent (N : ℕ) (β : Fin m →₀ ℕ) : Fin (m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.insertNth (α := fun _ => ℕ) a (N - denominatorWeight w a β) (fun j => w a * β j))

theorem residueMonomialExponent_apply_self (N : ℕ) (β : Fin m →₀ ℕ) : residueMonomialExponent w a N β a = N - denominatorWeight w a β := by
  simp [residueMonomialExponent]

theorem residueMonomialExponent_apply_succAbove (N : ℕ) (β : Fin m →₀ ℕ) (j : Fin m) : residueMonomialExponent w a N β (a.succAbove j) = w a * β j := by
  simp [residueMonomialExponent]

theorem weight_residueMonomialExponent {N : ℕ} {β : Fin m →₀ ℕ} (h : denominatorWeight w a β ≤ N) :
    Finsupp.weight w (residueMonomialExponent w a N β) = w a * N := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succAbove _ a]
  simp only [smul_eq_mul, residueMonomialExponent_apply_self, residueMonomialExponent_apply_succAbove]
  have hs : ∑ j : Fin m, w a * β j * w (a.succAbove j) = w a * denominatorWeight w a β := by
    rw [denominatorWeight, Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hs]
  obtain ⟨t, ht⟩ : ∃ t, N = denominatorWeight w a β + t := ⟨N - denominatorWeight w a β, by omega⟩
  rw [ht, Nat.add_sub_cancel_left]; ring

theorem residueMonomialExponent_injective (hw : 0 < w a) {N : ℕ} {β β' : Fin m →₀ ℕ} (h : residueMonomialExponent w a N β = residueMonomialExponent w a N β') : β = β' := by
  ext j
  have := congrArg (fun f => f (a.succAbove j)) h
  simp only [residueMonomialExponent_apply_succAbove] at this
  exact Nat.eq_of_mul_eq_mul_left hw this

theorem residueMonomialExponent_prod_pow {O : Type*} [CommRing O] (x : Fin (m + 1) → O) (N : ℕ) (β : Fin m →₀ ℕ) :
    (residueMonomialExponent w a N β).prod (fun i e => x i ^ e) =
      x a ^ (N - denominatorWeight w a β) * ∏ j, x (a.succAbove j) ^ (w a * β j) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succAbove _ a]
  simp only [residueMonomialExponent_apply_self, residueMonomialExponent_apply_succAbove]

end RI

theorem withTopInt_eq_of_le_of_not_succ_le {t : WithTop ℤ} {c : ℕ} (h1 : ((c : ℤ) : WithTop ℤ) ≤ t)
    (h2 : ¬ (((c + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ t) : t = ((c : ℤ) : WithTop ℤ) := by
  induction t using WithTop.recTopCoe with
  | top => exact absurd le_top h2
  | coe t =>
    rw [WithTop.coe_le_coe] at h1 h2
    push_cast at h2
    exact congrArg _ (by omega)

theorem withTopInt_eq_zero_of_add_left_eq {c : ℤ} {v : WithTop ℤ} (h : (c : WithTop ℤ) + v = c) : v = 0 := by
  induction v using WithTop.recTopCoe with
  | top => rw [WithTop.add_top] at h; exact absurd h.symm WithTop.coe_ne_top
  | coe v =>
    rw [← WithTop.coe_add, WithTop.coe_eq_coe] at h
    exact congrArg _ (by omega)

theorem weightedResiduesAlgIndependent : WeightedResiduesAlgIndependent.{u} := by
  intro k O L _ _ _ _ _ _ _ _ _ _ _ m x w hspan hw hWQ μ hμ a P hP
  have hmax : ∀ {c : O}, IsUnit c → c ∉ maximalIdeal O := fun hu h => (mem_maximalIdeal _).1 h hu

  have hxa : μ (algebraMap O L (x a)) = ((w a : ℤ) : WithTop ℤ) := by
    apply withTopInt_eq_of_le_of_not_succ_le
    · refine (hμ (x a) (w a)).1 (Ideal.subset_span ⟨Finsupp.single a 1, ?_, ?_⟩)
      · rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul]
      · rw [Finsupp.prod_single_index (by simp), pow_one]
    · intro h
      have hm := (hμ (x a) (w a + 1)).2 h
      have := hWQ (w a) (MvPolynomial.X a) (isWeightedHomogeneous_X O w a) (by simpa using hm)
        (Finsupp.single a 1)
      rw [coeff_X, if_pos rfl] at this
      exact hmax isUnit_one this
  have hXa0 : algebraMap O L (x a) ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hxa; exact WithTop.top_ne_coe hxa
  set N := ∑ β ∈ P.support, denominatorWeight w a β with hN
  have hSN : ∀ β ∈ P.support, denominatorWeight w a β ≤ N := fun β hβ =>
    Finset.single_le_sum (f := fun β => denominatorWeight w a β) (fun _ _ => Nat.zero_le _) hβ
  set F : MvPolynomial (Fin (m + 1)) O :=
    ∑ β ∈ P.support, monomial (residueMonomialExponent w a N β) (algebraMap k O (P.coeff β)) with hF
  have hFh : F.IsWeightedHomogeneous w (w a * N) := by
    have : F ∈ weightedHomogeneousSubmodule O w (w a * N) := Submodule.sum_mem _ (fun β hβ =>
      (mem_weightedHomogeneousSubmodule _ _ _ _).2
        (isWeightedHomogeneous_monomial _ _ _ (weight_residueMonomialExponent w a (hSN β hβ))))
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 this
  have hevalF : eval x F =
      ∑ β ∈ P.support, algebraMap k O (P.coeff β) * (residueMonomialExponent w a N β).prod (fun i e => x i ^ e) := by
    simp only [hF, map_sum, eval_monomial]
  obtain ⟨β0, hβ0⟩ := (MvPolynomial.ne_zero_iff).1 hP
  have hβ0s : β0 ∈ P.support := mem_support_iff.2 hβ0
  have hcoeF : F.coeff (residueMonomialExponent w a N β0) = algebraMap k O (P.coeff β0) := by
    rw [hF, coeff_sum, Finset.sum_eq_single β0]
    · rw [coeff_monomial, if_pos rfl]
    · intro β _ hne; rw [coeff_monomial, if_neg]; exact fun h => hne (residueMonomialExponent_injective w a (hw a) h)
    · intro h; exact absurd hβ0s h
  have hFval : μ (algebraMap O L (eval x F)) = (((w a * N : ℕ) : ℤ) : WithTop ℤ) := by
    apply withTopInt_eq_of_le_of_not_succ_le
    · apply (hμ _ _).1
      rw [hevalF]
      exact Ideal.sum_mem _ (fun β hβ => Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨residueMonomialExponent w a N β, (weight_residueMonomialExponent w a (hSN β hβ)).ge, rfl⟩))
    · intro h
      have := hWQ _ F hFh ((hμ _ _).2 h) (residueMonomialExponent w a N β0)
      rw [hcoeF] at this
      exact hmax ((IsUnit.mk0 _ hβ0).map (algebraMap k O)) this
  have hid : algebraMap O L (eval x F) = (algebraMap O L (x a)) ^ N *
      MvPolynomial.aeval (fun j => (algebraMap O L (x (a.succAbove j))) ^ (w a) /
        (algebraMap O L (x a)) ^ (w (a.succAbove j))) P := by
    rw [hevalF, map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl (fun β hβ => ?_)
    rw [map_mul, residueMonomialExponent_prod_pow, ← IsScalarTower.algebraMap_apply, map_mul, map_pow, map_prod]
    simp only [map_pow, div_pow, Finset.prod_div_distrib, ← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    have hpow : (algebraMap O L (x a)) ^ N =
        (algebraMap O L (x a)) ^ (N - denominatorWeight w a β) * (algebraMap O L (x a)) ^ (denominatorWeight w a β) := by
      rw [← pow_add, Nat.sub_add_cancel (hSN β hβ)]
    rw [hpow, denominatorWeight]
    field_simp
  rw [hid, AddValuation.map_mul, AddValuation.map_pow, hxa, ← WithTop.coe_nsmul,
    show (N • (w a : ℤ)) = ((w a * N : ℕ) : ℤ) by push_cast; rw [nsmul_eq_mul]; ring] at hFval
  exact withTopInt_eq_zero_of_add_left_eq hFval

end Foliation.Curves.GaloisCharts
