import Desingularization.WeakFactorization.Fans.PiecewiseLinearExtension
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

open Polynomial

variable {m : ℕ}

noncomputable def circuitCoeff (S : SimplicialFan (m + 1)) (σ : Finset (Fin (m + 1) → ℤ)) : (Fin (m + 1) → ℤ) → ℚ :=
  if h : IsFanCircuit S σ then Classical.choose (exists_circuit_coeffs_vertical h) else 0

theorem circuitCoeff_spec {S : SimplicialFan (m + 1)} {σ : Finset (Fin (m + 1) → ℤ)} (h : IsFanCircuit S σ) :
    vertical = ∑ v ∈ σ, circuitCoeff S σ v • toRatVec v ∧ ∀ v ∈ σ, circuitCoeff S σ v ≠ 0 := by
  unfold circuitCoeff
  rw [dif_pos h]
  exact Classical.choose_spec (exists_circuit_coeffs_vertical h)

noncomputable def circuitPoly (S : SimplicialFan (m + 1)) (e : (Fin (m + 1) → ℤ) → ℕ) (σ : Finset (Fin (m + 1) → ℤ)) : ℚ[X] :=
  ∑ v ∈ σ, C (circuitCoeff S σ v) * X ^ (e v)

theorem circuitPoly_eval (S : SimplicialFan (m + 1)) (e : (Fin (m + 1) → ℤ) → ℕ) (σ : Finset (Fin (m + 1) → ℤ)) (t : ℚ) :
    (circuitPoly S e σ).eval t = ∑ v ∈ σ, circuitCoeff S σ v * t ^ (e v) := by
  simp only [circuitPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

theorem circuitPoly_coeff (S : SimplicialFan (m + 1)) {e : (Fin (m + 1) → ℤ) → ℕ} (he : Function.Injective e)
    (σ : Finset (Fin (m + 1) → ℤ)) (v : Fin (m + 1) → ℤ) :
    (circuitPoly S e σ).coeff (e v) = if v ∈ σ then circuitCoeff S σ v else 0 := by
  simp only [circuitPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  have key : ∀ w ∈ σ, circuitCoeff S σ w * (if e v = e w then (1 : ℚ) else 0)
      = if v = w then circuitCoeff S σ w else 0 := by
    intro w _
    by_cases hvw : v = w
    · subst hvw; simp
    · have : e v ≠ e w := fun h' => hvw (he h')
      simp [this, hvw]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]

theorem fanCircuit_not_subset {S : SimplicialFan (m + 1)} {σ σ' : Finset (Fin (m + 1) → ℤ)} (hc : IsFanCircuit S σ)
    (hc' : IsFanCircuit S σ') (hne : σ ≠ σ') : ¬ σ ⊆ σ' := by
  intro hsub
  have hss : σ ⊂ σ' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  exact hc.2.1 (hc'.2.2 σ hss)

theorem circuitPoly_sub_ne_zero {S : SimplicialFan (m + 1)} {e : (Fin (m + 1) → ℤ) → ℕ} (he : Function.Injective e)
    {σ σ' : Finset (Fin (m + 1) → ℤ)} (hc : IsFanCircuit S σ) (hc' : IsFanCircuit S σ') (hne : σ ≠ σ') :
    circuitPoly S e σ - circuitPoly S e σ' ≠ 0 := by
  intro h0
  obtain ⟨v, hvσ, hvσ'⟩ := Finset.not_subset.mp (fanCircuit_not_subset hc hc' hne)
  have h1 := congrArg (fun p : ℚ[X] => p.coeff (e v)) h0
  simp only [coeff_sub, coeff_zero] at h1
  rw [circuitPoly_coeff S he σ v, circuitPoly_coeff S he σ' v, if_pos hvσ, if_neg hvσ', sub_zero] at h1
  exact (circuitCoeff_spec hc).2 v hvσ h1

theorem exists_separating_value (S : SimplicialFan (m + 1)) {e : (Fin (m + 1) → ℤ) → ℕ} (he : Function.Injective e) :
    ∃ t : ℚ, ∀ σ σ', IsFanCircuit S σ → IsFanCircuit S σ' → σ ≠ σ' →
      ∑ v ∈ σ, circuitCoeff S σ v * t ^ (e v) ≠ ∑ v ∈ σ', circuitCoeff S σ' v * t ^ (e v) := by
  classical
  set pairs := (S.cones ×ˢ S.cones).filter
    (fun p => IsFanCircuit S p.1 ∧ IsFanCircuit S p.2 ∧ p.1 ≠ p.2) with hpairs
  set P : ℚ[X] := ∏ p ∈ pairs, (circuitPoly S e p.1 - circuitPoly S e p.2) with hP
  have hP0 : P ≠ 0 := by
    rw [hP, Finset.prod_ne_zero_iff]
    intro p hp
    rw [hpairs, Finset.mem_filter] at hp
    exact circuitPoly_sub_ne_zero he hp.2.1 hp.2.2.1 hp.2.2.2
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  have hPt : P.eval t ≠ 0 := by
    intro h0
    apply ht
    rw [Multiset.mem_toFinset, mem_roots hP0]
    exact h0
  refine ⟨t, fun σ σ' hc hc' hne heq => ?_⟩
  have hmem : (σ, σ') ∈ pairs := by
    rw [hpairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hc.1, hc'.1⟩, hc, hc', hne⟩
  rw [hP, eval_prod, Finset.prod_ne_zero_iff] at hPt
  apply hPt _ hmem
  rw [eval_sub, circuitPoly_eval, circuitPoly_eval, heq, sub_self]

end Desingularization.WeakFactorization.Fans
