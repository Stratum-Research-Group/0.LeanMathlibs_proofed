import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitRadiusHypotheses
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PartialZeroSubstitution

variable {K : Type*} [CommRing K] {σ σ' : Type*}

noncomputable def substZeroRight : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K := Sum.elim (fun j => X (Sum.inl j)) 0

lemma hasSubst_substZeroRight [Finite σ] [Finite σ'] : HasSubst (substZeroRight (K := K) (σ := σ) (σ' := σ')) :=
  hasSubst_of_constantCoeff_zero (fun s => by cases s <;> simp [substZeroRight])

lemma sumFinsuppEquivProdFinsupp_snd_eq_zero_iff (x : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp x).2 = 0 ↔ ∀ i, x (Sum.inr i) = 0 := by
  constructor
  · intro h i
    have := congrArg (fun y => y i) h
    simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using this
  · intro h
    ext i
    simp [h i]

lemma sumFinsuppEquivProdFinsupp_fst_eq_zero_iff (x : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp x).1 = 0 ↔ ∀ j, x (Sum.inl j) = 0 := by
  constructor
  · intro h j
    have := congrArg (fun y => y j) h
    simpa [Finsupp.fst_sumFinsuppEquivProdFinsupp] using this
  · intro h
    ext j
    simp [h j]

open Classical in
lemma prod_pow_substZeroRight (x : (σ ⊕ σ') →₀ ℕ) :
    (x.prod fun s n => (substZeroRight (K := K) s) ^ n) =
      if (Finsupp.sumFinsuppEquivProdFinsupp x).2 = 0 then monomial x 1 else 0 := by
  classical
  split_ifs with h
  · rw [sumFinsuppEquivProdFinsupp_snd_eq_zero_iff] at h
    rw [monomial_one_eq]
    apply Finset.prod_congr rfl
    intro s hs
    cases s with
    | inl j => rfl
    | inr i => exact absurd (h i) (Finsupp.mem_support_iff.mp hs)
  · rw [sumFinsuppEquivProdFinsupp_snd_eq_zero_iff] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (i := Sum.inr i) (Finsupp.mem_support_iff.mpr hi)
    simp [substZeroRight, zero_pow hi]

lemma coeff_subst_substZeroRight_of_snd_eq_zero [Finite σ] [Finite σ'] (F : MvPowerSeries (σ ⊕ σ') K) (d : (σ ⊕ σ') →₀ ℕ)
    (hd : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) : coeff d (subst substZeroRight F) = coeff d F := by
  classical
  rw [coeff_subst hasSubst_substZeroRight, finsum_eq_single _ d]
  · rw [prod_pow_substZeroRight, if_pos hd, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro x hx
    rw [prod_pow_substZeroRight]
    split_ifs
    · rw [coeff_monomial_ne (Ne.symm hx)]
      simp
    · simp

lemma eq_zero_of_subst_sumElim_eq_zero [Nontrivial K] [Finite σ] [Finite σ'] (g e : σ' → MvPowerSeries (σ ⊕ σ') K)
    (hg : ∀ i d, coeff d (g i - X (Sum.inr i)) ≠ 0 →
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 ≠ 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 ≠ 0)
    (he : ∀ i, constantCoeff (e i) = 0)
    (hE : ∀ i, subst (Sum.elim (fun j => X (Sum.inl j)) e) (g i) = 0) : e = 0 := by
  classical
  set E : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K := Sum.elim (fun j => X (Sum.inl j)) e with hEdef
  have hS : HasSubst E := hasSubst_of_constantCoeff_zero (fun s => by cases s <;> simp [E, he])
  have key : ∀ i, e i = -subst E (g i - X (Sum.inr i)) := by
    intro i
    rw [subst_sub hS, subst_X hS, hE i]
    simp [E]
  have ind : ∀ n : ℕ, ∀ i, (n : ℕ∞) ≤ (e i).order := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [key i, order_neg]
      refine le_trans ?_ (le_weightedOrder_subst (fun _ => 1) hS _)
      simp only [le_iInf_iff]
      intro d hd
      obtain ⟨h1, h2⟩ := hg i d hd
      rw [Ne, sumFinsuppEquivProdFinsupp_fst_eq_zero_iff] at h1
      rw [Ne, sumFinsuppEquivProdFinsupp_snd_eq_zero_iff] at h2
      push Not at h1 h2
      obtain ⟨j, hj⟩ := h1
      obtain ⟨i', hi'⟩ := h2
      rw [Finsupp.weight_apply, Finsupp.sum]
      have hsub : ({Sum.inl j, Sum.inr i'} : Finset (σ ⊕ σ')) ⊆ d.support := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> simpa using (by assumption)
      refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
      rw [Finset.sum_pair (by simp)]
      have t1 : (1 : ℕ∞) ≤ d (Sum.inl j) • (weightedOrder (fun _ => 1) ∘ E) (Sum.inl j) := by
        have : (1 : ℕ∞) ≤ (E (Sum.inl j)).order :=
          (one_le_order_iff_constCoeff_eq_zero).mpr (by simp [E])
        rw [nsmul_eq_mul]
        exact le_trans this
          (le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj))
      have t2 : (n : ℕ∞) ≤ d (Sum.inr i') • (weightedOrder (fun _ => 1) ∘ E) (Sum.inr i') := by
        have : (n : ℕ∞) ≤ (E (Sum.inr i')).order := by simpa [E] using ih i'
        rw [nsmul_eq_mul]
        exact le_trans this
          (le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi'))
      push_cast
      rw [add_comm]
      exact add_le_add t1 t2
  funext i
  exact order_eq_top_iff.mp (ENat.eq_top_iff_forall_ge.mpr (fun m => ind m i))

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PartialZeroSubstitution
