import Mathlib
import Foliation.CodimOne.PowerSeries.FormsStatements
import Foliation.CodimOne.PowerSeries.OrderFiltration
import Foliation.Algebra.RegularLocalUFD

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

theorem derivationMapsPowSuccToPow : DerivationMapsPowSuccToPow.{u, v} := by
  intro k _ O _ _ D I n
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      have h1 : a * D b ∈ I ^ (n + 1) := by rw [pow_succ']; exact Ideal.mul_mem_mul ha (ih b hb)
      exact add_mem h1 (Ideal.mul_mem_right _ _ hb)
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy

section PS

variable {K : Type u} [Field K]

theorem le_ringKrullDim_fin (n : ℕ) : (n : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) K) := by
  induction n with
  | zero =>
    rw [ringKrullDim_eq_of_ringEquiv (isEmptyEquiv (Fin 0) K).toRingEquiv, ringKrullDim_eq_zero_of_field]
    simp
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv K n).toRingEquiv]
    refine le_trans ?_ ringKrullDim_succ_le_ringKrullDim_powerseries
    push_cast
    exact add_le_add_left ih 1

variable {σ : Type v} [Fintype σ]

theorem card_le_ringKrullDim : (Fintype.card σ : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries σ K) := by
  rw [ringKrullDim_eq_of_ringEquiv (renameEquiv K (Fintype.equivFin σ)).toRingEquiv]
  exact le_ringKrullDim_fin _

theorem spanFinrank_maximalIdeal_le :
    ((IsLocalRing.maximalIdeal (MvPowerSeries σ K)).spanFinrank : WithBot ℕ∞) ≤ Fintype.card σ := by
  rw [maximalIdeal_eq_span_X]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := MvPowerSeries σ K)
    (Set.finite_range (X : σ → MvPowerSeries σ K))
  have h2 : (Set.range (X : σ → MvPowerSeries σ K)).ncard ≤ Fintype.card σ := by
    classical
    rw [← Set.image_univ, ← Nat.card_eq_fintype_card]
    exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ])
  exact_mod_cast h1.trans h2

end PS

theorem mvPowerSeriesIsRegularLocal : MvPowerSeriesIsRegularLocal.{u, v} := by
  intro K _ σ _
  have hup := spanFinrank_maximalIdeal_le (K := K) (σ := σ)
  have heq : ringKrullDim (MvPowerSeries σ K) = Fintype.card σ :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans hup) card_le_ringKrullDim
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (heq ▸ hup), heq⟩

theorem mvPowerSeriesIsUFD : MvPowerSeriesIsUFD.{u, v} := by
  intro K _ σ _
  haveI := (mvPowerSeriesIsRegularLocal K σ).1
  exact (Algebra.uniqueFactorization_of_isRegularLocalRing (MvPowerSeries σ K)).2

section Der

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

theorem derivation_eq_zero_of_X (E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hE : ∀ i, E (X i) = 0) : E = 0 := by
  have hpoly : ∀ p : MvPolynomial σ K, E (p : MvPowerSeries σ K) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.coe_C]
      have hC : (C a : MvPowerSeries σ K) = algebraMap K (MvPowerSeries σ K) a := by
        rfl
      rw [hC, Derivation.map_algebraMap]
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, hp, hq, add_zero]
    | mul_X p i hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, E.leibniz, hp, hE, smul_zero, smul_zero, add_zero]
  refine Derivation.ext fun f => ?_
  rw [Derivation.zero_apply]
  have hmem : ∀ N : ℕ, E f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
    intro N
    have h1 := derivationMapsPowSuccToPow K (MvPowerSeries σ K) E _ N _ (sub_truncTotal_mem_pow (N + 1) f)
    rwa [map_sub, hpoly, sub_zero] at h1
  have := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have h2 : E f ∈ (⨅ i : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ i) := Ideal.mem_iInf.mpr hmem
  rw [this, Ideal.mem_bot] at h2
  simpa using h2

theorem derivation_sum_apply {R A M ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module A M] [Module R M] (s : Finset ι) (D : ι → Derivation R A M) (a : A) :
    (∑ j ∈ s, D j) a = ∑ j ∈ s, D j a := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]; rfl

theorem sum_smul_pderiv_X [DecidableEq σ] (c : σ → MvPowerSeries σ K) (i : σ) :
    (∑ j, c j • MvPowerSeries.pderiv (R := K) j) (X i) = c i := by
  rw [derivation_sum_apply]
  simp [Derivation.smul_apply, pderiv_X, Pi.single_apply]

end Der

theorem derivationsFreeOnPartials : DerivationsFreeOnPartials.{u, v} := by
  intro K _ σ _ _ D
  refine ⟨fun j => D (X j), ?_, fun c hc => funext fun i => ?_⟩
  · have := derivation_eq_zero_of_X (D - ∑ j, D (X j) • MvPowerSeries.pderiv (R := K) j)
      (fun i => by rw [Derivation.sub_apply, sum_smul_pderiv_X, sub_self])
    exact sub_eq_zero.mp this
  · show c i = D (X i)
    rw [hc, sum_smul_pderiv_X]

end Foliation.CodimOne.PowerSeries
