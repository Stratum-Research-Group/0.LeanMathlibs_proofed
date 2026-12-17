import Mathlib
import Foliation.CodimOne.PowerSeries.FormsStatements
import Foliation.CodimOne.PowerSeries.OrderFiltration

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

variable {K : Type u} [Field K]

lemma le_order_finset_sum {σ : Type v} {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries σ K) (n : ℕ∞)
    (h : ∀ i ∈ s, n ≤ (g i).order) : n ≤ (∑ i ∈ s, g i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (min_order_le_add)

lemma le_order_quotientByVar {σ : Type v} (f : MvPowerSeries σ K) (N : ℕ)
    (hf : ((N + 1 : ℕ) : ℕ∞) ≤ f.order) (i : σ) : (N : ℕ∞) ≤ (Foliation.CodimOne.PowerSeries.quotientByVar f i).order := by
  apply nat_le_order
  intro d hd
  rw [Foliation.CodimOne.PowerSeries.coeff_quotientByVar]
  split_ifs
  · apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ hf
    rw [map_add, Finsupp.degree_single]
    exact_mod_cast (by omega : d.degree + 1 < N + 1)
  · rfl

lemma le_order_sub_truncTotal {σ : Type v} [Fintype σ] (N : ℕ) (f : MvPowerSeries σ K) :
    (N : ℕ∞) ≤ (f - (truncTotal N f : MvPowerSeries σ K)).order := by
  apply nat_le_order
  intro n hn
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hn, sub_self]

theorem eq_zero_of_twisted_leibniz {σ : Type v} {τ : Type w} [Fintype σ]
    (α : MvPowerSeries σ K →+* MvPowerSeries τ K) (β : MvPowerSeries σ K → MvPowerSeries τ K)
    (hα : ∀ i, constantCoeff (α (X i)) = 0)
    (Δ : MvPowerSeries σ K →+ MvPowerSeries τ K)
    (hmul : ∀ f g, Δ (f * g) = α f * Δ g + β g * Δ f)
    (hX : ∀ i, Δ (X i) = 0) (hC : ∀ c : K, Δ (C c) = 0) (f : MvPowerSeries σ K) : Δ f = 0 := by
  have hpoly : ∀ p : MvPolynomial σ K, Δ (p : MvPowerSeries σ K) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C]; exact hC a
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, hp, hq, add_zero]
    | mul_X p i hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, hmul, hp, hX, MulZeroClass.mul_zero, MulZeroClass.mul_zero, add_zero]
  have hord : ∀ N : ℕ, ∀ g : MvPowerSeries σ K, ((N + 1 : ℕ) : ℕ∞) ≤ g.order → (N : ℕ∞) ≤ (Δ g).order := by
    intro N
    induction N with
    | zero => intro g _; simp
    | succ N ih =>
      intro g hg
      have h0 : constantCoeff g = 0 := by
        rw [← one_le_order_iff_constCoeff_eq_zero]
        exact le_trans (by exact_mod_cast (by omega : 1 ≤ N + 1 + 1)) hg
      rw [Foliation.CodimOne.PowerSeries.eq_sum_X_mul_quotientByVar g h0, map_sum]
      apply Foliation.CodimOne.PowerSeries.le_order_finset_sum
      intro i _
      rw [hmul, hX, MulZeroClass.mul_zero, add_zero]
      refine le_trans ?_ le_order_mul
      have h1 : (1 : ℕ∞) ≤ (α (X i)).order := one_le_order_iff_constCoeff_eq_zero.mpr (hα i)
      have h2 := ih (Foliation.CodimOne.PowerSeries.quotientByVar g i) (Foliation.CodimOne.PowerSeries.le_order_quotientByVar g (N + 1) hg i)
      calc ((N + 1 : ℕ) : ℕ∞) = 1 + (N : ℕ∞) := by push_cast; ring
        _ ≤ _ := add_le_add h1 h2
  ext d
  have hsplit : f = (truncTotal (d.degree + 2) f : MvPowerSeries σ K) +
      (f - (truncTotal (d.degree + 2) f : MvPowerSeries σ K)) := by ring
  rw [hsplit, map_add, hpoly, zero_add, map_zero]
  apply coeff_of_lt_order
  refine lt_of_lt_of_le ?_ (hord (d.degree + 1) _ (Foliation.CodimOne.PowerSeries.le_order_sub_truncTotal _ f))
  exact_mod_cast (by omega : d.degree < d.degree + 1)

theorem constantCoeff_algHom_X {σ : Type v} {τ : Type w} (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K) (i : σ) :
    constantCoeff (φ (X i)) = 0 := by
  by_contra h
  set c := constantCoeff (φ (X i)) with hc
  have hu : IsUnit (X i - algebraMap K (MvPowerSeries σ K) c) := by
    rw [isUnit_iff_constantCoeff, map_sub, constantCoeff_X, zero_sub, IsUnit.neg_iff]
    have : constantCoeff (algebraMap K (MvPowerSeries σ K) c) = c := by
      show constantCoeff (C c) = c; exact constantCoeff_C c
    rw [this]; exact isUnit_iff_ne_zero.mpr h
  have hu' := hu.map φ
  rw [map_sub, AlgHom.commutes, isUnit_iff_constantCoeff, map_sub] at hu'
  have : constantCoeff (algebraMap K (MvPowerSeries τ K) c) = c := by
    show constantCoeff (C c) = c; exact constantCoeff_C c
  rw [this, ← hc, sub_self] at hu'
  exact not_isUnit_zero hu'

theorem algHom_ext_of_eq_on_X {σ : Type v} {τ : Type w} [Fintype σ] (φ ψ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (h : ∀ i, φ (X i) = ψ (X i)) : φ = ψ := by
  ext1 f
  have := Foliation.CodimOne.PowerSeries.eq_zero_of_twisted_leibniz φ.toRingHom ψ (Foliation.CodimOne.PowerSeries.constantCoeff_algHom_X φ)
    (φ.toRingHom.toAddMonoidHom - ψ.toRingHom.toAddMonoidHom)
    (fun f g => by simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]; ring)
    (fun i => by simp [h i])
    (fun c => by
      show φ (algebraMap K _ c) - ψ (algebraMap K _ c) = 0
      rw [AlgHom.commutes, AlgHom.commutes, sub_self]) f
  simpa [sub_eq_zero] using this

end Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.PowerSeries

open Foliation.CodimOne.PowerSeries

theorem algHomIsSubstOfImages : AlgHomIsSubstOfImages.{u, v, w} := by
  intro K _ σ τ _ φ
  have h0 := Foliation.CodimOne.PowerSeries.constantCoeff_algHom_X φ
  refine ⟨h0, fun f => ?_⟩
  have ha : HasSubst (fun i => φ (X i)) := hasSubst_of_constantCoeff_zero h0
  rw [← substAlgHom_apply ha]
  exact DFunLike.congr_fun (Foliation.CodimOne.PowerSeries.algHom_ext_of_eq_on_X φ (substAlgHom ha) (fun i => by rw [substAlgHom_X])) f

theorem partialDerivChainRule : PartialDerivChainRule.{u, v, w} := by
  intro K _ σ τ _ a ha0 f j
  classical
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  set ψ := substAlgHom (R := K) ha with hψ
  have hψa : ∀ g, MvPowerSeries.subst a g = ψ g := fun g => (substAlgHom_apply ha g).symm
  simp_rw [hψa]
  let Δ : MvPowerSeries σ K →+ MvPowerSeries τ K :=
    { toFun := fun g => MvPowerSeries.pderiv (R := K) j (ψ g) - ∑ i, ψ (MvPowerSeries.pderiv (R := K) i g) * MvPowerSeries.pderiv (R := K) j (a i)
      map_zero' := by simp
      map_add' := fun g h => by
        simp only [map_add, _root_.add_mul, Finset.sum_add_distrib]; ring }
  have key := Foliation.CodimOne.PowerSeries.eq_zero_of_twisted_leibniz ψ.toRingHom ψ (fun i => by show constantCoeff (substAlgHom ha (X i)) = 0; rw [substAlgHom_X]; exact ha0 i) Δ
    (fun g h => by
      simp only [Δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
        Derivation.leibniz, smul_eq_mul, map_add, _root_.add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum,
        _root_.mul_assoc]
      ring)
    (fun k => by
      simp only [Δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finset.sum_eq_single k]
      · rw [pderiv_X_self, map_one, _root_.one_mul, hψ, substAlgHom_X, sub_self]
      · intro i _ hik; rw [pderiv_X_of_ne (Ne.symm hik), map_zero, MulZeroClass.zero_mul]
      · simp)
    (fun c => by
      simp only [Δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pderiv_C, map_zero, MulZeroClass.zero_mul, Finset.sum_const_zero,
        sub_zero]
      show MvPowerSeries.pderiv (R := K) j (ψ (algebraMap K _ c)) = 0
      rw [AlgHom.commutes]; exact (MvPowerSeries.pderiv (R := K) j).map_algebraMap c) f
  simpa [Δ, sub_eq_zero] using key

end Foliation.CodimOne.PowerSeries
