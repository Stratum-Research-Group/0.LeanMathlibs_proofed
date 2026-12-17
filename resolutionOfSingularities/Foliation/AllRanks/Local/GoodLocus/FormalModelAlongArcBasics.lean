import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodAlongCurveReduction
import Foliation.AllRanks.Local.GoodLocus.TaylorMapStronglyGood

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries IsLocalRing Statement.RationalCharts GoodLocus TerminalCase

section R

variable {k : Type u} [Field k] {n : ℕ}

theorem eq_zero_of_mem_maximalIdeal_pow (f : MvPowerSeries (Option (Fin n)) k)
    (hf : ∀ N : ℕ, f ∈ maximalIdeal (MvPowerSeries (Option (Fin n)) k) ^ N) : f = 0 := by
  have : IsRegularLocalRing (MvPowerSeries (Option (Fin n)) k) :=
    (CodimOne.PowerSeries.mvPowerSeriesIsRegularLocal k (Option (Fin n))).1
  have h := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (MvPowerSeries (Option (Fin n)) k))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have : f ∈ ⨅ i : ℕ, maximalIdeal (MvPowerSeries (Option (Fin n)) k) ^ i := Ideal.mem_iInf.2 hf
  rw [h] at this
  exact (Submodule.mem_bot _).1 this

theorem X_mem_maximalIdeal (v : Option (Fin n)) : (X v : MvPowerSeries (Option (Fin n)) k) ∈
    maximalIdeal (MvPowerSeries (Option (Fin n)) k) :=
  (mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (constantCoeff_X _)

theorem embedTVariable_X : embedTVariable k n PowerSeries.X = X none := by
  unfold embedTVariable; exact PowerSeries.substAlgHom_X _

theorem embedTVariable_coe_polynomial (P : Polynomial k) : embedTVariable k n (P : PowerSeries k) = Polynomial.aeval (X none) P := by
  have e : (embedTVariable k n).comp (Polynomial.coeToPowerSeries.algHom k) = Polynomial.aeval (X none) :=
    Polynomial.algHom_ext (by simp [embedTVariable_X])
  rw [← e]; rfl

theorem exists_embedTVariable_eq_X_mul_of_constantCoeff_eq_zero {φ : PowerSeries k} (hφ : PowerSeries.constantCoeff φ = 0) :
    ∃ q : PowerSeries k, embedTVariable k n φ = X none * embedTVariable k n q := by
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.2 hφ
  exact ⟨q, by rw [hq, map_mul, embedTVariable_X]⟩

theorem embedTVariable_mem_maximalIdeal {φ : PowerSeries k} (hφ : PowerSeries.constantCoeff φ = 0) :
    embedTVariable k n φ ∈ maximalIdeal (MvPowerSeries (Option (Fin n)) k) := by
  obtain ⟨q, hq⟩ := exists_embedTVariable_eq_X_mul_of_constantCoeff_eq_zero (n := n) hφ
  rw [hq]; exact Ideal.mul_mem_right _ _ (X_mem_maximalIdeal none)

theorem derivation_embedTVariable_eq_zero (D : Derivation k (MvPowerSeries (Option (Fin n)) k) (MvPowerSeries (Option (Fin n)) k))
    (hD : D (X none) = 0) (g : PowerSeries k) : D (embedTVariable k n g) = 0 := by
  have hpoly : ∀ P : Polynomial k, D (embedTVariable k n (P : PowerSeries k)) = 0 := by
    intro P
    rw [embedTVariable_coe_polynomial, Derivation.map_aeval, hD, smul_zero]
  refine eq_zero_of_mem_maximalIdeal_pow _ fun N => ?_
  obtain ⟨h, hh⟩ : (PowerSeries.X : PowerSeries k) ^ N ∣ g - (PowerSeries.trunc N g : PowerSeries k) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hm, sub_self]
  have e2 : g = (PowerSeries.trunc N g : PowerSeries k) + PowerSeries.X ^ N * h := by rw [← hh]; ring
  rw [e2, map_add, map_add, hpoly, zero_add, map_mul, map_pow, embedTVariable_X, Derivation.leibniz, Derivation.leibniz_pow, hD]
  simp only [smul_zero, add_zero, smul_eq_mul, MulZeroClass.mul_zero]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (X_mem_maximalIdeal (k := k) (n := n) none) N)

theorem derivation_ext_of_kills_t (φ : Fin n → PowerSeries k)
    (D E : Derivation k (MvPowerSeries (Option (Fin n)) k) (MvPowerSeries (Option (Fin n)) k))
    (hD : D (X none) = 0) (hE : E (X none) = 0)
    (h : ∀ i, D (X (some i) + embedTVariable k n (φ i)) = E (X (some i) + embedTVariable k n (φ i))) : D = E := by
  have h0 := CodimOne.PowerSeries.derivation_eq_zero_of_X (D - E) (fun v => by
    cases v with
    | none => rw [Derivation.sub_apply, hD, hE, sub_self]
    | some i =>
      have := h i
      rw [map_add, map_add, derivation_embedTVariable_eq_zero D hD, derivation_embedTVariable_eq_zero E hE, add_zero, add_zero] at this
      rw [Derivation.sub_apply, this, sub_self])
  exact sub_eq_zero.1 h0

theorem mem_of_forall_mem_sup_maximalIdeal_pow (I : Ideal (MvPowerSeries (Option (Fin n)) k)) (f : MvPowerSeries (Option (Fin n)) k)
    (hf : ∀ N : ℕ, f ∈ I ⊔ maximalIdeal (MvPowerSeries (Option (Fin n)) k) ^ N) : f ∈ I := by
  have : IsRegularLocalRing (MvPowerSeries (Option (Fin n)) k) :=
    (CodimOne.PowerSeries.mvPowerSeriesIsRegularLocal k (Option (Fin n))).1
  have h := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := MvPowerSeries (Option (Fin n)) k ⧸ I)
    (maximalIdeal (MvPowerSeries (Option (Fin n)) k)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hmem : (Ideal.Quotient.mk I f : MvPowerSeries (Option (Fin n)) k ⧸ I) ∈
      (⨅ i : ℕ, maximalIdeal (MvPowerSeries (Option (Fin n)) k) ^ i • ⊤ :
        Submodule (MvPowerSeries (Option (Fin n)) k) (MvPowerSeries (Option (Fin n)) k ⧸ I)) := by
    refine Submodule.mem_iInf _ |>.2 fun N => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hf N)
    have e : (Ideal.Quotient.mk I (a + b) : MvPowerSeries (Option (Fin n)) k ⧸ I) =
        b • (Ideal.Quotient.mk I 1 : MvPowerSeries (Option (Fin n)) k ⧸ I) := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add, Algebra.smul_def, map_one, _root_.mul_one]
      rfl
    rw [e]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  rw [h, Submodule.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.1 hmem

end R

section Gen

variable {k : Type u} [Field k] {n : ℕ} {O : Type*} [CommRing O] [IsLocalRing O] [Algebra k O]

noncomputable def pushDerivation (J : O →ₐ[k] MvPowerSeries (Option (Fin n)) k) (x : Fin n → O) (D : Derivation k O O) :
    Derivation k (MvPowerSeries (Option (Fin n)) k) (MvPowerSeries (Option (Fin n)) k) :=
  ∑ i, J (D (x i)) • MvPowerSeries.pderiv (R := k) (some i)

theorem pushDerivation_X_none (J : O →ₐ[k] MvPowerSeries (Option (Fin n)) k) (x : Fin n → O) (D : Derivation k O O) :
    pushDerivation J x D (X none) = 0 := by
  classical
  simp [pushDerivation, CodimOne.PowerSeries.derivation_sum_apply, Derivation.smul_apply, pderiv_X, Pi.single_apply]

theorem pushDerivation_X_some (J : O →ₐ[k] MvPowerSeries (Option (Fin n)) k) (x : Fin n → O) (D : Derivation k O O) (i : Fin n) :
    pushDerivation J x D (X (some i)) = J (D (x i)) := by
  classical
  simp [pushDerivation, CodimOne.PowerSeries.derivation_sum_apply, Derivation.smul_apply, pderiv_X, Pi.single_apply]

variable (J : O →ₐ[k] MvPowerSeries (Option (Fin n)) k) (x : Fin n → O) (φ : Fin n → PowerSeries k)
  (hJx : ∀ i, J (x i) = X (some i) + embedTVariable k n (φ i)) (hφ : ∀ i, PowerSeries.constantCoeff (φ i) = 0)
  (hspan : Ideal.span (Set.range x) = maximalIdeal O)
  (hres : ∀ z : O, ∃ c : k, z - algebraMap k O c ∈ maximalIdeal O)

include hJx hφ in
theorem map_coord_mem_maximalIdeal (i : Fin n) : J (x i) ∈ maximalIdeal (MvPowerSeries (Option (Fin n)) k) := by
  rw [hJx]; exact add_mem (X_mem_maximalIdeal _) (embedTVariable_mem_maximalIdeal (hφ i))

include hJx hφ hspan in
theorem map_mem_maximalIdeal (z : O) (hz : z ∈ maximalIdeal O) : J z ∈ maximalIdeal (MvPowerSeries (Option (Fin n)) k) := by
  rw [← hspan] at hz
  refine Submodule.span_induction (fun y hy => ?_) (by rw [map_zero]; exact zero_mem _)
    (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun a b _ hb => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb) hz
  obtain ⟨v, rfl⟩ := hy
  exact map_coord_mem_maximalIdeal J x φ hJx hφ v

include hJx hφ hspan hres in

theorem pushDerivation_map (D : Derivation k O O) (z : O) : pushDerivation J x D (J z) = J (D z) := by
  classical
  let g : O →+ MvPowerSeries (Option (Fin n)) k :=
    ((pushDerivation J x D).toLinearMap.toAddMonoidHom.comp J.toRingHom.toAddMonoidHom) -
      (J.toRingHom.toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom)
  have hg : ∀ z, g z = pushDerivation J x D (J z) - J (D z) := fun z => rfl
  have hmul : ∀ a b, g (a * b) = J a * g b + J b * g a := fun a b => by
    simp only [hg, map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hk : ∀ c : k, g (algebraMap k O c) = 0 := fun c => by
    simp only [hg, AlgHom.commutes, Derivation.map_algebraMap, map_zero, sub_self]
  have hxi : ∀ i, g (x i) = 0 := fun i => by
    rw [hg, hJx, map_add, pushDerivation_X_some, derivation_embedTVariable_eq_zero _ (pushDerivation_X_none J x D), add_zero, sub_self]
  have hall : ∀ N : ℕ, ∀ z, g z ∈ maximalIdeal (MvPowerSeries (Option (Fin n)) k) ^ N := by
    intro N
    induction N with
    | zero => intro z; simp
    | succ N ih =>
      intro z
      obtain ⟨c, hc⟩ := hres z
      rw [← hspan] at hc
      obtain ⟨r, hr⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hc
      have e : z = algebraMap k O c + ∑ i, r i * x i := by
        rw [hr]; ring
      rw [e, map_add, hk, zero_add, map_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [hmul, hxi, MulZeroClass.mul_zero, zero_add, pow_succ']
      exact Ideal.mul_mem_mul (map_coord_mem_maximalIdeal J x φ hJx hφ i) (ih _)
  exact sub_eq_zero.1 (eq_zero_of_mem_maximalIdeal_pow _ (fun N => hall N z))

end Gen

end Foliation.AllRanks.Local.GoodLocus
