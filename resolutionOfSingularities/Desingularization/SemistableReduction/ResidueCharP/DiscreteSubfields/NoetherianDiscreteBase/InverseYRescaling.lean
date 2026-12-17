import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.LogCoordTaylorData
open scoped BigOperators NNReal
open MvPowerSeries IsLocalRing

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

private theorem rescale_X {K : Type u} [Field K] {σ : Type} (a : σ → K) (i : σ) : rescale a (X i) = C (a i) * X i := by
  classical
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp [Finsupp.prod_single_index]
  · simp

private theorem mul_mem_polytopeMonoid {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {r m : ℕ} {t : Fin m → Fin r → kˣ} {c c' : k} {a a' : Fin r → ℤ}
    (h : (c, a) ∈ polytopeMonoid vk t) (h' : (c', a') ∈ polytopeMonoid vk t) : (c * c', a + a') ∈ polytopeMonoid vk t := by
  intro s
  have h1 := h s
  have h2 := h' s
  simp only at h1 h2 ⊢
  have e : (c * c') * ((∏ i, t s i ^ (a + a') i : kˣ) : k) =
      (c * ((∏ i, t s i ^ a i : kˣ) : k)) * (c' * ((∏ i, t s i ^ a' i : kˣ) : k)) := by
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]; ring
  rw [e, map_mul]
  exact mul_le_one' h1 h2

private theorem mk_zero_mem_polytopeMonoid {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {r m : ℕ} {t : Fin m → Fin r → kˣ} {c : k} (hc : vk c ≤ 1) :
    (c, (0 : Fin r → ℤ)) ∈ polytopeMonoid vk t := by
  intro s
  simpa using hc

namespace LogCoordTaylorData
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk)

theorem laurentMonomial_add (p q : Q.TaylorIndex → ℤ) : Q.laurentMonomial (p + q) = Q.laurentMonomial p * Q.laurentMonomial q := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero : Q.laurentMonomial 0 = 1 := by simp [laurentMonomial]

theorem fieldMonomial_add_eq_mul_fieldMonomial (p q : ℤ × (Q.TaylorIndex → ℤ)) : Q.fieldMonomial (p + q) = Q.fieldMonomial p * Q.fieldMonomial q := by
  rw [fieldMonomial, fieldMonomial, fieldMonomial, Prod.fst_add, Prod.snd_add, zpow_add₀ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)), map_mul, laurentMonomial_add]
  ring

theorem fieldMonomial_zero : Q.fieldMonomial 0 = 1 := by
  rw [fieldMonomial, Prod.fst_zero, Prod.snd_zero, zpow_zero, map_one, laurentMonomial_zero, one_mul]

theorem laurentMonomial_eq_prod (p : Q.TaylorIndex → ℤ) : Q.laurentMonomial p =
    ((∏ i, Q.L.e i ^ p (Sum.inl i) : Kˣ) : K) * ∏ j, ((Units.mk0 (Q.L.y j) (Q.hy j) ^ p (Sum.inr (Sum.inl j)) : Kˣ) : K) := by
  rw [laurentMonomial, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [coordUnit, Sum.elim_inl, Sum.elim_inr, one_zpow, Finset.prod_const_one, mul_one, Units.val_mul,
    Units.coe_prod]

theorem fieldMonomial_mem {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) : Q.fieldMonomial p ∈ Q.R := by
  rw [fieldMonomial, laurentMonomial_eq_prod, ← mul_assoc]
  refine Q.R.mul_mem (LogCharts.LogChartsNearGoodPoints.monomialTerm_mem Q.L hp.1) (prod_mem fun j _ => ?_)
  rw [← Int.toNat_of_nonneg (hp.2.1 j), zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
  exact pow_mem (Q.freeParameters_mem j) _

theorem isExponent_add {p q : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) (hq : Q.IsExponent q) : Q.IsExponent (p + q) := by
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · have := mul_mem_polytopeMonoid hp.1 hq.1
    rw [← zpow_add₀ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk))] at this
    exact this
  · have := hp.2.1 j; have := hq.2.1 j; simp only [Prod.snd_add, Pi.add_apply]; omega
  · simp [hp.2.2 j, hq.2.2 j]

theorem isExponent_zero : Q.IsExponent 0 := by
  refine ⟨?_, fun _ => le_rfl, fun _ => rfl⟩
  have : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ (0 : ℤ × (Q.TaylorIndex → ℤ)).1, fun i => (0 : ℤ × (Q.TaylorIndex → ℤ)).2 (Sum.inl i)) = ((1 : k), (0 : Fin Q.L.r → ℤ)) := by
    simp; rfl
  rw [this]
  exact mk_zero_mem_polytopeMonoid (by rw [map_one])

theorem isExponent_one_zero : Q.IsExponent (1, 0) := by
  refine ⟨?_, fun _ => le_rfl, fun _ => rfl⟩
  have : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ ((1 : ℤ), (0 : Q.TaylorIndex → ℤ)).1, fun i => ((1 : ℤ), (0 : Q.TaylorIndex → ℤ)).2 (Sum.inl i)) =
      (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, (0 : Fin Q.L.r → ℤ)) := by
    simp; rfl
  rw [this]
  exact mk_zero_mem_polytopeMonoid (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le

theorem isExponent_zero_of_nonneg {a : Q.TaylorIndex → ℤ} (h1 : ∀ i, a (Sum.inl i) = 0) (h2 : ∀ j, 0 ≤ a (Sum.inr (Sum.inl j)))
    (h3 : ∀ j, a (Sum.inr (Sum.inr j)) = 0) : Q.IsExponent (0, a) := by
  refine ⟨?_, h2, h3⟩
  have : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ ((0 : ℤ), a).1, fun i => ((0 : ℤ), a).2 (Sum.inl i)) = ((1 : k), (0 : Fin Q.L.r → ℤ)) := by
    simp only [zpow_zero, h1]; rfl
  rw [this]
  exact mk_zero_mem_polytopeMonoid (by rw [map_one])

theorem isExponent_zero_single (i : Q.TaylorIndex) (hi : Q.isYDirection i = true) : Q.IsExponent (0, Pi.single i 1) := by
  rcases i with a | j | j
  · simp [isYDirection] at hi
  · refine Q.isExponent_zero_of_nonneg (fun i' => by simp) (fun j' => ?_) (fun j' => by simp)
    rw [Pi.single_apply]; split_ifs <;> norm_num
  · simp [isYDirection] at hi

noncomputable def invYWeights : Q.TaylorIndex → K := Sum.elim (fun _ => 1) (Sum.elim (fun j => (Q.L.y j)⁻¹) (fun _ => 1))

noncomputable def rescaleByInvY : MvPowerSeries Q.TaylorIndex K →+* MvPowerSeries Q.TaylorIndex K := rescale Q.invYWeights

theorem map_taylor_coordUnit (i : Q.TaylorIndex) (hi : Q.isWDirection i = false) :
    Units.map Q.τ.toRingHom.toMonoidHom (Q.coordUnit i) =
      Units.map (C : K →+* MvPowerSeries Q.TaylorIndex K).toMonoidHom (Q.coordUnit i) * Units.map Q.rescaleByInvY.toMonoidHom (oneAddXUnit i) := by
  apply Units.ext
  simp only [Units.coe_map, Units.val_mul, coe_oneAddXUnit, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [rescaleByInvY, map_add, map_one, rescale_X]
  rcases i with a | j | j
  · simp only [coordUnit, invYWeights, Sum.elim_inl]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q.hT.1 a]
  · simp only [coordUnit, invYWeights, Sum.elim_inr, Sum.elim_inl, Units.val_mk0]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q.hT.2.1 j, mul_add, mul_one, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (Q.hy j)]
  · simp [isWDirection] at hi

theorem taylor_laurentMonomial {p : Q.TaylorIndex → ℤ} (hp : ∀ j, p (Sum.inr (Sum.inr j)) = 0) :
    Q.τ (Q.laurentMonomial p) = C (Q.laurentMonomial p) * Q.rescaleByInvY ((prodOneAddXZpow p : (MvPowerSeries Q.TaylorIndex K)ˣ) : MvPowerSeries Q.TaylorIndex K) := by
  have hu : Units.map Q.τ.toRingHom.toMonoidHom (∏ i, Q.coordUnit i ^ p i) =
      Units.map (C : K →+* MvPowerSeries Q.TaylorIndex K).toMonoidHom (∏ i, Q.coordUnit i ^ p i) *
        Units.map Q.rescaleByInvY.toMonoidHom (prodOneAddXZpow p) := by
    rw [prodOneAddXZpow, map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, map_zpow, map_zpow, ← mul_zpow]
    by_cases hi : Q.isWDirection i = false
    · rw [Q.map_taylor_coordUnit i hi]
    · rcases i with a | j | j
      · simp [isWDirection] at hi
      · simp [isWDirection] at hi
      · rw [hp j, zpow_zero, zpow_zero]
  have := congrArg Units.val hu
  rw [Units.val_mul, Units.coe_map, Units.coe_map, Units.coe_map] at this
  exact this

theorem taylor_fieldMonomial {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) :
    Q.τ (Q.fieldMonomial p) = C (Q.fieldMonomial p) * Q.rescaleByInvY ((prodOneAddXZpow p.2 : (MvPowerSeries Q.TaylorIndex K)ˣ) : MvPowerSeries Q.TaylorIndex K) := by
  rw [fieldMonomial, map_mul, Q.taylor_laurentMonomial hp.2.2, AlgHom.commutes, MvPowerSeries.algebraMap_apply, map_mul, mul_assoc]

theorem laurentMonomial_yExponent_mul_prod_invYWeights (N : Q.TaylorIndex →₀ ℕ) : Q.laurentMonomial (yExponent Q.isYDirection N) * (N.prod fun s e => Q.invYWeights s ^ e) = 1 := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), laurentMonomial, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  rcases i with a | j | j
  · simp [yExponent, isYDirection, invYWeights]
  · simp only [yExponent, isYDirection, invYWeights, coordUnit, Sum.elim_inr, Sum.elim_inl, if_true, Units.val_mk0, zpow_natCast, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Q.hy j))
  · simp [yExponent, isYDirection, invYWeights, coordUnit]

theorem fieldMonomial_yExponentPair (N : Q.TaylorIndex →₀ ℕ) : Q.fieldMonomial (yExponentPair Q.isYDirection N) = Q.laurentMonomial (yExponent Q.isYDirection N) := by
  rw [fieldMonomial, yExponentPair, zpow_zero, map_one, one_mul]

theorem coeffProdOneAddXZpow_coe (a : Q.TaylorIndex → ℤ) (N : Q.TaylorIndex →₀ ℕ) : ((coeffProdOneAddXZpow a N : Q.R) : K) = (coeffProdOneAddXZpow a N : K) :=
  map_coeff_prodOneAddXZpow Q.R.val.toRingHom a N

theorem fieldMonomial_yExponentPair_mul_coeff_taylor {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) (N : Q.TaylorIndex →₀ ℕ) :
    Q.fieldMonomial (yExponentPair Q.isYDirection N) * coeff N (Q.τ (Q.fieldMonomial p)) = ((coeffProdOneAddXZpow p.2 N : Q.R) : K) * Q.fieldMonomial p := by
  rw [taylor_fieldMonomial _ hp, coeff_C_mul, rescaleByInvY, coeff_rescale, fieldMonomial_yExponentPair, coeffProdOneAddXZpow_coe]
  have := Q.laurentMonomial_yExponent_mul_prod_invYWeights N
  calc Q.laurentMonomial (yExponent Q.isYDirection N) * (Q.fieldMonomial p * ((N.prod fun s e => Q.invYWeights s ^ e) * (coeffProdOneAddXZpow p.2 N : K)))
      = (Q.laurentMonomial (yExponent Q.isYDirection N) * (N.prod fun s e => Q.invYWeights s ^ e)) * ((coeffProdOneAddXZpow p.2 N : K) * Q.fieldMonomial p) := by ring
    _ = _ := by rw [this, one_mul]

theorem coeffProdOneAddXZpow_eq_zero_of_isWDirection {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) (N : Q.TaylorIndex →₀ ℕ) (hN : ∃ i, Q.isWDirection i = true ∧ N i ≠ 0) :
    (coeffProdOneAddXZpow p.2 N : Q.R) = 0 := by
  obtain ⟨i, hi, hNi⟩ := hN
  rcases i with a | j | j
  · simp [isWDirection] at hi
  · simp [isWDirection] at hi
  · exact coeff_prodOneAddXZpow_eq_zero p.2 _ (hp.2.2 j) N hNi

theorem yExponent_yPart {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) : yExponent Q.isYDirection (Q.yPart p) = fun i => if Q.isYDirection i then p.2 i else 0 := by
  funext i
  rcases i with a | j | j
  · simp [yExponent, isYDirection]
  · simp only [yExponent, isYDirection, yPart, Sum.elim_inr, Sum.elim_inl, if_true]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact Int.toNat_of_nonneg (hp.2.1 j)
  · simp [yExponent, isYDirection]

theorem yPart_spec {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) :
    (coeffProdOneAddXZpow p.2 (Q.yPart p) : Q.R) = 1 ∧ Q.IsExponent (p - yExponentPair Q.isYDirection (Q.yPart p)) ∧
      (∀ i, Q.isYDirection i = true → (p - yExponentPair Q.isYDirection (Q.yPart p)).2 i = 0) ∧ p = yExponentPair Q.isYDirection (Q.yPart p) + (p - yExponentPair Q.isYDirection (Q.yPart p)) := by
  have hB : (coeffProdOneAddXZpow p.2 (Q.yPart p) : Q.R) = 1 :=
    coeff_prodOneAddXZpow_toNat (k := Q.R) Q.isYDirection p.2 (fun i hi => by
      rcases i with a | j | j
      · simp [isYDirection] at hi
      · exact hp.2.1 j
      · simp [isYDirection] at hi)
  have he : p - yExponentPair Q.isYDirection (Q.yPart p) = (p.1, p.2 - fun i => if Q.isYDirection i then p.2 i else 0) := by
    rw [yExponentPair, yExponent_yPart _ hp]
    exact Prod.ext (sub_zero _) rfl
  refine ⟨hB, ?_, fun i hi => by rw [he]; simp [hi], by abel⟩
  rw [he]
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · have : (fun i => (p.2 - fun i => if Q.isYDirection i = true then p.2 i else 0) (Sum.inl i)) = fun i => p.2 (Sum.inl i) := by
      funext i; simp [isYDirection]
    show (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ p.1, fun i => (p.2 - fun i => if Q.isYDirection i = true then p.2 i else 0) (Sum.inl i)) ∈ Q.L.monoid
    rw [this]; exact hp.1
  · simp [isYDirection]
  · simp [isYDirection, hp.2.2 j]

end LogCoordTaylorData

theorem monomialsInSubalgebra : MonomialsInSubalgebra.{u} := by
  intro k K _ vk _ _ _ Q
  exact ⟨fun p hp => Q.fieldMonomial_mem hp, Q.fieldMonomial_add_eq_mul_fieldMonomial, Q.fieldMonomial_zero, fun p q hp hq => Q.isExponent_add hp hq, Q.isExponent_zero,
    Q.isExponent_zero_single, fun _ => Q.isExponent_one_zero⟩

theorem logHasseMonomialFormula : LogHasseMonomialFormula.{u} := by
  intro k K _ vk _ _ _ Q
  exact ⟨fun p hp N => Q.fieldMonomial_yExponentPair_mul_coeff_taylor hp N, fun p hp N hN => Q.coeffProdOneAddXZpow_eq_zero_of_isWDirection hp N hN, fun p hp => Q.yPart_spec hp⟩

end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
