import Mathlib
import Foliation.CodimOne.Local.DerivationExponentialFlow
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations

universe u v w

open MvPowerSeries Foliation.CodimOne.Local

namespace Foliation.AllRanks.Local.Slicing

section Tw

variable {A L : Type*} [CommRing A] [CommRing L] (φ : A →+* L)

structure IsTwistedDerivation (D : A → L) : Prop where
  map_add : ∀ x y, D (x + y) = D x + D y
  map_mul : ∀ x y, D (x * y) = φ x * D y + φ y * D x

variable {φ}

theorem IsTwistedDerivation.map_zero {D : A → L} (h : IsTwistedDerivation φ D) : D 0 = 0 := by
  have := h.map_add 0 0
  rw [add_zero] at this
  exact (left_eq_add.mp this)

theorem IsTwistedDerivation.map_one {D : A → L} (h : IsTwistedDerivation φ D) : D 1 = 0 := by
  have h1 := h.map_mul 1 1
  rw [_root_.mul_one, _root_.map_one, _root_.one_mul] at h1
  exact (left_eq_add.mp h1)

theorem IsTwistedDerivation.map_neg {D : A → L} (h : IsTwistedDerivation φ D) (x : A) : D (-x) = - D x := by
  have := h.map_add x (-x)
  rw [add_neg_cancel, h.map_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem IsTwistedDerivation.map_sub {D : A → L} (h : IsTwistedDerivation φ D) (x y : A) : D (x - y) = D x - D y := by
  rw [sub_eq_add_neg, h.map_add, h.map_neg, ← sub_eq_add_neg]

theorem IsTwistedDerivation.map_natCast {D : A → L} (h : IsTwistedDerivation φ D) (n : ℕ) : D (n : A) = 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact h.map_zero
  | succ n ih => rw [Nat.cast_succ, h.map_add, ih, h.map_one, add_zero]

theorem IsTwistedDerivation.map_pow_succ {D : A → L} (h : IsTwistedDerivation φ D) (a : A) (n : ℕ) :
    D (a ^ (n + 1)) = ((n + 1 : ℕ) : L) * φ a ^ n * D a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, h.map_mul, ih, map_pow]
    push_cast
    ring

theorem IsTwistedDerivation.map_sum {D : A → L} (h : IsTwistedDerivation φ D) {ι : Type*} (s : Finset ι) (f : ι → A) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, h.map_add, ih, Finset.sum_insert ha]

theorem IsTwistedDerivation.map_mul_natCast {D : A → L} (h : IsTwistedDerivation φ D) (c : A) (n : ℕ) : D (c * n) = (n : L) * D c := by
  rw [h.map_mul, h.map_natCast, MulZeroClass.mul_zero, zero_add, _root_.map_natCast]

theorem IsTwistedDerivation.map_eval {D : A → L} (h : IsTwistedDerivation φ D) (q : Polynomial A) (a : A) :
    D (q.eval a) = (q.sum fun n c => D c * φ a ^ n) + φ (q.derivative.eval a) * D a := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [Polynomial.eval_add, h.map_add, hp, hr, Polynomial.derivative_add, Polynomial.eval_add, _root_.map_add,
      Polynomial.sum_add_index]
    · ring
    · intro i; rw [h.map_zero, MulZeroClass.zero_mul]
    · intro i c₁ c₂; rw [h.map_add, _root_.add_mul]
  | monomial n c =>
    rw [Polynomial.eval_monomial, Polynomial.sum_monomial_index, Polynomial.derivative_monomial,
      Polynomial.eval_monomial]
    · cases n with
      | zero => simp
      | succ n =>
        rw [h.map_mul, h.map_pow_succ, _root_.map_mul, _root_.map_mul, map_pow, _root_.map_natCast, map_pow]
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    · rw [h.map_zero, MulZeroClass.zero_mul]

theorem IsTwistedDerivation.sum_congr_coeff {D₁ D₂ : A → L} (q : Polynomial A) (a : A) (hc : ∀ n, D₁ (q.coeff n) = D₂ (q.coeff n)) :
    (q.sum fun n c => D₁ c * φ a ^ n) = (q.sum fun n c => D₂ c * φ a ^ n) := by
  unfold Polynomial.sum
  exact Finset.sum_congr rfl (fun n _ => by dsimp only; rw [hc n])

theorem twistedDerivation_eq_of_eval {L : Type*} [Field L] {φ : A →+* L} {D₁ D₂ : A → L} (h₁ : IsTwistedDerivation φ D₁)
    (h₂ : IsTwistedDerivation φ D₂) (q : Polynomial A) (a : A) (hc : ∀ n, D₁ (q.coeff n) = D₂ (q.coeff n))
    (hq : D₁ (q.eval a) = D₂ (q.eval a)) (hd : φ (q.derivative.eval a) ≠ 0) : D₁ a = D₂ a := by
  rw [h₁.map_eval, h₂.map_eval, IsTwistedDerivation.sum_congr_coeff q a hc] at hq
  exact mul_left_cancel₀ hd (add_left_cancel hq)

theorem twistedDerivation_eq_of_isAlgebraic [IsDomain A] [CharZero A] {L : Type*} [Field L] {φ : A →+* L} (hφ : Function.Injective φ)
    {D₁ D₂ : A → L} (h₁ : IsTwistedDerivation φ D₁) (h₂ : IsTwistedDerivation φ D₂) (a : A) :
    ∀ (q : Polynomial A), q ≠ 0 → q.eval a = 0 → (∀ n, D₁ (q.coeff n) = D₂ (q.coeff n)) → D₁ a = D₂ a := by
  intro q
  induction hdeg : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ d ih =>
    intro hq0 hqa hc
    by_cases hd : (q.derivative).eval a = 0
    · have hdeg0 : q.natDegree ≠ 0 := by
        intro h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hqa hq0
        rw [Polynomial.eval_C] at hqa
        exact hq0 (by rw [hqa, map_zero])
      have hder0 : q.derivative ≠ 0 := by
        intro h0
        exact hdeg0 (Polynomial.derivative_eq_zero.mp h0)
      refine ih _ ?_ q.derivative rfl hder0 hd ?_
      · rw [← hdeg]; exact Polynomial.natDegree_derivative_lt hdeg0
      · intro n
        rw [Polynomial.coeff_derivative]
        have e : q.coeff (n + 1) * ((n : A) + 1) = q.coeff (n + 1) * ((n + 1 : ℕ) : A) := by push_cast; ring
        rw [e, h₁.map_mul_natCast, h₂.map_mul_natCast, hc]
    · refine twistedDerivation_eq_of_eval h₁ h₂ q a hc ?_ ?_
      · rw [hqa, h₁.map_zero, h₂.map_zero]
      · intro h0; exact hd (hφ (by rw [h0, map_zero]))

end Tw

section Cont

theorem isTwistedDerivation_of_derivation {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (D : Derivation k A A) :
    IsTwistedDerivation (RingHom.id A) D :=
  ⟨fun x y => map_add D x y, fun x y => by rw [D.leibniz, smul_eq_mul, smul_eq_mul]; rfl⟩

theorem isTwistedDerivation_of_derivation_algebraMap {k A F : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing F] [Algebra A F] [Module k F]
    (D : Derivation k A F) : IsTwistedDerivation (algebraMap A F) D :=
  ⟨fun x y => map_add D x y, fun x y => by rw [D.leibniz, Algebra.smul_def, Algebra.smul_def]⟩

theorem IsTwistedDerivation.map_mem_pow {A : Type*} [CommRing A] {D : A → A} (h : IsTwistedDerivation (RingHom.id A) D) (I : Ideal A) :
    ∀ (n : ℕ) (x : A), x ∈ I ^ (n + 1) → D x ∈ I ^ n
  | 0, x, _ => by simp
  | n + 1, x, hx => by
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [h.map_mul]
      simp only [RingHom.id_apply]
      refine add_mem ?_ ?_
      · rw [pow_succ']; exact Ideal.mul_mem_mul ha (map_mem_pow h I n b hb)
      · exact Ideal.mul_mem_right _ _ hb
    · intro x y hx hy; rw [h.map_add]; exact add_mem hx hy

end Cont

section Dense

variable {k : Type*} [Field k] {κ : Type*} [Field κ] [Algebra k κ] {σ : Type*} [Fintype σ]

theorem mvPowerSeries_derivation_eq_zero_of_dense (D : Derivation k (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)))
    (G : MvPowerSeries σ κ) (hG : G ≠ 0)
    (hGD : ∀ x, ∃ y, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) G * D x =
      algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) y)
    (S : Set (MvPowerSeries σ κ)) (hS : ∀ f (N : ℕ), ∃ s ∈ S, f - s ∈ varsIdeal σ κ ^ N) (h0 : ∀ s ∈ S, D s = 0) :
    D = 0 := by
  set ι := algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ))
  have hinj : Function.Injective ι :=
    IsFractionRing.injective (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ))
  set T : MvPowerSeries σ κ → MvPowerSeries σ κ := fun x => Classical.choose (hGD x) with hTdef
  have hT : ∀ x, ι (T x) = ι G * D x := fun x => (Classical.choose_spec (hGD x)).symm
  have hD := isTwistedDerivation_of_derivation_algebraMap D
  have hTw : IsTwistedDerivation (RingHom.id _) T := by
    refine ⟨fun x y => hinj ?_, fun x y => hinj ?_⟩
    · rw [map_add, hT, hT, hT, hD.map_add]; ring
    · simp only [RingHom.id_apply]
      rw [map_add, map_mul, map_mul, hT, hT, hT, hD.map_mul]; ring
  have hTS : ∀ s ∈ S, T s = 0 := fun s hs => hinj (by rw [hT, h0 s hs, MulZeroClass.mul_zero, map_zero])
  have hTz : ∀ x, T x = 0 := by
    intro x
    apply eq_of_forall_sub_mem_varsIdeal_pow
    intro N
    obtain ⟨s, hs, hxs⟩ := hS x (N + 1)
    have := hTw.map_mem_pow (varsIdeal σ κ) N _ hxs
    rw [hTw.map_sub, hTS s hs, sub_zero] at this
    rwa [sub_zero]
  ext x
  have h1 := hT x
  rw [hTz x, map_zero] at h1
  have hG' : ι G ≠ 0 := fun h => hG (hinj (by rw [h, map_zero]))
  rw [Derivation.zero_apply]
  exact (mul_eq_zero.mp h1.symm).resolve_left hG'

end Dense

section Flow

variable {V W : Type*} [Fintype V] [Fintype W] {κ κ₂ : Type*} [Field κ] [Field κ₂]

theorem twistedDerivation_eq_zero_of_flow (β : MvPowerSeries V κ →+* MvPowerSeries W κ₂) (Δ : MvPowerSeries V κ → MvPowerSeries W κ₂)
    (hΔ : IsTwistedDerivation β Δ) (hcont : ∀ N : ℕ, ∃ M : ℕ, ∀ x ∈ varsIdeal V κ ^ M, Δ x ∈ varsIdeal W κ₂ ^ N)
    (Φ : MvPowerSeries V κ → MvPowerSeries V κ) (hadd : ∀ f g, Φ (f + g) = Φ f + Φ g)
    (hpow : ∀ (N : ℕ) f, f ∈ varsIdeal V κ ^ N → Φ f ∈ varsIdeal V κ ^ N) (u : MvPowerSeries V κ)
    (hsub : ∀ f, Φ f - f ∈ Ideal.span {u}) (hβu : β u ∈ varsIdeal W κ₂) (hΔu : Δ u = 0)
    (S : Set (MvPowerSeries V κ)) (hS : ∀ f (M : ℕ), ∃ s ∈ S, f - s ∈ varsIdeal V κ ^ M)
    (hΔS : ∀ s ∈ S, Δ (Φ s) = 0) : ∀ f, Δ f = 0 := by
  have step1 : ∀ g, Δ (Φ g) = 0 := by
    intro g
    apply eq_of_forall_sub_mem_varsIdeal_pow
    intro N
    obtain ⟨M, hM⟩ := hcont N
    obtain ⟨s, hs, hgs⟩ := hS g M
    have e : Φ g = Φ (g - s) + Φ s := by rw [← hadd, sub_add_cancel]
    rw [e, hΔ.map_add, hΔS s hs, add_zero, sub_zero]
    exact hM _ (hpow M _ hgs)
  have step2 : ∀ f, ∃ c, Δ f = -(β u * Δ c) := by
    intro f
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hsub f)
    refine ⟨c, ?_⟩
    have e : f = Φ f - c * u := by rw [hc]; ring
    rw [e, hΔ.map_sub, step1, hΔ.map_mul, hΔu]
    ring
  have step3 : ∀ (n : ℕ) f, Δ f ∈ varsIdeal W κ₂ ^ n := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      obtain ⟨c, hc⟩ := step2 f
      rw [hc, pow_succ']
      exact neg_mem (Ideal.mul_mem_mul hβu (ih c))
  intro f
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  rw [sub_zero]; exact step3 N f

end Flow

section Gens

variable {V W : Type*} [Fintype V] [Fintype W] {κ κ₂ : Type*} [Field κ] [Field κ₂]

theorem twistedDerivation_eq_zero_of_C_X (β : MvPowerSeries V κ →+* MvPowerSeries W κ₂) (Δ : MvPowerSeries V κ → MvPowerSeries W κ₂)
    (hΔ : IsTwistedDerivation β Δ) (hcont : ∀ N : ℕ, ∃ M : ℕ, ∀ x ∈ varsIdeal V κ ^ M, Δ x ∈ varsIdeal W κ₂ ^ N)
    (hC : ∀ c, Δ (MvPowerSeries.C c) = 0) (hX : ∀ v, Δ (X v) = 0) : ∀ f, Δ f = 0 := by
  have hpoly : ∀ p : MvPolynomial V κ, Δ (p : MvPowerSeries V κ) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C]; exact hC a
    | add p q hp hq => rw [MvPolynomial.coe_add, hΔ.map_add, hp, hq, add_zero]
    | mul_X p v hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, hΔ.map_mul, hp, hX, MulZeroClass.mul_zero, MulZeroClass.mul_zero, add_zero]
  refine twistedDerivation_eq_zero_of_flow β Δ hΔ hcont id (fun f g => rfl) (fun N f hf => hf) 0
    (fun f => by rw [id, sub_self]; exact Ideal.zero_mem _) (by rw [map_zero]; exact Ideal.zero_mem _) hΔ.map_zero
    (Set.range (fun p : MvPolynomial V κ => (p : MvPowerSeries V κ))) ?_ ?_
  · intro f M
    refine ⟨(truncTotal M f : MvPowerSeries V κ), ⟨_, rfl⟩, ?_⟩
    have := CodimOne.PowerSeries.sub_truncTotal_mem_pow M f
    rwa [CodimOne.PowerSeries.maximalIdeal_eq_span_X] at this
  · rintro _ ⟨p, rfl⟩; exact hpoly p

end Gens

section Mero

variable {k : Type*} [Field k] {Rb : Type*} [CommRing Rb] [IsDomain Rb] [Algebra k Rb]

def HasCommonDenominator (D : Derivation k Rb (FractionRing Rb)) : Prop :=
  ∃ G : Rb, G ≠ 0 ∧ ∀ x, ∃ y, algebraMap Rb (FractionRing Rb) G * D x = algebraMap Rb (FractionRing Rb) y

theorem hasCommonDenominator_zero : HasCommonDenominator (0 : Derivation k Rb (FractionRing Rb)) :=
  ⟨1, one_ne_zero, fun x => ⟨0, by rw [Derivation.zero_apply, MulZeroClass.mul_zero, map_zero]⟩⟩

theorem HasCommonDenominator.add {D₁ D₂ : Derivation k Rb (FractionRing Rb)} (h₁ : HasCommonDenominator D₁) (h₂ : HasCommonDenominator D₂) :
    HasCommonDenominator (D₁ + D₂) := by
  obtain ⟨G1, hG1, f1⟩ := h₁
  obtain ⟨G2, hG2, f2⟩ := h₂
  refine ⟨G1 * G2, mul_ne_zero hG1 hG2, fun x => ?_⟩
  obtain ⟨y1, hy1⟩ := f1 x
  obtain ⟨y2, hy2⟩ := f2 x
  refine ⟨G2 * y1 + G1 * y2, ?_⟩
  rw [Derivation.add_apply, map_add, map_mul, map_mul, map_mul, ← hy1, ← hy2]; ring

theorem HasCommonDenominator.sub {D₁ D₂ : Derivation k Rb (FractionRing Rb)} (h₁ : HasCommonDenominator D₁) (h₂ : HasCommonDenominator D₂) :
    HasCommonDenominator (D₁ - D₂) := by
  obtain ⟨G1, hG1, f1⟩ := h₁
  obtain ⟨G2, hG2, f2⟩ := h₂
  refine ⟨G1 * G2, mul_ne_zero hG1 hG2, fun x => ?_⟩
  obtain ⟨y1, hy1⟩ := f1 x
  obtain ⟨y2, hy2⟩ := f2 x
  refine ⟨G2 * y1 - G1 * y2, ?_⟩
  rw [Derivation.sub_apply, map_sub, map_mul, map_mul, map_mul, ← hy1, ← hy2]; ring

theorem HasCommonDenominator.smul (c : FractionRing Rb) {D : Derivation k Rb (FractionRing Rb)} (h : HasCommonDenominator D) :
    HasCommonDenominator (c • D) := by
  obtain ⟨G, hG, f⟩ := h
  obtain ⟨⟨nn, dd⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors Rb) c
  have hd0 : (dd : Rb) ≠ 0 := nonZeroDivisors.ne_zero dd.2
  refine ⟨G * dd, mul_ne_zero hG hd0, fun x => ?_⟩
  obtain ⟨y, hy⟩ := f x
  refine ⟨nn * y, ?_⟩
  simp only at hnd
  rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_mul, ← hnd, ← hy]; ring

theorem hasCommonDenominator_sum {ι : Type*} (s : Finset ι) (D : ι → Derivation k Rb (FractionRing Rb)) (h : ∀ i ∈ s, HasCommonDenominator (D i)) :
    HasCommonDenominator (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hasCommonDenominator_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem hasCommonDenominator_compDer (T : Derivation k Rb Rb) :
    HasCommonDenominator ((Algebra.linearMap Rb (FractionRing Rb)).compDer T) :=
  ⟨1, one_ne_zero, fun x => ⟨T x, by rw [map_one, _root_.one_mul]; rfl⟩⟩

end Mero

end Foliation.AllRanks.Local.Slicing
