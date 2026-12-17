import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.NewtonLimit
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UltrametricSeminormCompletion

theorem le_of_forall_le_max_pow {a b c : ℝ≥0} (hc : c < 1) (h : ∀ n : ℕ, a ≤ max (c ^ n) b) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (lt_of_le_of_lt zero_le hab) hc
  exact absurd (h n) (not_le.2 (max_lt hn hab))

section
variable {S : Type*} [CommRing S] (f : S → ℝ≥0) (hmul : ∀ x y, f (x * y) = f x * f y)
  (hadd : ∀ x y, f (x + y) ≤ max (f x) (f y)) (h1 : f 1 = 1)
include hmul h1

theorem apply_neg (x : S) : f (-x) = f x := by
  have h : f (-1) ^ 2 = 1 ^ 2 := by rw [sq, ← hmul, neg_mul_neg, one_mul, h1, one_pow]
  have h' : f (-1) = 1 := (pow_left_inj₀ zero_le zero_le two_ne_zero).1 h
  rw [neg_eq_neg_one_mul, hmul, h', one_mul]

theorem apply_sub_comm (x y : S) : f (x - y) = f (y - x) := by
  rw [← neg_sub, apply_neg f hmul h1]

include hadd in
theorem apply_sub_le_max (x y z : S) : f (x - z) ≤ max (f (x - y)) (f (y - z)) := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]; exact hadd _ _

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsApproxLimit {V : PerfectCompleteValuation p O} {ξ : WittVector p O} {L R : Type*} [CommRing L] [CommRing R] (ψ : L →+* R)
    (η1 : L →+* UntiltRing V ξ) (w : R → ℝ≥0) (c : ℝ≥0) (r : R) (ℓ : UntiltRing V ξ) : Prop :=
  ∀ n : ℕ, ∃ x, w (r - ψ x) ≤ c ^ n ∧ untiltRingNorm V ξ (ℓ - η1 x) ≤ c ^ n

theorem exists_ringHom_untiltRingNorm_eq_of_dense (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {L R : Type*} [CommRing L] [CommRing R]
    (ψ : L →+* R) (η1 : L →+* UntiltRing V ξ) (w : R → ℝ≥0) (hw : IsMulUltrametricSeminorm w) (hw1 : ∀ x, w x ≤ 1)
    (hiso : ∀ x, untiltRingNorm V ξ (η1 x) = w (ψ x)) {c : ℝ≥0} (hc0 : 0 < c) (hc1 : c < 1)
    (hd : ∀ (r : R) (n : ℕ), ∃ x, w (r - ψ x) ≤ c ^ n) :
    ∃ η : R →+* UntiltRing V ξ, ∀ r, untiltRingNorm V ξ (η r) = w r := by
  classical
  have hN := ChartDistanceProperties.untiltNormIsValuation V
  have hA := wittIsAdicComplete V
  obtain ⟨hw0, hw1', hwm, hwa⟩ := hw
  have nm : ∀ x y, untiltRingNorm V ξ (x * y) = untiltRingNorm V ξ x * untiltRingNorm V ξ y := UntiltFieldNorm.untiltRingNorm_mul V ξ hN hξ
  have na : ∀ x y, untiltRingNorm V ξ (x + y) ≤ max (untiltRingNorm V ξ x) (untiltRingNorm V ξ y) := UntiltFieldNorm.untiltRingNorm_add_le_max V ξ hN hξ
  have n1 : untiltRingNorm V ξ 1 = 1 := UntiltFieldNorm.untiltRingNorm_one V ξ hN hξ
  have nle : ∀ x, untiltRingNorm V ξ x ≤ 1 := UntiltFieldNorm.untiltRingNorm_le_one V ξ hN hξ
  have nz : ∀ x, untiltRingNorm V ξ x = 0 ↔ x = 0 := UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ hN hξ
  have hex : ∀ r, ∃ ℓ, IsApproxLimit ψ η1 w c r ℓ := by
    intro r
    choose x hx using hd r
    let z : ℕ → WittVector p O := fun j => Function.surjInv Ideal.Quotient.mk_surjective (η1 (x j))
    have hzm : ∀ j, (Ideal.Quotient.mk (Ideal.span {ξ}) (z j)) = η1 (x j) := fun j =>
      Function.surjInv_eq (f := Ideal.Quotient.mk (Ideal.span {ξ})) _ _
    have hz : ∀ j, untiltNorm V ξ (z (j + 1) - z j) ≤ c ^ j := by
      intro j
      rw [← UntiltFieldNorm.untiltRingNorm_mk V ξ hN hξ, map_sub, hzm, hzm, ← map_sub, hiso, map_sub]
      refine (apply_sub_le_max w hwm hwa hw1' _ r _).trans (max_le ?_ (hx j))
      rw [apply_sub_comm w hwm hw1']
      exact (hx (j + 1)).trans (pow_le_pow_of_le_one zero_le hc1.le (Nat.le_succ j))
    obtain ⟨Lm, hLm⟩ := NewtonApproximation.exists_limit_of_untiltNorm_succ_sub_le_pow hN hA hξ hc0 hc1 z hz
    refine ⟨Ideal.Quotient.mk _ Lm, fun n => ⟨x n, hx n, ?_⟩⟩
    rw [← hzm, ← map_sub, UntiltFieldNorm.untiltRingNorm_mk V ξ hN hξ]; exact hLm n
  have hdiff : ∀ {r ℓ ℓ'}, IsApproxLimit ψ η1 w c r ℓ → IsApproxLimit ψ η1 w c r ℓ' → ∀ n : ℕ, untiltRingNorm V ξ (ℓ - ℓ') ≤ c ^ n := by
    intro r ℓ ℓ' h h' n
    obtain ⟨x, hx, hℓ⟩ := h n
    obtain ⟨x', hx', hℓ'⟩ := h' n
    refine (apply_sub_le_max _ nm na n1 _ (η1 x) _).trans (max_le hℓ ((apply_sub_le_max _ nm na n1 _ (η1 x') _).trans (max_le ?_ ?_)))
    · rw [← map_sub, hiso, map_sub]
      refine (apply_sub_le_max w hwm hwa hw1' _ r _).trans (max_le ?_ hx')
      rw [apply_sub_comm w hwm hw1']; exact hx
    · rw [apply_sub_comm _ nm n1]; exact hℓ'
  have huniq : ∀ {r ℓ ℓ'}, IsApproxLimit ψ η1 w c r ℓ → IsApproxLimit ψ η1 w c r ℓ' → ℓ = ℓ' := by
    intro r ℓ ℓ' h h'
    have : untiltRingNorm V ξ (ℓ - ℓ') ≤ 0 :=
      le_of_forall_le_max_pow hc1 (fun n => (hdiff h h' n).trans (le_max_left _ _))
    exact sub_eq_zero.1 ((nz _).1 (le_antisymm this zero_le))
  have hnorm : ∀ {r ℓ}, IsApproxLimit ψ η1 w c r ℓ → untiltRingNorm V ξ ℓ = w r := by
    intro r ℓ h
    refine le_antisymm (le_of_forall_le_max_pow hc1 fun n => ?_) (le_of_forall_le_max_pow hc1 fun n => ?_)
    · obtain ⟨x, hx, hℓ⟩ := h n
      have e : ℓ = (ℓ - η1 x) + η1 x := by ring
      have e2 : ψ x = -(r - ψ x) + r := by ring
      calc untiltRingNorm V ξ ℓ = untiltRingNorm V ξ ((ℓ - η1 x) + η1 x) := by rw [← e]
        _ ≤ max (untiltRingNorm V ξ (ℓ - η1 x)) (untiltRingNorm V ξ (η1 x)) := na _ _
        _ ≤ max (c ^ n) (w r) := by
          refine max_le (hℓ.trans (le_max_left _ _)) ?_
          rw [hiso, e2]; refine (hwa _ _).trans (max_le_max ?_ le_rfl)
          rw [apply_neg w hwm hw1']; exact hx
    · obtain ⟨x, hx, hℓ⟩ := h n
      have e : r = (r - ψ x) + ψ x := by ring
      have e2 : η1 x = -(ℓ - η1 x) + ℓ := by ring
      calc w r = w ((r - ψ x) + ψ x) := by rw [← e]
        _ ≤ max (w (r - ψ x)) (w (ψ x)) := hwa _ _
        _ ≤ max (c ^ n) (untiltRingNorm V ξ ℓ) := by
          refine max_le (hx.trans (le_max_left _ _)) ?_
          rw [← hiso, e2]; refine (na _ _).trans (max_le_max ?_ le_rfl)
          rw [apply_neg _ nm n1]; exact hℓ
  have hadd' : ∀ {r r' ℓ ℓ'}, IsApproxLimit ψ η1 w c r ℓ → IsApproxLimit ψ η1 w c r' ℓ' →
      IsApproxLimit ψ η1 w c (r + r') (ℓ + ℓ') := by
    intro r r' ℓ ℓ' h h' n
    obtain ⟨x, hx, hℓ⟩ := h n
    obtain ⟨x', hx', hℓ'⟩ := h' n
    refine ⟨x + x', ?_, ?_⟩
    · have e : r + r' - ψ (x + x') = (r - ψ x) + (r' - ψ x') := by rw [map_add]; ring
      rw [e]; exact (hwa _ _).trans (max_le hx hx')
    · have e : ℓ + ℓ' - η1 (x + x') = (ℓ - η1 x) + (ℓ' - η1 x') := by rw [map_add]; ring
      rw [e]; exact (na _ _).trans (max_le hℓ hℓ')
  have hmul' : ∀ {r r' ℓ ℓ'}, IsApproxLimit ψ η1 w c r ℓ → IsApproxLimit ψ η1 w c r' ℓ' →
      IsApproxLimit ψ η1 w c (r * r') (ℓ * ℓ') := by
    intro r r' ℓ ℓ' h h' n
    obtain ⟨x, hx, hℓ⟩ := h n
    obtain ⟨x', hx', hℓ'⟩ := h' n
    refine ⟨x * x', ?_, ?_⟩
    · have e : r * r' - ψ (x * x') = r * (r' - ψ x') + (r - ψ x) * ψ x' := by rw [map_mul]; ring
      rw [e]; refine (hwa _ _).trans (max_le ?_ ?_)
      · rw [hwm]; exact (mul_le_of_le_one_left zero_le (hw1 r)).trans hx'
      · rw [hwm]; exact (mul_le_of_le_one_right zero_le (hw1 _)).trans hx
    · have e : ℓ * ℓ' - η1 (x * x') = ℓ * (ℓ' - η1 x') + (ℓ - η1 x) * η1 x' := by rw [map_mul]; ring
      rw [e]; refine (na _ _).trans (max_le ?_ ?_)
      · rw [nm]; exact (mul_le_of_le_one_left zero_le (nle ℓ)).trans hℓ'
      · rw [nm]; exact (mul_le_of_le_one_right zero_le (nle _)).trans hℓ
  have hone : IsApproxLimit ψ η1 w c 1 1 := fun n =>
    ⟨1, by rw [map_one, sub_self, hw0]; exact zero_le, by rw [map_one, sub_self, (nz 0).2 rfl]; exact zero_le⟩
  have hzero : IsApproxLimit ψ η1 w c 0 0 := fun n =>
    ⟨0, by rw [map_zero, sub_self, hw0]; exact zero_le, by rw [map_zero, sub_self, (nz 0).2 rfl]; exact zero_le⟩
  choose E hE using hex
  let η : R →+* UntiltRing V ξ :=
    { toFun := E
      map_one' := huniq (hE 1) hone
      map_mul' := fun a b => huniq (hE (a * b)) (hmul' (hE a) (hE b))
      map_zero' := huniq (hE 0) hzero
      map_add' := fun a b => huniq (hE (a + b)) (hadd' (hE a) (hE b)) }
  exact ⟨η, fun r => hnorm (hE r)⟩

end

section
variable {R : Type*} [CommRing R]

theorem isMulUltrametricSeminorm_le_of_mem_span (w : R → ℝ≥0) (hw : IsMulUltrametricSeminorm w) (hw1 : ∀ x, w x ≤ 1) (G : Set R) (c : ℝ≥0)
    (hG : ∀ g ∈ G, w g ≤ c) : ∀ x ∈ Ideal.span G, w x ≤ c := by
  obtain ⟨hw0, -, hwm, hwa⟩ := hw
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => rw [hw0]; exact zero_le
  | add x y _ _ hx hy => exact (hwa x y).trans (max_le hx hy)
  | smul a x _ hx => rw [smul_eq_mul, hwm]; exact (mul_le_of_le_one_left zero_le (hw1 a)).trans hx

theorem isMulUltrametricSeminorm_le_pow_of_mem_pow (w : R → ℝ≥0) (hw : IsMulUltrametricSeminorm w) (hw1 : ∀ x, w x ≤ 1) (I : Ideal R) (c : ℝ≥0)
    (hI : ∀ x ∈ I, w x ≤ c) : ∀ n : ℕ, ∀ x ∈ I ^ n, w x ≤ c ^ n := by
  obtain ⟨hw0, -, hwm, hwa⟩ := hw
  intro n
  induction n with
  | zero => intro x _; rw [pow_zero]; exact hw1 x
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [hwm, pow_succ]; exact mul_le_mul' (ih a ha) (hI b hb)
    · intro x y hx hy
      exact (hwa x y).trans (max_le hx hy)

theorem exists_sub_mem_pow_succ_of_mem_pow (B : Subring R) (I : Ideal R) (G : Set R) (hIG : I = Ideal.span G) (hGB : ∀ g ∈ G, g ∈ B)
    (h1 : ∀ r, ∃ b ∈ B, r - b ∈ I) : ∀ n : ℕ, ∀ d ∈ I ^ n, ∃ b ∈ B, d - b ∈ I ^ (n + 1) := by
  intro n
  induction n with
  | zero => intro d _; rw [zero_add, pow_one]; exact h1 d
  | succ n ih =>
    have key : ∀ z ∈ Ideal.span G, ∀ y ∈ I ^ n, ∃ b ∈ B, y * z - b ∈ I ^ (n + 1 + 1) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem g hg =>
        intro y hy
        obtain ⟨b, hb, hyb⟩ := ih y hy
        refine ⟨b * g, B.mul_mem hb (hGB g hg), ?_⟩
        have e : y * g - b * g = (y - b) * g := by ring
        rw [e, pow_succ _ (n + 1)]
        exact Ideal.mul_mem_mul hyb (hIG ▸ Ideal.subset_span hg)
      | zero => intro y _; exact ⟨0, B.zero_mem, by rw [mul_zero, sub_zero]; exact Submodule.zero_mem _⟩
      | add z1 z2 _ _ h1' h2' =>
        intro y hy
        obtain ⟨b1, hb1, e1⟩ := h1' y hy
        obtain ⟨b2, hb2, e2⟩ := h2' y hy
        refine ⟨b1 + b2, B.add_mem hb1 hb2, ?_⟩
        have e : y * (z1 + z2) - (b1 + b2) = (y * z1 - b1) + (y * z2 - b2) := by ring
        rw [e]; exact Submodule.add_mem _ e1 e2
      | smul a z _ hz' =>
        intro y hy
        obtain ⟨b, hb, e1⟩ := hz' (y * a) (Ideal.mul_mem_right a _ hy)
        refine ⟨b, hb, ?_⟩
        have e : y * (a • z) = y * a * z := by rw [smul_eq_mul]; ring
        rw [e]; exact e1
    intro d hd
    rw [pow_succ] at hd
    refine Submodule.mul_induction_on hd ?_ ?_
    · intro y hy z hz
      exact key z (hIG ▸ hz) y hy
    · intro x y ⟨b1, hb1, e1⟩ ⟨b2, hb2, e2⟩
      refine ⟨b1 + b2, B.add_mem hb1 hb2, ?_⟩
      have e : x + y - (b1 + b2) = (x - b1) + (y - b2) := by ring
      rw [e]; exact Submodule.add_mem _ e1 e2

theorem exists_sub_mem_pow_of_exists_sub_mem (B : Subring R) (I : Ideal R) (G : Set R) (hIG : I = Ideal.span G) (hGB : ∀ g ∈ G, g ∈ B)
    (h1 : ∀ r, ∃ b ∈ B, r - b ∈ I) : ∀ (n : ℕ) (r : R), ∃ b ∈ B, r - b ∈ I ^ n := by
  intro n
  induction n with
  | zero => intro r; exact ⟨0, B.zero_mem, by rw [pow_zero, Ideal.one_eq_top]; trivial⟩
  | succ n ih =>
    intro r
    obtain ⟨b, hb, hrb⟩ := ih r
    obtain ⟨b', hb', e⟩ := exists_sub_mem_pow_succ_of_mem_pow B I G hIG hGB h1 n _ hrb
    refine ⟨b + b', B.add_mem hb hb', ?_⟩
    have e2 : r - (b + b') = r - b - b' := by ring
    rw [e2]; exact e

theorem isUnit_of_isUnit_mk (I : Ideal R) (hI : I ≤ (⊥ : Ideal R).jacobson) {x : R}
    (hx : IsUnit (Ideal.Quotient.mk I x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h : x * y0 - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hy, map_one, sub_self]
  have := (Ideal.mem_jacobson_bot.1 (hI h)) 1
  rw [mul_one, sub_add_cancel] at this
  exact isUnit_of_mul_isUnit_left this

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UltrametricSeminormCompletion
