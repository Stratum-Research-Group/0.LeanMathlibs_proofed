import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FontaineTheta
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.NewtonLimit
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Mathlib.RingTheory.WittVector.Complete
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm

universe u

variable {p : ℕ} [hp : Fact p.Prime]

section

variable {k : Type u} [CommRing k] [CharP k p] [PerfectRing k p] {D : Type*} [CommRing D]

noncomputable def teichmullerRingHom (f : WittVector p k →+* D) (hf : f (p : WittVector p k) = 0) : k →+* D :=
  (Ideal.Quotient.lift (Ideal.span {(p : WittVector p k)}) f (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hf, mul_zero])).comp (WittVector.quotientPEquiv (p := p) (k := k)).symm.toRingHom

theorem teichmullerRingHom_apply (f : WittVector p k →+* D) (hf : f (p : WittVector p k) = 0) (c : k) :
    teichmullerRingHom f hf c = f (WittVector.teichmuller p c) := by
  have h : (WittVector.quotientPEquiv (p := p) (k := k)).symm c =
      Ideal.Quotient.mk _ (WittVector.teichmuller p c) := by
    rw [RingEquiv.symm_apply_eq]
    show c = WittVector.constantCoeff (WittVector.teichmuller p c)
    rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [teichmullerRingHom, RingHom.comp_apply]
  erw [h]
  rw [Ideal.Quotient.lift_mk]

end

section

variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem mk_mem_span_pow_iff_untiltNorm_le (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (ϖ : O) (x : WittVector p O)
    (n : ℕ) : (Ideal.Quotient.mk (Ideal.span {ξ}) x) ∈
      Ideal.span {(Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ϖ))} ^ n ↔
        untiltNorm V ξ x ≤ V.v ϖ ^ n := by
  rw [Ideal.span_singleton_pow, ← map_pow, ← map_pow, ← map_pow V.v, (hN ξ hξ).2.2.2.1,
    Ideal.mem_span_singleton', Ideal.mem_span_pair]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hc
    obtain ⟨d, hd⟩ := hc
    exact ⟨c', -d, by rw [neg_mul, hd]; ring⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    exact ⟨-b, by rw [← hab]; ring⟩

theorem untiltRingNorm_le_of_mem_span_pow (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (ϖ : O)
    (y : UntiltRing V ξ) (n : ℕ)
    (hy : y ∈ Ideal.span {(Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ϖ))} ^ n) :
    untiltRingNorm V ξ y ≤ V.v ϖ ^ n := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [untiltRingNorm_mk V hN hξ]
  exact (mk_mem_span_pow_iff_untiltNorm_le V hN hξ ϖ x n).1 hy

theorem eq_zero_of_forall_le_pow {a t : ℝ≥0} (ht : t < 1) (h : ∀ n : ℕ, a ≤ t ^ n) : a = 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ha) ht
  exact absurd (h n) (not_le.2 hn)

theorem untiltRing_isAdicComplete (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hA : WittIsAdicComplete V)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (ϖ : O) (h0 : ϖ ≠ 0) (h1 : V.v ϖ < 1) :
    IsAdicComplete (Ideal.span {(Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ϖ))})
      (UntiltRing V ξ) := by
  set J := Ideal.span {(Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ϖ))}
  have ht0 : 0 < V.v ϖ := pos_iff_ne_zero.2 fun e => h0 (V.eq_zero _ e)
  have key : ∀ (x y : UntiltRing V ξ) n, x ≡ y [SMOD (J ^ n • ⊤ : Submodule (UntiltRing V ξ) (UntiltRing V ξ))] ↔
      ∀ x' y' : WittVector p O, Ideal.Quotient.mk _ x' = x → Ideal.Quotient.mk _ y' = y →
        untiltNorm V ξ (x' - y') ≤ V.v ϖ ^ n := by
    intro x y n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    constructor
    · intro h x' y' hx hy
      rw [← hx, ← hy, ← map_sub] at h
      exact (mk_mem_span_pow_iff_untiltNorm_le V hN hξ ϖ _ n).1 h
    · intro h
      obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_sub]
      exact (mk_mem_span_pow_iff_untiltNorm_le V hN hξ ϖ _ n).2 (h x' y' rfl rfl)
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    have h2 : untiltNorm V ξ x' = 0 := eq_zero_of_forall_le_pow h1 fun n => by
      simpa using (key _ 0 n).1 (hx n) x' 0 rfl (map_zero _)
    rw [Ideal.Quotient.eq_zero_iff_mem, ← (hN ξ hξ).2.2.2.2.1]
    exact h2
  · let z : ℕ → WittVector p O := fun j => Function.surjInv Ideal.Quotient.mk_surjective (f j)
    have hz : ∀ j, Ideal.Quotient.mk (Ideal.span {ξ}) (z j) = f j :=
      fun j => Function.surjInv_eq Ideal.Quotient.mk_surjective (f j)
    have hstep : ∀ j, untiltNorm V ξ (z (j + 1) - z j) ≤ V.v ϖ ^ j := by
      intro j
      have h := (key _ _ j).1 (hf (Nat.le_succ j)) (z j) (z (j + 1)) (hz j) (hz (j + 1))
      rw [← UnitBallSurjectivity.untiltNorm_neg hN hξ, neg_sub]
      exact h
    obtain ⟨Lm, hLm⟩ := NewtonApproximation.exists_limit_of_untiltNorm_succ_sub_le_pow hN hA hξ ht0 h1 z hstep
    refine ⟨Ideal.Quotient.mk _ Lm, fun n => (key _ _ n).2 fun x' y' hx hy => ?_⟩
    have e1 : x' - z n ∈ Ideal.span {ξ} := by rw [← Ideal.Quotient.eq, hx, hz]
    have e2 : y' - Lm ∈ Ideal.span {ξ} := by rw [← Ideal.Quotient.eq, hy]
    have e3 : (x' - y') - (z n - Lm) ∈ Ideal.span {ξ} := by
      have : (x' - y') - (z n - Lm) = (x' - z n) - (y' - Lm) := by ring
      rw [this]; exact Ideal.sub_mem _ e1 e2
    rw [(hN ξ hξ).2.2.2.2.2.2.1 _ _ e3, ← UnitBallSurjectivity.untiltNorm_neg hN hξ, neg_sub]
    exact hLm n

end

section

variable {Ω : Type*} [CommRing Ω]

theorem le_pow_of_mem_span_pow {nΩ : Ω → ℝ≥0} (hn : IsMulUltrametricSeminorm nΩ) (hn1 : ∀ a, nΩ a ≤ 1) (ϖ y : Ω) (n : ℕ)
    (hy : y ∈ Ideal.span {ϖ} ^ n) : nΩ y ≤ nΩ ϖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hy
  obtain ⟨c, rfl⟩ := hy
  rw [hn.2.2.1, seminorm_pow hn]
  exact mul_le_of_le_one_left (zero_le) (hn1 c)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction
