import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.JacobianNormOfPolydiscSection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicApproximationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointLiftRadius
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.DistinguishedPowerSeriesSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TeichmullerMonomialUnits
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance MvPowerSeries NNReal
universe u w

section
variable {R : Type*} [CommRing R] {σ : Type*}

theorem isAdicComplete_quotient_span_of_constantCoeff (q : R) [IsAdicComplete (Ideal.span {q}) R] (Φ : MvPowerSeries σ R)
    (hξ : ∀ (x : R) (M : ℕ), constantCoeff Φ * x ∈ Ideal.span {q} ^ M → x ∈ Ideal.span {q} ^ (M - 1)) :
    IsAdicComplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {Φ}) (C q)}) (MvPowerSeries σ R ⧸ Ideal.span {Φ}) := by
  classical
  set mk := Ideal.Quotient.mk (Ideal.span {Φ})
  have hpow : ∀ (x : MvPowerSeries σ R ⧸ Ideal.span {Φ}) (n : ℕ),
      x ∈ (Ideal.span {mk (C q)} ^ n • ⊤ :
        Submodule (MvPowerSeries σ R ⧸ Ideal.span {Φ}) (MvPowerSeries σ R ⧸ Ideal.span {Φ})) ↔ ∃ w, x = mk (C q) ^ n * w := by
    intro x n
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨w, hw⟩; exact ⟨w, by rw [← hw, mul_comm]⟩
    · rintro ⟨w, hw⟩; exact ⟨w, by rw [hw, mul_comm]⟩
  have hcoeff : ∀ (c : R) (w : MvPowerSeries σ R) (d : σ →₀ ℕ), coeff d (C c * w) = c * coeff d w :=
    fun c w d => coeff_C_mul d w c
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DistinguishedQuotientHausdorff.mem_span_of_adic_approx q Φ F hξ fun k => ?_
    have hk := hx k
    rw [SModEq.sub_mem, sub_zero, hpow] at hk
    obtain ⟨w, hw⟩ := hk
    obtain ⟨W, rfl⟩ := Ideal.Quotient.mk_surjective w
    have h1 : F - C q ^ k * W ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq, map_mul, map_pow]; exact hw
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 h1
    refine ⟨g, fun d => ?_⟩
    have e : F - Φ * g = C (q ^ k) * W := by rw [map_pow]; linear_combination -hg
    rw [e, hcoeff]
    refine Ideal.pow_le_pow_right (Nat.sub_le k d.degree) ?_
    rw [Ideal.span_singleton_pow]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · have hstep : ∀ N, ∃ w, f (N + 1) - f N = mk (C q) ^ N * w := by
      intro N
      have h := hf (Nat.le_succ N)
      rw [SModEq.sub_mem] at h
      obtain ⟨w, hw⟩ := (hpow _ _).1 h
      exact ⟨-w, by rw [mul_neg, ← hw]; ring⟩
    choose w hw using hstep
    choose W hW using fun N => Ideal.Quotient.mk_surjective (w N)
    obtain ⟨X0, hX0⟩ := Ideal.Quotient.mk_surjective (f 0)
    let P : ℕ → MvPowerSeries σ R := fun K => Nat.rec X0 (fun N PN => PN + C q ^ N * W N) K
    have hP0 : P 0 = X0 := rfl
    have hPs : ∀ N, P (N + 1) = P N + C q ^ N * W N := fun N => rfl
    have hPf : ∀ K, mk (P K) = f K := by
      intro K
      induction K with
      | zero => rw [hP0, hX0]
      | succ K ih => rw [hPs, map_add, ih, map_mul, map_pow, hW, ← hw]; ring
    have hPc : ∀ (d : σ →₀ ℕ) (K j : ℕ), coeff d (P (K + j)) - coeff d (P K) ∈ Ideal.span {q} ^ K := by
      intro d K j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc, hPs, map_add, ← map_pow, hcoeff]
        have e : coeff d (P (K + j)) + q ^ (K + j) * coeff d (W (K + j)) - coeff d (P K) =
            (coeff d (P (K + j)) - coeff d (P K)) + q ^ K * (q ^ j * coeff d (W (K + j))) := by ring
        rw [e]
        refine Ideal.add_mem _ ih (Ideal.mul_mem_right _ _ ?_)
        rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _
    have hlim : ∀ d : σ →₀ ℕ, ∃ L : R, ∀ K, coeff d (P K) - L ∈ Ideal.span {q} ^ K := by
      intro d
      obtain ⟨L, hL⟩ := (IsAdicComplete.toIsPrecomplete (I := Ideal.span {q}) (M := R)).prec
        (f := fun K => coeff d (P K)) (fun {m m'} hmm => by
          rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmm
          rw [← neg_sub]; exact Ideal.neg_mem_iff _ |>.2 (hPc d m j))
      refine ⟨L, fun K => ?_⟩
      have := hL K
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
    choose L hL using hlim
    let G : MvPowerSeries σ R := fun d => L d
    have hG : ∀ d, coeff d G = L d := fun _ => rfl
    refine ⟨mk G, fun K => ?_⟩
    have hdiv : ∀ d, ∃ c, coeff d (G - P K) = q ^ K * c := by
      intro d
      have h := hL d K
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨-c, by rw [map_sub, hG]; linear_combination hc⟩
    choose c hc using hdiv
    let H : MvPowerSeries σ R := fun d => c d
    have e : G - P K = C (q ^ K) * H := by
      ext d; rw [hcoeff, hc]; rfl
    rw [SModEq.sub_mem, hpow, ← hPf K]
    refine ⟨mk (-H), ?_⟩
    have e' : P K - G = C q ^ K * -H := by rw [← map_pow, mul_neg, ← e]; ring
    rw [← map_sub, e', map_mul, map_pow]

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem mem_span_teichmuller_pow_pred_of_mul_mem (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (d : O) (hd : d ≠ 0) :
    ∀ (x : WittVector p O) (M : ℕ), ξ * x ∈ Ideal.span {WittVector.teichmuller p d} ^ M →
      x ∈ Ideal.span {WittVector.teichmuller p d} ^ (M - 1) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.isDomain V
  intro x M hx
  refine Ideal.pow_le_pow_right (Nat.sub_le M 1) ?_
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  obtain ⟨hT, hmul, -, -, hzero, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have h0 : untiltNorm V ξ (y * WittVector.teichmuller p d ^ M) = 0 := by
    rw [hy, hzero]; exact Ideal.mem_span_singleton'.2 ⟨x, mul_comm _ _⟩
  rw [hmul, ← map_pow, hT, map_pow] at h0
  have hv : V.v d ^ M ≠ 0 := pow_ne_zero _ (fun h => hd (V.eq_zero _ h))
  have hy0 := (hzero y).1 ((mul_eq_zero.1 h0).resolve_right hv)
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.1 hy0
  refine ⟨k, ?_⟩
  have hξ0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.ne_zero_of_isDistinguished V hξ
  apply mul_left_cancel₀ hξ0
  rw [← hy]; ring

theorem isAdicComplete_quotient_span_distinguished (V : PerfectCompleteValuation p O) {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O))
    (hΦ : IsDistinguished V (constantCoeff Φ))
    (d : O) (hd : d ≠ 0) (hd1 : V.v d < 1) :
    IsAdicComplete (Ideal.span {(Ideal.Quotient.mk (Ideal.span {Φ})
        (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p d)))})
      (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}) := by
  have : IsAdicComplete (Ideal.span {WittVector.teichmuller p d}) (WittVector p O) :=
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V d hd hd1
  rw [← MvPowerSeries.c_eq_algebraMap]
  exact isAdicComplete_quotient_span_of_constantCoeff (WittVector.teichmuller p d) Φ (mem_span_teichmuller_pow_pred_of_mul_mem V hΦ d hd)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TeichmullerMonomialUnits
