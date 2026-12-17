import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.WeightZeroCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.CompletedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion
universe u

variable {J : ℕ} {S : Type u} [CommRing S] {I : Ideal S} (𝒢 : GradedModPowers S I J)

noncomputable def homogeneousProj (M : ℕ) (l : Fin J → ℤ) : S ⧸ I ^ M →+ S ⧸ I ^ M :=
  letI := 𝒢.graded M
  GradedRing.proj (GradingModPowers.pieceModPow 𝒢 M) l

theorem homogeneousProj_mk_of_mem (M : ℕ) {l : Fin J → ℤ} {s : S} (hs : s ∈ 𝒢.𝒜 l) :
    homogeneousProj 𝒢 M l (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ s := by
  letI := 𝒢.graded M
  exact DirectSum.decompose_of_mem_same (GradingModPowers.pieceModPow 𝒢 M) (GradingModPowers.mk_mem_pieceModPow 𝒢 M hs)

theorem homogeneousProj_mk_of_ne (M : ℕ) {l w : Fin J → ℤ} {s : S} (hs : s ∈ 𝒢.𝒜 w) (h : w ≠ l) :
    homogeneousProj 𝒢 M l (Ideal.Quotient.mk _ s) = 0 := by
  letI := 𝒢.graded M
  exact DirectSum.decompose_of_mem_ne (GradingModPowers.pieceModPow 𝒢 M) (GradingModPowers.mk_mem_pieceModPow 𝒢 M hs) h

theorem exists_mem_homogeneous_mk_eq_homogeneousProj (M : ℕ) (l : Fin J → ℤ) (z : S ⧸ I ^ M) : ∃ c ∈ 𝒢.𝒜 l, Ideal.Quotient.mk _ c = homogeneousProj 𝒢 M l z := by
  letI := 𝒢.graded M
  exact (DirectSum.decompose (GradingModPowers.pieceModPow 𝒢 M) z l).2

theorem factor_homogeneousProj {M N : ℕ} (h : M ≤ N) (l : Fin J → ℤ) (z : S ⧸ I ^ N) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (homogeneousProj 𝒢 N l z) =
      homogeneousProj 𝒢 M l (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) z) := by
  letI := 𝒢.graded N
  induction z using DirectSum.Decomposition.inductionOn (GradingModPowers.pieceModPow 𝒢 N) with
  | zero => simp
  | @homogeneous w m =>
    obtain ⟨_, s, hs, rfl⟩ := m
    show Ideal.Quotient.factor _ (homogeneousProj 𝒢 N l (Ideal.Quotient.mk _ s)) = homogeneousProj 𝒢 M l (Ideal.Quotient.mk _ s)
    by_cases e : w = l
    · subst e
      rw [homogeneousProj_mk_of_mem 𝒢 N hs, homogeneousProj_mk_of_mem 𝒢 M hs]
      rfl
    · rw [homogeneousProj_mk_of_ne 𝒢 N hs e, homogeneousProj_mk_of_ne 𝒢 M hs e, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem exists_mem_homogeneous_eq_homogeneousProj_of_isPrecomplete (hc : IsPrecomplete I S) (l : Fin J → ℤ) (s : S) :
    ∃ c ∈ 𝒢.𝒜 l, ∀ M, Ideal.Quotient.mk (I ^ M) c = homogeneousProj 𝒢 M l (Ideal.Quotient.mk _ s) := by
  choose c hc1 hc2 using fun M => exists_mem_homogeneous_mk_eq_homogeneousProj 𝒢 M l (Ideal.Quotient.mk _ s)
  obtain ⟨L, hL⟩ := hc.prec (f := c) (fun {m n} h => by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.smodEq_pow_smul_top_iff_sub_mem, ← Ideal.Quotient.eq, hc2]
    have := factor_homogeneousProj 𝒢 h l (Ideal.Quotient.mk _ s)
    rw [← hc2] at this
    exact this.symm)
  have hL' : ∀ M, L - c M ∈ I ^ M := fun M => by
    have := (I ^ M).neg_mem ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.smodEq_pow_smul_top_iff_sub_mem I M _ _).1 (hL M))
    rwa [neg_sub] at this
  exact ⟨L, 𝒢.closed l L fun M => ⟨c M, hc1 M, hL' M⟩, fun M => (Ideal.Quotient.eq.2 (hL' M)).trans (hc2 M)⟩

theorem homogeneousProj_congr_mod_natCast_mul (M n : ℕ) (l : Fin J → ℤ) {s s' c c' u : S} (h : s - s' - n * u ∈ I ^ M)
    (hc : Ideal.Quotient.mk (I ^ M) c = homogeneousProj 𝒢 M l (Ideal.Quotient.mk _ s))
    (hc' : Ideal.Quotient.mk (I ^ M) c' = homogeneousProj 𝒢 M l (Ideal.Quotient.mk _ s')) : ∃ v : S, c - c' - n * v ∈ I ^ M := by
  obtain ⟨v, -, hv⟩ := exists_mem_homogeneous_mk_eq_homogeneousProj 𝒢 M l (Ideal.Quotient.mk _ u)
  refine ⟨v, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  have h0 := congrArg (homogeneousProj 𝒢 M l) (Ideal.Quotient.eq_zero_iff_mem.2 h)
  rw [← nsmul_eq_mul, map_sub, map_sub, map_nsmul, map_sub, map_sub, map_nsmul, map_zero, ← hc, ← hc', ← hv] at h0
  rw [← nsmul_eq_mul, map_sub, map_sub, map_nsmul]
  exact h0

theorem add_pow_prime_pow_of_natCast_eq_zero {p : ℕ} (hp : p.Prime) {R : Type u} [CommRing R] (h0 : (p : R) = 0) (n : ℕ) (x y : R) :
    (x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.add_pow_prime_eq_of_natCast_eq_zero hp h0]

theorem mem_subring_of_isPBasis {p : ℕ} {T : Type u} [CommRing T] {d : ℕ} {t : Fin d → T} (ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p t) (n : ℕ)
    (U : Subring T) (h1 : ∀ i, t i ∈ U) (hp : p.Prime) (h0 : (p : T) = 0) (h2 : ∀ z, z ^ p ^ n ∈ U) (z : T) : z ∈ U := by
  have key : ∀ k, k ≤ n → ∀ z : T, z ^ p ^ (n - k) ∈ U := by
    intro k
    induction k with
    | zero => intro _ z; exact h2 z
    | succ k ih =>
      intro hk z
      obtain ⟨c, hc, -⟩ := ht z
      have hs : ∀ (F : Finset (Fin d → Fin p)) (g : (Fin d → Fin p) → T),
          (∑ a ∈ F, g a) ^ p ^ (n - (k + 1)) = ∑ a ∈ F, g a ^ p ^ (n - (k + 1)) := fun F g => by
        classical
        induction F using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (pow_ne_zero _ hp.ne_zero)]
        | insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_prime_pow_of_natCast_eq_zero hp h0, ih]
      rw [hc, hs]
      refine U.sum_mem fun a _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_succ', show n - (k + 1) + 1 = n - k by omega]
      exact U.mul_mem (ih (by omega) _) (U.pow_mem (U.prod_mem fun i _ => U.pow_mem (h1 i) _) _)
  simpa using key n le_rfl z

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
