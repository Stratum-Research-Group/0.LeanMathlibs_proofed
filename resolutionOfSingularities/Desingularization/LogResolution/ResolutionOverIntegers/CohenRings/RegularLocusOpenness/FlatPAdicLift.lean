import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LiftingSubring
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
open WittVector

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity

universe u

namespace FrobeniusTeichmullerSubring

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
variable {e : ℕ} (s : Fin e → R)

theorem eq_zero_of_pow_eq_zero_of_isPBasis (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) {x : R} (hx : x ^ p = 0) : x = 0 := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨c0, -, huniq⟩ := hs (x ^ p)
  have h1 := huniq (Pi.single 0 x) (by
    show x ^ p = ∑ α, (Pi.single 0 x : (Fin e → Fin p) → R) α ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial s α
    rw [Finset.sum_eq_single (0 : Fin e → Fin p)]
    · simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb, zero_pow hp.out.ne_zero]
    · intro h; exact absurd (Finset.mem_univ _) h)
  have h2 := huniq 0 (by simp [hx, zero_pow hp.out.ne_zero])
  have := congrFun (h1.trans h2.symm) 0
  simpa using this

theorem isReduced_of_isPBasis (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) : IsReduced R := by
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  have key : ∀ k, x ^ p ^ k = 0 → x = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro h
      apply ih
      apply eq_zero_of_pow_eq_zero_of_isPBasis s hs
      rw [← pow_mul, ← pow_succ]
      exact h
  apply key n
  exact pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hn

theorem mem_pow_smul_top_iff_mem_verschiebungIdeal [IsReduced R] (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) (n : ℕ) (x : liftingSubring p s) :
    x ∈ (Ideal.span {(p : liftingSubring p s)} ^ n • ⊤ : Submodule (liftingSubring p s) (liftingSubring p s)) ↔
      (x : WittVector p R) ∈ verschiebungIdeal p R n := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨b, rfl⟩
    have : ((b * (p : liftingSubring p s) ^ n : liftingSubring p s) : WittVector p R) = (b : WittVector p R) * (p : WittVector p R) ^ n := by
      push_cast; rfl
    rw [this]
    exact mul_p_pow_mem_verschiebungIdeal _ n
  · intro hx
    obtain ⟨z, hz, hxz⟩ := exists_eq_mul_pow_of_mem_verschiebungIdeal s hs n x x.2 hx
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    rw [hxz]; push_cast; rfl

end FrobeniusTeichmullerSubring

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring in
theorem flatPAdicLiftExists (p : ℕ) [hp : Fact p.Prime] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatPAdicLiftExists.{u} p := by
  intro R _ _ d t ht
  have hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p t := ht
  have : IsReduced R := isReduced_of_isPBasis t hs
  refine ⟨liftingSubring p t, inferInstance, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 := congrArg (fun z : liftingSubring p t => (z : WittVector p R)) hab
    have h2 : (p : WittVector p R) * a = p * b := by simpa using h1
    have h3 : ((a : WittVector p R) - b) * p = 0 := by
      rw [sub_mul, mul_comm (a : WittVector p R), mul_comm (b : WittVector p R), h2, sub_self]
    exact Subtype.ext (sub_eq_zero.1 (eq_zero_of_mul_p_eq_zero h3))
  · refine { haus' := ?_, prec' := ?_ }
    · intro x hx
      have : (x : WittVector p R) = 0 := eq_of_forall_sub_mem_verschiebungIdeal (x := (x : WittVector p R)) (y := 0) (fun n => by
        have h := (SModEq.sub_mem.1 (hx n))
        rw [mem_pow_smul_top_iff_mem_verschiebungIdeal t hs] at h
        simpa using h)
      exact Subtype.ext this
    · intro f hf
      have hf' : ∀ m n, m ≤ n → ((f n : liftingSubring p t) : WittVector p R) - f m ∈ verschiebungIdeal p R m := by
        intro m n hmn
        have h := SModEq.sub_mem.1 (hf hmn)
        rw [mem_pow_smul_top_iff_mem_verschiebungIdeal t hs] at h
        have : ((f n : liftingSubring p t) : WittVector p R) - f m = -(((f m - f n : liftingSubring p t)) : WittVector p R) := by
          push_cast; ring
        rw [this]; exact neg_mem h
      let g : ℕ → WittVector p R := fun k => (f (k + 1) : WittVector p R)
      obtain ⟨L, hL⟩ := exists_sub_mem_verschiebungIdeal_of_cauchy g (fun n m hnm => hf' (n + 1) (m + 1) (by omega))
      have hLO : L ∈ liftingSubring p t := by
        refine (mem_liftingSubring_iff t).2 (fun n => ?_)
        obtain ⟨b, hb, hfb⟩ := (mem_liftingSubring_iff t).1 (f (n + 1)).2 n
        refine ⟨b, hb, ?_⟩
        have : L - b = (L - g n) + ((f (n + 1) : WittVector p R) - b) := by simp only [g]; ring
        rw [this]; exact add_mem (hL n) hfb
      refine ⟨⟨L, hLO⟩, fun n => ?_⟩
      rw [SModEq.sub_mem, mem_pow_smul_top_iff_mem_verschiebungIdeal t hs]
      have : ((f n - ⟨L, hLO⟩ : liftingSubring p t) : WittVector p R) =
          -(((f (n + 1) : liftingSubring p t) : WittVector p R) - f n) - (L - g n) := by
        simp only [g]; push_cast; ring
      rw [this]
      exact sub_mem (neg_mem (hf' n (n + 1) (by omega))) (verschiebungIdeal_le_of_le (by omega) (hL n))
  · let φ : liftingSubring p t →+* R := (WittVector.constantCoeff).comp (liftingSubring p t).subtype
    have hsurj : Function.Surjective φ := fun c => by
      obtain ⟨x, hx, hc⟩ := exists_mem_liftingSubring_coeff_zero_eq t hs c
      exact ⟨⟨x, hx⟩, by simpa [φ, constantCoeff_apply] using hc⟩
    have hker : RingHom.ker φ = Ideal.span {(p : liftingSubring p t)} := by
      ext x
      rw [RingHom.mem_ker, Ideal.mem_span_singleton']
      constructor
      · intro h
        have h' : (x : WittVector p R).coeff 0 = 0 := by simpa [φ, constantCoeff_apply] using h
        obtain ⟨z, hz, hxz⟩ := exists_mem_liftingSubring_eq_mul_p_of_coeff_zero t hs x.2 h'
        refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
        rw [hxz]; push_cast; rfl
      · rintro ⟨b, rfl⟩
        rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]
    exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
