import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralClosureDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.TrivialSeminormOnPieces
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Polynomial

universe u

namespace AwaySubalgebra

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

def awaySubalgebra (T : Subalgebra k L) (j : L) (hj : j ∈ T) : Subalgebra k L where
  carrier := {b | ∃ m : ℕ, b * j ^ m ∈ T}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have e : a * b * j ^ (m + n) = (a * j ^ m) * (b * j ^ n) := by ring
    rw [e]; exact T.mul_mem hm hn
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have e : (a + b) * j ^ (m + n) = (a * j ^ m) * j ^ n + (b * j ^ n) * j ^ m := by ring
    rw [e]; exact T.add_mem (T.mul_mem hm (T.pow_mem hj n)) (T.mul_mem hn (T.pow_mem hj m))
  algebraMap_mem' r := ⟨0, by simp [T.algebraMap_mem r]⟩

theorem mul_pow_mem_of_le {T : Subalgebra k L} {j : L} (hj : j ∈ T) {b : L} {m n : ℕ} (hmn : m ≤ n) (h : b * j ^ m ∈ T) :
    b * j ^ n ∈ T := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, ← mul_assoc]
  exact T.mul_mem h (T.pow_mem hj d)

theorem mem_awaySubalgebra_of_isIntegral {T A : Subalgebra k L} {j : L} (hj : j ∈ T) (hT : IsIntegrallyClosedIn k T) (hTA : T ≤ A)
    (hAS : A ≤ awaySubalgebra T j hj) {x : L} (hx : IsIntegral A x) : x ∈ awaySubalgebra T j hj := by
  obtain ⟨p, hpm, hp⟩ := hx
  have hc : ∀ i, ∃ m : ℕ, (p.coeff i : L) * j ^ m ∈ T := fun i => hAS (p.coeff i).2
  choose m hm using hc
  set n := p.natDegree
  set N := (Finset.range (n + 1)).sum m with hN
  have hmN : ∀ i ≤ n, m i ≤ N := fun i hi =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  let s : A := ⟨j ^ N, hTA (T.pow_mem hj N)⟩
  set q := scaleRoots p s
  have hq0 : aeval ((s : L) * x) q = 0 := scaleRoots_aeval_eq_zero (r := s) hp
  have hqm : q.Monic := (monic_scaleRoots_iff s).2 hpm
  have hcoef : ∀ i, ((q.coeff i : A) : L) ∈ T := by
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i n with hi | hi | hi
    · obtain ⟨d, hd⟩ : ∃ d, n - i = d + 1 := ⟨n - i - 1, by omega⟩
      rw [hd]
      have e : ((p.coeff i * s ^ (d + 1) : A) : L) = ((p.coeff i : L) * j ^ N) * (j ^ N) ^ d := by
        push_cast [s]; ring
      rw [e]
      exact T.mul_mem (mul_pow_mem_of_le hj (hmN i hi.le) (hm i)) (T.pow_mem (T.pow_mem hj N) d)
    · rw [hi]; simp [n, hpm.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt hi]; simp
  let f : T →+* A := (Subalgebra.inclusion hTA).toRingHom
  have hl : q ∈ lifts f := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, hcoef i⟩, rfl⟩
  obtain ⟨q', hq', -, hq'm⟩ := lifts_and_natDegree_eq_and_monic hl hqm
  have hint : IsIntegral T ((s : L) * x) := by
    refine ⟨q', hq'm, ?_⟩
    have e : (algebraMap A L).comp f = algebraMap T L := RingHom.ext fun _ => rfl
    rw [← e, ← eval₂_map, hq', ← aeval_def, hq0]
  have := hT _ hint
  exact ⟨N, by rw [mul_comm]; exact this⟩

end AwaySubalgebra

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.AwaySubalgebra in
theorem normalizedBlowupDenominator (k : Type u) [CommRing k] : NormalizedBlowupDenominator k := by
  intro L _ _ T R1 J j hT hjJ hj0 hJT hR1 h hh
  have hjT : j ∈ T := hJT hjJ
  set A := Algebra.adjoin k ((T : Set L) ∪ (fun f => f / j) '' J) with hA
  have hTA : T ≤ A := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hAS : A ≤ awaySubalgebra T j hjT := by
    rw [hA]; refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact ⟨0, by simpa using hx⟩
    · exact ⟨1, by rw [pow_one, div_mul_cancel₀ f hj0]; exact hJT hf⟩
  have hBS : ToricExtension.normalization A ≤ awaySubalgebra T j hjT := by
    unfold ToricExtension.normalization
    exact Algebra.adjoin_le fun x hx => mem_awaySubalgebra_of_isIntegral hjT hT hTA hAS hx
  obtain ⟨P, hP, rfl⟩ := hR1
  obtain ⟨a, b, hb, rfl⟩ := (TrivialSeminorm.mem_localizationAt_iff hP).1 hh
  obtain ⟨m1, h1⟩ := hBS a.2
  obtain ⟨m2, h2⟩ := hBS b.2
  have hjm : j ^ (m1 + m2) ≠ 0 := pow_ne_zero _ hj0
  refine ⟨(a : L) * j ^ (m1 + m2), mul_pow_mem_of_le hjT (Nat.le_add_right _ _) h1, (b : L) * j ^ (m1 + m2),
    mul_pow_mem_of_le hjT (Nat.le_add_left _ _) h2, m1 + m2, mul_ne_zero (TrivialSeminorm.coe_ne_zero_of_not_mem hb) hjm,
    (mul_div_mul_right _ _ hjm).symm, ?_⟩
  rw [mul_div_cancel_right₀ _ hjm]
  exact TrivialSeminorm.isUnitIn_localizationAt hb

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
