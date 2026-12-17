import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Polynomial.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.JacobianIdealLocus

open MvPolynomial

variable {N c : ℕ}

theorem exists_mul_eq_expand_sub_pow (p : ℕ) [Fact p.Prime] (F : Fin c → IntMvPolynomial N) :
    ∃ G : Fin c → IntMvPolynomial N, ∀ j, (p : IntMvPolynomial N) * G j = expand p (F j) - F j ^ p := by
  have h : ∀ j, (p : IntMvPolynomial N) ∣ expand p (F j) - F j ^ p := by
    intro j
    rw [← C_eq_coe_nat, C_dvd_iff_zmod, map_sub, sub_eq_zero, map_expand, map_pow,
      MvPolynomial.expand_zmod]
  exact ⟨fun j => (h j).choose, fun j => ((h j).choose_spec).symm⟩

theorem intCast_not_mem_or_exists_unique_prime_mem (z : Ideal (IntMvPolynomial N)) [z.IsPrime] :
    (∀ n : ℤ, n ≠ 0 → algebraMap ℤ (IntMvPolynomial N) n ∉ z) ∨
    ∃ l : ℕ, l.Prime ∧ (l : IntMvPolynomial N) ∈ z ∧ ∀ q : ℕ, q.Prime → (q : IntMvPolynomial N) ∈ z → q = l := by
  rcases CharP.char_is_prime_or_zero (IntMvPolynomial N ⧸ z) (ringChar (IntMvPolynomial N ⧸ z)) with h | h
  · right
    refine ⟨ringChar (IntMvPolynomial N ⧸ z), h, ?_, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact ringChar.Nat.cast_ringChar
    · intro q hq hqz
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec] at hqz
      exact ((Nat.prime_dvd_prime_iff_eq h hq).1 hqz).symm
  · left
    intro n hn hnz
    rw [eq_intCast (algebraMap ℤ (IntMvPolynomial N)), ← Ideal.Quotient.eq_zero_iff_mem, map_intCast,
      CharP.intCast_eq_zero_iff (IntMvPolynomial N ⧸ z) (ringChar (IntMvPolynomial N ⧸ z)), h] at hnz
    exact hn (by simpa using hnz)

theorem pMinorNotMem_of_jacobianMinorNotMem (l : ℕ) [hl : Fact l.Prime] (F G : Fin c → IntMvPolynomial N) (z : Ideal (IntMvPolynomial N)) [z.IsPrime]
    (hlz : (l : IntMvPolynomial N) ∈ z) (h : HasJacobianMinorNotMem F z) : HasPDerivationMinorNotMem l F G z := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.trans (Fin.succEmb N), ?_⟩
  have : CharP (IntMvPolynomial N ⧸ z) l := (CharP.charP_iff_prime_eq_zero hl.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk z), Ideal.Quotient.eq_zero_iff_mem]; exact hlz)
  intro hmem
  apply he
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hmem ⊢
  set A : Matrix (Fin c) (Fin c) (IntMvPolynomial N) := Matrix.of fun j k => MvPolynomial.pderiv (e k) (F j)
  have h1 : (Matrix.of fun j k => Fin.cases (G j) (fun i => pderiv i (F j) ^ l)
      ((e.trans (Fin.succEmb N)) k) : Matrix (Fin c) (Fin c) (IntMvPolynomial N)) = A.map (· ^ l) := by
    ext j k; simp [A]
  have h2 : (Ideal.Quotient.mk z).mapMatrix (A.map (· ^ l)) =
      (frobenius (IntMvPolynomial N ⧸ z) l).mapMatrix ((Ideal.Quotient.mk z).mapMatrix A) := by
    ext j k; simp [frobenius_def]
  rw [h1, RingHom.map_det, h2, ← RingHom.map_det, frobenius_def] at hmem
  rw [RingHom.map_det]
  exact (pow_eq_zero_iff hl.out.ne_zero).1 hmem

theorem isIndependentAt_of_jacobianMinorNotMem (h0 : CotangentIndependentIffJacobianMinorCharZero) (hp : CotangentIndependentIffPDerivationMinorCharP) (F : Fin c → IntMvPolynomial N) (z : Ideal (IntMvPolynomial N))
    [z.IsPrime] (hF : ∀ j, F j ∈ z) (hJ : HasJacobianMinorNotMem F z) : IsCotangentLinearIndependent F z := by
  rcases intCast_not_mem_or_exists_unique_prime_mem z with h | ⟨l, hl, hlz, -⟩
  · exact (h0 N c F z hF h).2 hJ
  · have : Fact l.Prime := ⟨hl⟩
    obtain ⟨G, hG⟩ := exists_mul_eq_expand_sub_pow l F
    exact (hp l N c F G z hF hG hlz).2 (pMinorNotMem_of_jacobianMinorNotMem l F G z hlz hJ)

noncomputable def jacobianIdeal (F : Fin c → IntMvPolynomial N) : Ideal (IntMvPolynomial N) :=
  Ideal.span ({x | ∃ j, F j = x} ∪
    {x | ∃ e : Fin c ↪ Fin N, Matrix.det (Matrix.of fun j k => pderiv (e k) (F j)) = x})

theorem jacobianIdeal_le_of_not_jacobianMinorNotMem {F : Fin c → IntMvPolynomial N} {w : Ideal (IntMvPolynomial N)} (hF : ∀ j, F j ∈ w)
    (hJ : ¬ HasJacobianMinorNotMem F w) : jacobianIdeal F ≤ w := by
  rw [jacobianIdeal, Ideal.span_le]
  rintro x (⟨j, rfl⟩ | ⟨e, rfl⟩)
  · exact hF j
  · by_contra h; exact hJ ⟨e, h⟩

theorem mem_of_jacIdeal_le {F : Fin c → IntMvPolynomial N} {w : Ideal (IntMvPolynomial N)} (h : jacobianIdeal F ≤ w) (j : Fin c) :
    F j ∈ w :=
  h (Ideal.subset_span (Or.inl ⟨j, rfl⟩))

theorem not_jacobianMinorNotMem_of_jacobianIdeal_le {F : Fin c → IntMvPolynomial N} {w : Ideal (IntMvPolynomial N)} (h : jacobianIdeal F ≤ w) :
    ¬ HasJacobianMinorNotMem F w :=
  fun ⟨e, he⟩ => he (h (Ideal.subset_span (Or.inr ⟨e, rfl⟩)))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.JacobianIdealLocus

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.JacobianIdealLocus

theorem independentLocusOpen_of_charZero_of_charP (h0 : CotangentIndependentIffJacobianMinorCharZero) (hp : CotangentIndependentIffPDerivationMinorCharP) (hb : PDerivationMinorsVanishOfSpecialization) : CotangentIndependentLocusOpen := by
  intro N c F z _ hF hI
  rcases intCast_not_mem_or_exists_unique_prime_mem z with hz | ⟨p, hpr, hpz, huniq⟩
  · obtain ⟨e, he⟩ := (h0 N c F z hF hz).1 hI
    exact ⟨_, he, fun z' _ hF' hs => isIndependentAt_of_jacobianMinorNotMem h0 hp F z' hF' ⟨e, hs⟩⟩
  · have : Fact p.Prime := ⟨hpr⟩
    obtain ⟨G, hG⟩ := exists_mul_eq_expand_sub_pow p F
    obtain ⟨d, hd⟩ := (hp p N c F G z hF hG hpz).1 hI
    set T := {w ∈ (jacobianIdeal F).minimalPrimes | (p : IntMvPolynomial N) ∉ w} with hTdef
    have hT : T.Finite :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).subset (fun w hw => hw.1)
    have hnot : ¬ hT.toFinset.inf id ≤ z := by
      rw [Ideal.IsPrime.inf_le' inferInstance]
      rintro ⟨w, hwT, hwz⟩
      rw [Set.Finite.mem_toFinset] at hwT
      obtain ⟨hwmin, hpw⟩ := hwT
      have : w.IsPrime := hwmin.1.1
      have hle : jacobianIdeal F ≤ w := hwmin.1.2
      rcases intCast_not_mem_or_exists_unique_prime_mem w with hw0 | ⟨l, hl, hlw, -⟩
      · exact hb p N c F G w z (mem_of_jacIdeal_le hle) hwz hpw hpz hG (not_jacobianMinorNotMem_of_jacobianIdeal_le hle) ⟨d, hd⟩
      · have hl' := huniq l hl (hwz hlw)
        subst hl'
        exact hpw hlw
    obtain ⟨a, ha, haz⟩ := SetLike.not_le_iff_exists.1 hnot
    refine ⟨_ * a, fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hd haz, ?_⟩
    intro z' _ hF' hs
    have hD' := fun h => hs (Ideal.mul_mem_right a z' h)
    have ha' : a ∉ z' := fun h => hs (Ideal.mul_mem_left z' _ h)
    by_cases hpz' : (p : IntMvPolynomial N) ∈ z'
    · exact (hp p N c F G z' hF' hG hpz').2 ⟨d, hD'⟩
    · apply isIndependentAt_of_jacobianMinorNotMem h0 hp F z' hF'
      by_contra hJ
      obtain ⟨w, hwmin, hwz'⟩ := Ideal.exists_minimalPrimes_le (jacobianIdeal_le_of_not_jacobianMinorNotMem hF' hJ)
      have hwT : w ∈ hT.toFinset := by
        rw [Set.Finite.mem_toFinset]; exact ⟨hwmin, fun h => hpz' (hwz' h)⟩
      exact ha' (hwz' (Finset.inf_le (f := id) hwT ha))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
