import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib.RingTheory.MvPowerSeries.Trunc
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesTruncation

open MvPowerSeries

variable {R : Type*} [CommRing R] {n : ℕ}

noncomputable def truncate (K : ℕ) (s : Finset (Fin n)) (f : MvPowerSeries (Fin n) R) : MvPowerSeries (Fin n) R :=
  fun m => if ∀ i ∈ s, m i ≤ K then coeff m f else 0

noncomputable def shiftDown (K : ℕ) (i : Fin n) (f : MvPowerSeries (Fin n) R) : MvPowerSeries (Fin n) R :=
  fun k => coeff (k + Finsupp.single i (K + 1)) f

theorem coeff_truncate (K : ℕ) (s : Finset (Fin n)) (f : MvPowerSeries (Fin n) R) (m : Fin n →₀ ℕ) :
    coeff m (truncate K s f) = if ∀ i ∈ s, m i ≤ K then coeff m f else 0 := by
  rw [coeff_apply]; rfl

theorem coeff_shiftDown (K : ℕ) (i : Fin n) (f : MvPowerSeries (Fin n) R) (k : Fin n →₀ ℕ) :
    coeff k (shiftDown K i f) = coeff (k + Finsupp.single i (K + 1)) f := by
  rw [coeff_apply]; rfl

theorem truncate_empty (K : ℕ) (f : MvPowerSeries (Fin n) R) : truncate K ∅ f = f := by
  ext m; rw [coeff_truncate]; simp

theorem truncate_eq_truncate_insert_add (K : ℕ) (s : Finset (Fin n)) (i : Fin n) (f : MvPowerSeries (Fin n) R) :
    truncate K s f = truncate K (insert i s) f + X i ^ (K + 1) * shiftDown K i (truncate K s f) := by
  ext m
  rw [map_add, X_pow_eq, coeff_monomial_mul, coeff_truncate, coeff_truncate]
  by_cases hP : ∀ j ∈ s, m j ≤ K
  · by_cases hQ : m i ≤ K
    · have h1 : ¬ Finsupp.single i (K + 1) ≤ m := by
        rw [Finsupp.single_le_iff]; omega
      have h2 : ∀ j ∈ insert i s, m j ≤ K := by
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        exacts [hQ, hP j hj]
      rw [if_pos hP, if_pos h2, if_neg h1, add_zero]
    · have h1 : Finsupp.single i (K + 1) ≤ m := by
        rw [Finsupp.single_le_iff]; omega
      have h2 : ¬ ∀ j ∈ insert i s, m j ≤ K := fun h => hQ (h i (Finset.mem_insert_self _ _))
      rw [if_pos hP, if_neg h2, if_pos h1, coeff_shiftDown, coeff_truncate, tsub_add_cancel_of_le h1,
        if_pos hP, zero_add, one_mul]
  · have h2 : ¬ ∀ j ∈ insert i s, m j ≤ K :=
      fun h => hP (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [if_neg hP, if_neg h2, zero_add]
    split_ifs with h1
    · rw [coeff_shiftDown, coeff_truncate, tsub_add_cancel_of_le h1, if_neg hP, mul_zero]
    · rfl

theorem map_sub_map_truncate_mem {S : Type*} [CommRing S] [Algebra R S]
    (ψ : MvPowerSeries (Fin n) R →ₐ[R] S) (I : Ideal S) (K : ℕ)
    (hI : ∀ i, ψ (X i) ^ (K + 1) ∈ I) (f : MvPowerSeries (Fin n) R) (s : Finset (Fin n)) :
    ψ f - ψ (truncate K s f) ∈ I := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [truncate_empty, sub_self]; exact I.zero_mem
  · intro i s _ ih
    have h := congrArg ψ (truncate_eq_truncate_insert_add K s i f)
    rw [map_add, map_mul, map_pow] at h
    have e : ψ f - ψ (truncate K (insert i s) f) =
        (ψ f - ψ (truncate K s f)) + ψ (X i) ^ (K + 1) * ψ (shiftDown K i (truncate K s f)) := by
      rw [h]; ring
    rw [e]
    exact I.add_mem ih (I.mul_mem_right _ (hI i))

noncomputable def boxIndex (n K : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => K)

theorem le_boxIndex_iff (K : ℕ) (m : Fin n →₀ ℕ) : m ≤ boxIndex n K ↔ ∀ i, m i ≤ K := by
  simp [Finsupp.le_def, boxIndex]

theorem truncate_univ (K : ℕ) (f : MvPowerSeries (Fin n) R) :
    truncate K Finset.univ f =
      ((MvPowerSeries.trunc' R (boxIndex n K) f : MvPolynomial (Fin n) R) :
        MvPowerSeries (Fin n) R) := by
  ext m
  rw [coeff_truncate, MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc']
  by_cases h : ∀ i ∈ Finset.univ, m i ≤ K
  · rw [if_pos h, if_pos ((le_boxIndex_iff K m).2 fun i => h i (Finset.mem_univ i))]
  · rw [if_neg h, if_neg fun h' => h fun i _ => (le_boxIndex_iff K m).1 h' i]

theorem map_coe_mvPolynomial_eq_aeval {S : Type*} [CommRing S] [Algebra R S]
    (ψ : MvPowerSeries (Fin n) R →ₐ[R] S) (P : MvPolynomial (Fin n) R) :
    ψ (P : MvPowerSeries (Fin n) R) = MvPolynomial.aeval (fun i => ψ (X i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C, MvPolynomial.aeval_C, c_eq_algebraMap, AlgHom.commutes]
  | add P Q hP hQ => rw [MvPolynomial.coe_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [MvPolynomial.coe_mul, map_mul, map_mul, hP, MvPolynomial.coe_X,
      MvPolynomial.aeval_X]

theorem sub_teichmuller_coeff_zero_mem_span_p {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [CharP O p]
    [PerfectRing O p] (x : WittVector p O) :
    x - WittVector.teichmuller p (x.coeff 0) ∈ Ideal.span {(p : WittVector p O)} := by
  rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesTruncation
