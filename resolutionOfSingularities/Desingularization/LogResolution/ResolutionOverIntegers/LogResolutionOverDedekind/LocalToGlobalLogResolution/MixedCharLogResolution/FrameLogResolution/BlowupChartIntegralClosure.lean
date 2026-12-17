import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupIntegralClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

abbrev blowupChart (R : Subalgebra k K) (S : Set K) (s : K) : Subalgebra k K :=
  Algebra.adjoin k ((R : Set K) ∪ (fun f => f / s) '' S)

theorem mem_one_of_mem {R : Subalgebra k K} {x : K} (hx : x ∈ R) : x ∈ (1 : Submodule R K) :=
  Submodule.mem_one.2 ⟨⟨x, hx⟩, rfl⟩

theorem mem_of_mem_one {R : Subalgebra k K} {x : K} (hx : x ∈ (1 : Submodule R K)) : x ∈ R := by
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hx
  exact y.2

theorem exists_mul_pow_mem_span_pow_of_mem_blowupChart {R : Subalgebra k K} {S : Set K} {s : K} (hs : s ∈ S) (s0 : s ≠ 0) {x : K}
    (hx : x ∈ blowupChart R S s) : ∃ N : ℕ, x * s ^ N ∈ ((Submodule.span R S) ^ N : Submodule R K) := by
  have hsQ : s ∈ Submodule.span R S := Submodule.subset_span hs
  have hpow : ∀ n : ℕ, s ^ n ∈ ((Submodule.span R S) ^ n : Submodule R K) :=
    fun n => Submodule.pow_mem_pow _ hsQ n
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact ⟨0, by simp only [pow_zero, mul_one]; exact mem_one_of_mem hx⟩
    · exact ⟨1, by rw [pow_one, pow_one, div_mul_cancel₀ _ s0]; exact Submodule.subset_span hf⟩
  | algebraMap r =>
    exact ⟨0, by simp only [pow_zero, mul_one]; exact mem_one_of_mem (Subalgebra.algebraMap_mem R r)⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨N + N', ?_⟩
    have e : (x + y) * s ^ (N + N') = (x * s ^ N) * s ^ N' + (y * s ^ N') * s ^ N := by ring
    rw [e, pow_add]
    refine add_mem (Submodule.mul_mem_mul hN (hpow N')) ?_
    rw [mul_comm (Submodule.span R S ^ N)]
    exact Submodule.mul_mem_mul hN' (hpow N)
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨N + N', ?_⟩
    have e : (x * y) * s ^ (N + N') = (x * s ^ N) * (y * s ^ N') := by ring
    rw [e, pow_add]
    exact Submodule.mul_mem_mul hN hN'

theorem mul_pow_mem_span_pow_of_le {R : Subalgebra k K} {S : Set K} {s : K} (hs : s ∈ S) {x : K} {N M : ℕ} (hExponentLe : N ≤ M)
    (hx : x * s ^ N ∈ ((Submodule.span R S) ^ N : Submodule R K)) :
    x * s ^ M ∈ ((Submodule.span R S) ^ M : Submodule R K) := by
  have hsQ : s ∈ Submodule.span R S := Submodule.subset_span hs
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hExponentLe
  have e : x * s ^ (N + c) = (x * s ^ N) * s ^ c := by ring
  rw [e, pow_add]
  exact Submodule.mul_mem_mul hx (Submodule.pow_mem_pow _ hsQ c)

theorem exists_mul_pow_mem_integralClosure_of_isIntegral {R : Subalgebra k K} {S : Set K} {s : K} (hs : s ∈ S) (s0 : s ≠ 0) {t : K}
    (ht : IsIntegral (blowupChart R S s) t) :
    ∃ e : ℕ, t * s ^ e ∈ idealIntegralClosure R (((Submodule.span R S) ^ e : Submodule R K) : Set K) := by
  obtain ⟨p, hpm, hp⟩ := ht
  set Q := Submodule.span R S with hQ
  have hsQ : s ∈ Q := Submodule.subset_span hs
  have hc : ∀ i, ∃ N, ((p.coeff i : blowupChart R S s) : K) * s ^ N ∈ Q ^ N :=
    fun i => exists_mul_pow_mem_span_pow_of_mem_blowupChart hs s0 (p.coeff i).2
  choose Nf hNf using hc
  set N := ∑ i ∈ Finset.range (p.natDegree + 1), Nf i
  have hN : ∀ i, ((p.coeff i : blowupChart R S s) : K) * s ^ N ∈ Q ^ N := by
    intro i
    by_cases hi : i < p.natDegree + 1
    · exact mul_pow_mem_span_pow_of_le hs (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)) (hNf i)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  set n := p.natDegree
  have hn0 : 0 < n := by
    by_contra h0
    have h1 : p = 1 := eq_one_of_monic_natDegree_zero hpm (by omega)
    rw [h1, eval₂_one] at hp
    exact one_ne_zero hp
  refine ⟨N, n, fun j => ((p.coeff (n - j) : blowupChart R S s) : K) * s ^ (N * j), hn0, ?_, ?_⟩
  · intro j
    rw [Submodule.span_eq, ← pow_mul]
    cases j with
    | zero =>
      show ((p.coeff (n - 0) : blowupChart R S s) : K) * s ^ (N * 0) ∈ Q ^ (N * 0)
      rw [Nat.sub_zero, show p.coeff n = 1 from hpm.coeff_natDegree]
      simp only [mul_zero, pow_zero, OneMemClass.coe_one, one_mul]
      exact mem_one_of_mem R.one_mem
    | succ m =>
      have e1 : ((p.coeff (n - (m + 1)) : blowupChart R S s) : K) * s ^ (N * (m + 1)) =
          (((p.coeff (n - (m + 1)) : blowupChart R S s) : K) * s ^ N) * s ^ (N * m) := by ring
      show ((p.coeff (n - (m + 1)) : blowupChart R S s) : K) * s ^ (N * (m + 1)) ∈ Q ^ (N * (m + 1))
      rw [e1, show N * (m + 1) = N + N * m by ring, pow_add]
      exact Submodule.mul_mem_mul (hN _) (Submodule.pow_mem_pow _ hsQ _)
  · have hsum := hpm.as_sum
    rw [hsum, eval₂_add, eval₂_finsetSum, eval₂_X_pow] at hp
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow] at hp
    have e2 : (t * s ^ N) ^ n + ∑ i ∈ Finset.range n,
        ((p.coeff (n - (n - i)) : blowupChart R S s) : K) * s ^ (N * (n - i)) * (t * s ^ N) ^ i =
        s ^ (N * n) * (t ^ n + ∑ i ∈ Finset.range n, ((p.coeff i : blowupChart R S s) : K) * t ^ i) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_pow, ← pow_mul]; ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n := (Finset.mem_range.1 hi).le
        rw [Nat.sub_sub_self hi', mul_pow, ← pow_mul]
        have e3 : s ^ (N * n) = s ^ (N * (n - i)) * s ^ (N * i) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel hi']
        rw [e3]; ring
    rw [e2]
    have : t ^ n + ∑ i ∈ Finset.range n, ((p.coeff i : blowupChart R S s) : K) * t ^ i = 0 := by
      exact hp
    rw [this, mul_zero]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupIntegralClosure
