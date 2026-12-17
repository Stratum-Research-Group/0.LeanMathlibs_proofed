import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentToricFaceDuality
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem exists_isIntegral_pow_mul_of_isIntegral (R S : Subalgebra k L) {m : L} (hm : m ∈ R) (hS : ∀ s ∈ S, ∃ N : ℕ, m ^ N * s ∈ R)
    {x : L} (hx : IsIntegral S x) : ∃ N : ℕ, IsIntegral R (m ^ N * x) := by
  classical
  obtain ⟨P, hPm, hPx⟩ := hx
  set n := P.natDegree with hn
  have hc : ∀ i, ∃ N : ℕ, m ^ N * ((P.coeff i : S) : L) ∈ R := fun i => hS _ (P.coeff i).2
  choose Nf hNf using hc
  set N : ℕ := ∑ i ∈ Finset.range (n + 1), Nf i with hN
  have hcoef : ∀ i ≤ n, m ^ N * ((P.coeff i : S) : L) ∈ R := by
    intro i hi
    have hle : Nf i ≤ N := Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have : m ^ N * ((P.coeff i : S) : L) = m ^ (N - Nf i) * (m ^ Nf i * ((P.coeff i : S) : L)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [this]; exact R.mul_mem (R.pow_mem hm _) (hNf i)
  have hd : ∀ i : Fin n, (m ^ N) ^ (n - i) * ((P.coeff i : S) : L) ∈ R := by
    intro i
    have h1 : n - (i : ℕ) = (n - i - 1) + 1 := by omega
    rw [h1, pow_succ, mul_assoc]
    exact R.mul_mem (R.pow_mem (R.pow_mem hm _) _) (hcoef i (by omega))
  let d : Fin n → R := fun i => ⟨_, hd i⟩
  refine ⟨N, Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (d i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt d), ?_⟩
  have hPx' : ∑ i ∈ Finset.range n, ((P.coeff i : S) : L) * x ^ i + x ^ n = 0 := by
    have h0 := hPx
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hPm.coeff_natDegree, map_one, one_mul] at h0
    exact h0
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  have e1 : ∑ i : Fin n, (algebraMap R L) (d i) * (m ^ N * x) ^ (i : ℕ) =
      (m ^ N) ^ n * ∑ i ∈ Finset.range n, ((P.coeff i : S) : L) * x ^ i := by
    rw [Finset.mul_sum, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show (m ^ N) ^ (n - i) * ((P.coeff i : S) : L) * (m ^ N * x) ^ (i : ℕ) = _
    have hi : (i : ℕ) ≤ n := i.2.le
    calc (m ^ N) ^ (n - i) * ((P.coeff i : S) : L) * (m ^ N * x) ^ (i : ℕ)
        = ((m ^ N) ^ (n - i) * (m ^ N) ^ (i : ℕ)) * (((P.coeff i : S) : L) * x ^ (i : ℕ)) := by ring
      _ = (m ^ N) ^ n * (((P.coeff i : S) : L) * x ^ (i : ℕ)) := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [e1, mul_pow, ← mul_add, add_comm (x ^ n), hPx', mul_zero]

def adjoinInv (A : Subalgebra k L) (g : L) : Subalgebra k L := Algebra.adjoin k ((A : Set L) ∪ {g⁻¹})

theorem exists_pow_mul_mem_of_mem_adjoinInv (A : Subalgebra k L) {g : L} (hg : g ∈ A) (hg0 : g ≠ 0) :
    ∀ s ∈ adjoinInv A g, ∃ N : ℕ, g ^ N * s ∈ A := by
  let P : Subalgebra k L :=
    { carrier := {y | ∃ N : ℕ, g ^ N * y ∈ A}
      mul_mem' := by
        rintro y z ⟨N, hN⟩ ⟨M, hM⟩
        refine ⟨N + M, ?_⟩
        have : g ^ (N + M) * (y * z) = (g ^ N * y) * (g ^ M * z) := by ring
        rw [this]; exact A.mul_mem hN hM
      add_mem' := by
        rintro y z ⟨N, hN⟩ ⟨M, hM⟩
        refine ⟨N + M, ?_⟩
        have : g ^ (N + M) * (y + z) = g ^ M * (g ^ N * y) + g ^ N * (g ^ M * z) := by ring
        rw [this]
        exact A.add_mem (A.mul_mem (A.pow_mem hg M) hN) (A.mul_mem (A.pow_mem hg N) hM)
      algebraMap_mem' := fun c => ⟨0, by rw [pow_zero, one_mul]; exact A.algebraMap_mem c⟩ }
  have hle : adjoinInv A g ≤ P := by
    apply Algebra.adjoin_le
    rintro y (hy | rfl)
    · exact ⟨0, by rw [pow_zero, one_mul]; exact hy⟩
    · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hg0]; exact A.one_mem⟩
  intro s hs
  exact hle hs

theorem mem_adjoinInv_of_isIntegral (A : Subalgebra k L) (hAn : ∀ x : L, IsIntegral A x → x ∈ A) {g : L} (hg : g ∈ A)
    (hg0 : g ≠ 0) : ∀ x : L, IsIntegral (adjoinInv A g) x → x ∈ adjoinInv A g := by
  intro x hx
  obtain ⟨N, hN⟩ := exists_isIntegral_pow_mul_of_isIntegral A (adjoinInv A g) hg (exists_pow_mul_mem_of_mem_adjoinInv A hg hg0) hx
  have h1 : g ^ N * x ∈ A := hAn _ hN
  have : x = (g ^ N * x) * (g⁻¹) ^ N := by
    rw [inv_pow, mul_comm (g ^ N), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg0), mul_one]
  rw [this]
  exact (adjoinInv A g).mul_mem (Algebra.subset_adjoin (Or.inl h1))
    ((adjoinInv A g).pow_mem (Algebra.subset_adjoin (Or.inr rfl)) N)
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
