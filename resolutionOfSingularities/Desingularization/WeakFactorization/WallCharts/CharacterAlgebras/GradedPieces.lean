import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.CharacterAlgebras
open Desingularization.SemistableReduction.BallFamilies

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Λ : Type} [AddCommGroup Λ] {χ : Λ → K} {d : ℕ}
  {W : Fin d → K}

noncomputable def monomialValue (χ : Λ → K) (W : Fin d → K) (t : Λ × (Fin d →₀ ℕ)) : K :=
  χ t.1 * t.2.prod fun i n => W i ^ n

noncomputable def gradedPiece (k : Type u) [Field k] [Algebra k K] (χ : Λ → K) (W : Fin d → K) (lam : Λ →+ ℤ) (c i : ℤ) :
    Submodule k K :=
  Submodule.span k (monomialValue χ W '' {t | lam t.1 = i * c})

theorem monomialValue_mul (hC : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k χ W) (s t : Λ × (Fin d →₀ ℕ)) : monomialValue χ W s * monomialValue χ W t = monomialValue χ W (s + t) := by
  simp only [monomialValue, Prod.fst_add, Prod.snd_add, hC.2.1]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  ring

theorem mul_mem_gradedPiece (hC : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k χ W) (lam : Λ →+ ℤ) (c i j : ℤ) {x y : K} (hx : x ∈ gradedPiece k χ W lam c i)
    (hy : y ∈ gradedPiece k χ W lam c j) : x * y ∈ gradedPiece k χ W lam c (i + j) := by
  have h := Submodule.mul_mem_mul hx hy
  unfold gradedPiece at h ⊢
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  refine ⟨s + t, ?_, (monomialValue_mul hC s t).symm⟩
  simp only [Set.mem_ofPred_eq] at hs ht ⊢
  rw [Prod.fst_add, map_add, hs, ht]
  ring

theorem mem_gradedPiece_zero (hC : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k χ W) (Q : Set Λ) (lam : Λ →+ ℤ) (c : ℤ) (hQ : ∀ q ∈ Q, lam q = 0) {a : K}
    (ha : a ∈ Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra k χ Q W) : a ∈ gradedPiece k χ W lam c 0 := by
  have h1 : (1 : K) ∈ gradedPiece k χ W lam c 0 := by
    apply Submodule.subset_span
    refine ⟨(0, 0), by simp, ?_⟩
    simp [monomialValue, hC.1]
  let S : Subalgebra k K := (gradedPiece k χ W lam c 0).toSubalgebra h1
    (fun x y hx hy => by
      have := mul_mem_gradedPiece hC lam c 0 0 hx hy
      rwa [add_zero] at this)
  have hle : Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra k χ Q W ≤ S := by
    unfold Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra
    apply Algebra.adjoin_le
    rintro _ (⟨q, hq, rfl⟩ | ⟨l, rfl⟩)
    · apply Submodule.subset_span
      exact ⟨(q, 0), by simp [hQ q hq], by simp [monomialValue]⟩
    · apply Submodule.subset_span
      exact ⟨(0, Finsupp.single l 1), by simp, by simp [monomialValue, hC.1]⟩
  exact hle ha

theorem character_nsmul (hC : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k χ W) (m : Λ) (n : ℕ) : χ (n • m) = χ m ^ n := by
  induction n with
  | zero => simp [hC.1]
  | succ n ih => rw [succ_nsmul, hC.2.1, ih, pow_succ]

theorem pow_mem_gradedPiece (hC : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k χ W) (lam : Λ →+ ℤ) (m1 : Λ) (n : ℕ) :
    χ m1 ^ n ∈ gradedPiece k χ W lam (lam m1) n := by
  apply Submodule.subset_span
  refine ⟨(n • m1, 0), ?_, ?_⟩
  · simp [map_nsmul, nsmul_eq_mul]
  · simp [monomialValue, character_nsmul hC]

theorem eq_zero_of_sum_eq_zero (hC : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k χ W) (lam : Λ →+ ℤ) (c : ℤ) (hc : c ≠ 0) (N : ℕ) (f : ℕ → K)
    (hf : ∀ i ∈ Finset.range N, f i ∈ gradedPiece k χ W lam c i) (hs : ∑ i ∈ Finset.range N, f i = 0) :
    ∀ i ∈ Finset.range N, f i = 0 := by
  have hv : LinearIndependent k (monomialValue χ W) := hC.2.2
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ] at hs
    have hA : ∑ i ∈ Finset.range N, f i ∈
        Submodule.span k (monomialValue χ W '' {t | ∃ i < N, lam t.1 = (i : ℤ) * c}) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hi' := hf i (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hi)))
      refine Submodule.span_mono (Set.image_mono ?_) hi'
      intro t ht
      exact ⟨i, Finset.mem_range.1 hi, ht⟩
    have hB : f N ∈ gradedPiece k χ W lam c N := hf N (Finset.mem_range.2 (Nat.lt_succ_self N))
    have hdisj : Disjoint
        (Submodule.span k (monomialValue χ W '' {t | ∃ i < N, lam t.1 = (i : ℤ) * c}))
        (gradedPiece k χ W lam c N) := by
      unfold gradedPiece
      apply hv.disjoint_span_image
      rw [Set.disjoint_left]
      rintro t ⟨i, hi, h1⟩ h2
      simp only [Set.mem_ofPred_eq] at h2
      rw [h1] at h2
      have h3 := mul_right_cancel₀ hc h2
      omega
    have hN : f N = 0 := by
      have hmem : f N ∈
          Submodule.span k (monomialValue χ W '' {t | ∃ i < N, lam t.1 = (i : ℤ) * c}) := by
        have heq : f N = -(∑ i ∈ Finset.range N, f i) := by linear_combination hs
        rw [heq]
        exact neg_mem hA
      exact (Submodule.disjoint_def.1 hdisj) _ hmem hB
    have hs' : ∑ i ∈ Finset.range N, f i = 0 := by rwa [hN, add_zero] at hs
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hi) with h | h
    · exact ih (fun j hj => hf j (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hj))))
        hs' i (Finset.mem_range.2 h)
    · rw [h]
      exact hN

theorem not_isAlgebraic_character (hC : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k χ W) (Q : Set Λ) (lam : Λ →+ ℤ) (hQ : ∀ q ∈ Q, lam q = 0) (m1 : Λ)
    (hm1 : lam m1 ≠ 0) : ¬ IsAlgebraic (Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra k χ Q W) (χ m1) := by
  rintro ⟨p, hp0, hp⟩
  apply hp0
  have hχ : χ m1 ≠ 0 := by
    intro h
    have h' := hC.2.1 m1 (-m1)
    rw [add_neg_cancel, hC.1, h, zero_mul] at h'
    exact one_ne_zero h'
  rw [Polynomial.aeval_eq_sum_range] at hp
  have hp' : ∑ i ∈ Finset.range (p.natDegree + 1), ((p.coeff i : K) * χ m1 ^ i) = 0 := by
    simpa [Algebra.smul_def] using hp
  have key := eq_zero_of_sum_eq_zero hC lam (lam m1) hm1 (p.natDegree + 1)
    (fun i => (p.coeff i : K) * χ m1 ^ i)
    (fun i _ => by
      have h := mul_mem_gradedPiece hC lam (lam m1) 0 i
        (mem_gradedPiece_zero hC Q lam (lam m1) hQ (p.coeff i).2) (pow_mem_gradedPiece hC lam m1 i)
      rwa [zero_add] at h) hp'
  ext i
  rw [Polynomial.coeff_zero]
  by_cases hi : i ≤ p.natDegree
  · have h := key i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rcases mul_eq_zero.1 h with h | h
    · exact_mod_cast h
    · exact absurd h (pow_ne_zero _ hχ)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]

end Desingularization.WeakFactorization.WallCharts.CharacterAlgebras
