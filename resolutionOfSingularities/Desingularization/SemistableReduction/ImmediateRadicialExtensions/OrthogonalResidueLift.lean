import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ValuationResidueField
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions

open Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0}

theorem isOrthogonal_of_isOrthogonal_residue [CharP (ValuationResidueField v) p] {b : ℕ} {Y : Fin b → K} (hY : ∀ i, v (Y i) = 1)
    (hO : IsOrthogonal (trivialValuation (ValuationResidueField v)) (frobeniusImage p ⊤) (fun I : Fin b → Fin p => basisMonomial (fun i => residue v (Y i)) I)) :
    IsOrthogonal v (frobeniusImage p (⊤ : Subfield K)) (fun I : Fin b → Fin p => basisMonomial Y I) := by
  refine ⟨fun I => (Valuation.ne_zero_iff v).1 (by rw [valuation_mon_eq_one v hY I]; exact one_ne_zero),
    fun c hc J => ?_⟩
  obtain ⟨J0, -, hJ0⟩ := Finset.exists_max_image Finset.univ (fun I => v (c I)) Finset.univ_nonempty
  have hm : ∀ I : Fin b → Fin p, v (c I * basisMonomial Y I) = v (c I) := fun I => by
    rw [map_mul, valuation_mon_eq_one v hY I, mul_one]
  rw [hm]
  by_cases h0 : c J0 = 0
  · have : v (c J) = 0 := le_antisymm (by simpa [h0] using hJ0 J (Finset.mem_univ _)) zero_le
    rw [this]; exact zero_le
  choose a _ ha using fun I => mem_frobeniusImage_iff.1 (hc I)
  have ha0 : a J0 ≠ 0 := fun h => h0 (by rw [← ha J0, h, zero_pow hp.out.ne_zero])
  set d : (Fin b → Fin p) → K := fun I => a I / a J0 with hd
  have hcd : ∀ I, c I = c J0 * d I ^ p := fun I => by
    rw [hd, div_pow, ha, ha]; field_simp
  have hd1 : ∀ I, v (d I) ≤ 1 := fun I => by
    have h1 : v (d I) ^ p ≤ 1 := by
      have := hJ0 I (Finset.mem_univ _)
      rw [hcd I, map_mul, map_pow] at this
      have hpos : 0 < v (c J0) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 h0)
      exact le_of_mul_le_mul_left (by simpa using this) hpos
    exact (pow_le_one_iff_of_nonneg zero_le hp.out.ne_zero).1 h1
  set T := ∑ I, d I ^ p * basisMonomial Y I with hT
  have hsum : ∑ I, c I * basisMonomial Y I = c J0 * T := by
    rw [hT, Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => by rw [hcd I]; ring
  have hmon1 : ∀ I : Fin b → Fin p, v (basisMonomial Y I) ≤ 1 := fun I => (valuation_mon_eq_one v hY I).le
  have hterm : ∀ I, v (d I ^ p * basisMonomial Y I) ≤ 1 := fun I => by
    rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one₀ zero_le (hd1 I)) (hmon1 I)
  have hrsT : residue v T = ∑ I, residue v (d I) ^ p * basisMonomial (fun i => residue v (Y i)) I := by
    rw [hT, residue_sum _ _ fun I _ => hterm I]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [residue_mul (by rw [map_pow]; exact pow_le_one₀ zero_le (hd1 I)) (hmon1 I), residue_pow (hd1 I),
      residue_basisMonomial (fun i => (hY i).le)]
  have hdJ0 : d J0 = 1 := by rw [hd]; exact div_self ha0
  have hw := hO.2 (fun I => residue v (d I) ^ p) (fun I => pow_mem_frobeniusImage (S := ⊤) trivial) J0
  rw [← hrsT, hdJ0, residue_one, one_pow, one_mul, trivialValuation_eq_one_of_ne_zero (hO.1 J0)] at hw
  have hT0 : residue v T ≠ 0 := fun h => by
    rw [h, map_zero] at hw; exact absurd hw (not_le.2 one_pos)
  have hT1 : v T = 1 := valuation_eq_one_of_residue_ne_zero (Valuation.map_sum_le v fun I _ => hterm I) hT0
  rw [hsum, map_mul, hT1, mul_one]
  exact hJ0 J (Finset.mem_univ _)

lemma isOrthogonal_basisMonomial_fin_zero {L : Type u} [Field L] [CharP L p] {w : Valuation L ℝ≥0} (y : Fin 0 → L) :
    IsOrthogonal w (frobeniusImage p (⊤ : Subfield L)) (fun I : Fin 0 → Fin p => basisMonomial y I) := by
  refine ⟨fun I => by simp [basisMonomial], fun c _ i => ?_⟩
  have : i = default := Subsingleton.elim _ _
  subst this
  rw [Fintype.sum_unique]
  apply le_of_eq
  congr 3 <;> exact Subsingleton.elim _ _

theorem exists_isOrthogonal_approx_integral {k : Type u} [Field k] [Algebra k K] [Desingularization.PerfectBaseField k] [CharP k p]
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) (N : ℕ)
    (hN : ∀ (m : ℕ) (W : Fin m → K), Desingularization.AlgebraicIndependentResidues k v W → m ≤ N) :
    ∃ (b : ℕ) (W : Fin b → K), (∀ i, v (W i) = 1) ∧
      IsOrthogonal v (frobeniusImage p (⊤ : Subfield K)) (fun I : Fin b → Fin p => basisMonomial W I) ∧
      ∀ u, v u ≤ 1 → ∃ a : (Fin b → Fin p) → K, (∀ I, v (a I) ≤ 1) ∧
        v (u - ∑ I, basisMonomial W I * a I ^ p) < 1 := by
  have := charP_valuationResidueField (p := p) v
  choose lf hlf1 hlf2 using fun ξ : ValuationResidueField v => exists_residue_eq ξ
  have hlift : ∀ {m : ℕ} (z : Fin m → ValuationResidueField v),
      IsOrthogonal (trivialValuation (ValuationResidueField v)) (frobeniusImage p ⊤) (fun I : Fin m → Fin p => basisMonomial z I) →
      (∀ i, v (lf (z i)) = 1) ∧
        IsOrthogonal v (frobeniusImage p (⊤ : Subfield K)) (fun I : Fin m → Fin p => basisMonomial (fun i => lf (z i)) I) := by
    intro m z hz
    have h1 : ∀ i, v (lf (z i)) = 1 := fun i =>
      valuation_eq_one_of_residue_ne_zero (hlf1 _) (by rw [hlf2]; exact ne_zero_of_isOrthogonal_basisMonomial hz i)
    refine ⟨h1, isOrthogonal_of_isOrthogonal_residue h1 ?_⟩
    simpa only [hlf2] using hz
  have hB : ∀ (m : ℕ) (z : Fin m → ValuationResidueField v),
      IsOrthogonal (trivialValuation (ValuationResidueField v)) (frobeniusImage p ⊤) (fun I : Fin m → Fin p => basisMonomial z I) → m ≤ N := fun m z hz => by
    obtain ⟨h1, h2⟩ := hlift z hz
    exact hN m _ (residuallyIndependent_of_orthogonal (p := p) v hk h1 h2)
  obtain ⟨b, z, -, -, hOz, hspan⟩ :=
    exists_extension_isOrthogonal_forall_isPowCombination (p := p) N hB N 0 Fin.elim0 (by omega) (isOrthogonal_basisMonomial_fin_zero _)
  obtain ⟨h1, h2⟩ := hlift z hOz
  refine ⟨b, fun i => lf (z i), h1, h2, fun u hu => ?_⟩
  obtain ⟨c, hc, hcu⟩ := hspan (residue v u)
  choose e _ he using fun I => mem_frobeniusImage_iff.1 (hc I)
  refine ⟨fun I => lf (e I), fun I => hlf1 _, ?_⟩
  have hterm : ∀ I, v (basisMonomial (fun i => lf (z i)) I * lf (e I) ^ p) ≤ 1 := fun I => by
    rw [map_mul, map_pow, valuation_mon_eq_one v h1 I, one_mul]; exact pow_le_one₀ zero_le (hlf1 _)
  have hS := Valuation.map_sum_le v fun I (_ : I ∈ Finset.univ) => hterm I
  rw [← residue_eq_zero_iff ((v.map_sub _ _).trans (max_le hu hS)), residue_sub hu hS, hcu,
    residue_sum _ _ fun I _ => hterm I, sub_eq_zero]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [residue_mul ((valuation_mon_eq_one v h1 I).le) (by rw [map_pow]; exact pow_le_one₀ zero_le (hlf1 _)),
    residue_pow (hlf1 _), hlf2, residue_basisMonomial (fun i => (h1 i).le), ← he I, mul_comm]
  simp only [hlf2]

end Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions
