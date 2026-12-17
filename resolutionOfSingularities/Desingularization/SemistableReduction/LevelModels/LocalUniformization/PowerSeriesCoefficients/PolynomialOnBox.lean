import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DominationUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

noncomputable def boxExponents (ρ D : ℕ) : Finset (Fin ρ →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin ρ => Finset.range (D + 1)).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

theorem mem_boxExponents {ρ D : ℕ} (α : Fin ρ →₀ ℕ) : α ∈ boxExponents ρ D ↔ ∀ i, α i ≤ D := by
  simp only [boxExponents, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    have := hf i
    show f i ≤ D
    omega
  · intro h
    refine ⟨α, fun i => Nat.lt_succ_of_le (h i), ?_⟩
    exact Finsupp.equivFunOnFinite.symm_apply_apply α

section
variable {K : Type u} [Field K] {σ : Type} {ρ : ℕ}

noncomputable def pairMonomial (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K) (α : Fin ρ →₀ ℕ) : MvPowerSeries σ K :=
  ∏ i, F i ^ α i * G i ^ (D - α i)

theorem support_subset_boxExponents {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : ∀ i, q.degreeOf i ≤ D) : q.support ⊆ boxExponents ρ D := by
  intro α hα
  rw [mem_boxExponents]
  intro i
  exact (MvPolynomial.degreeOf_le_iff.mp (hq i)) α hα

theorem homogenization_eq_sum_boxExponents {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : q.support ⊆ boxExponents ρ D) (F G : Fin ρ → MvPowerSeries σ K) :
    homogenization q D F G = ∑ α ∈ boxExponents ρ D, C (q.coeff α) * pairMonomial D F G α := by
  unfold homogenization pairMonomial
  apply Finset.sum_subset hq
  intro α _ hα
  rw [MvPolynomial.notMem_support_iff.mp hα, map_zero, zero_mul]

theorem coeff_homogenization {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : q.support ⊆ boxExponents ρ D) (F G : Fin ρ → MvPowerSeries σ K)
    (d : σ →₀ ℕ) : coeff d (homogenization q D F G) = ∑ a : boxExponents ρ D, q.coeff a.1 * coeff d (pairMonomial D F G a.1) := by
  rw [homogenization_eq_sum_boxExponents hq, map_sum]
  rw [← Finset.sum_coe_sort (boxExponents ρ D)]
  simp only [coeff_C_mul]

noncomputable def polynomialOnBox (D : ℕ) (g : boxExponents ρ D → K) : MvPolynomial (Fin ρ) K :=
  ∑ a : boxExponents ρ D, MvPolynomial.monomial a.1 (g a)

theorem coeff_polynomialOnBox {D : ℕ} (g : boxExponents ρ D → K) (β : Fin ρ →₀ ℕ) :
    (polynomialOnBox D g).coeff β = if h : β ∈ boxExponents ρ D then g ⟨β, h⟩ else 0 := by
  classical
  unfold polynomialOnBox
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨β, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hb'; exact hb (Subtype.ext hb')
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    rintro rfl; exact h b.2

theorem coeff_polynomialOnBox_val {D : ℕ} (g : boxExponents ρ D → K) (a : boxExponents ρ D) : (polynomialOnBox D g).coeff a.1 = g a := by
  rw [coeff_polynomialOnBox, dif_pos a.2]

theorem support_polynomialOnBox_subset {D : ℕ} (g : boxExponents ρ D → K) : (polynomialOnBox D g).support ⊆ boxExponents ρ D := by
  intro β hβ
  by_contra h
  rw [MvPolynomial.mem_support_iff, coeff_polynomialOnBox, dif_neg h] at hβ
  exact hβ rfl

theorem degreeOf_polynomialOnBox_le {D : ℕ} (g : boxExponents ρ D → K) (i : Fin ρ) : (polynomialOnBox D g).degreeOf i ≤ D := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro β hβ
  exact (mem_boxExponents β).mp (support_polynomialOnBox_subset g hβ) i
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra vk.integer K) {σ : Type}

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d; rw [coeff_mul]; exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_one : HasCoeffsIn (z : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_one]; split_ifs
  · exact z.one_mem
  · exact z.zero_mem

theorem hasCoeffsIn_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : HasCoeffsIn (z : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one z
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul z ih hF

theorem hasCoeffsIn_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    HasCoeffsIn (z : Set K) (∏ i ∈ s, F i) :=
  Finset.prod_induction _ (fun G => HasCoeffsIn (z : Set K) G) (fun _ _ ha hb => hasCoeffsIn_mul z ha hb) (hasCoeffsIn_one z) hF

theorem hasCoeffsIn_pairMonomial {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (α : Fin ρ →₀ ℕ) : HasCoeffsIn (z : Set K) (pairMonomial D F G α) :=
  hasCoeffsIn_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _)

end

theorem pairMonomial_map {K K' : Type u} [Field K] [Field K'] (φ : K →+* K') {σ : Type} {ρ D : ℕ}
    (F G : Fin ρ → MvPowerSeries σ K) (α : Fin ρ →₀ ℕ) :
    pairMonomial D (fun i => MvPowerSeries.map φ (F i)) (fun i => MvPowerSeries.map φ (G i)) α = MvPowerSeries.map φ (pairMonomial D F G α) := by
  unfold pairMonomial
  simp only [map_prod, map_mul, map_pow]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
