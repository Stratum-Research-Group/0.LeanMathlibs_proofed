import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.DegreeSlice
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeSlice
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {K₀ : IntermediateField k K}

theorem eval₂_mem_adjoinOthers {G : MvPolynomial (Fin j) K₀} (χ : Fin j → K) {i₀ : Fin j}
    (hG : ∀ m, G.coeff m ≠ 0 → m i₀ = 0) :
    MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ G ∈ adjoinOthers K₀ χ i₀ := by
  rw [MvPolynomial.eval₂_eq]
  refine sum_mem fun m hm => mul_mem (mem_adjoinOthers_of_mem K₀ χ i₀ (G.coeff m).2) ?_
  refine prod_mem fun a ha => pow_mem ?_ _
  have ha' : a ≠ i₀ := by
    rintro rfl
    exact (Finsupp.mem_support_iff.1 ha) (hG m (MvPolynomial.mem_support_iff.1 hm))
  exact apply_mem_adjoinOthers_of_ne K₀ χ ha'

noncomputable def toPolynomialOver (F : MvPolynomial (Fin j) K₀) (χ : Fin j → K) (i₀ : Fin j) : MvPolynomial Unit (adjoinOthers K₀ χ i₀) :=
  ∑ n ∈ Finset.range (degreeIn F i₀ + 1), MvPolynomial.monomial (Finsupp.single () n)
    ⟨MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ (degreeSlice F i₀ n), eval₂_mem_adjoinOthers χ (fun _ h => (coeff_update_ne_zero_of_coeff_degreeSlice_ne_zero h).1)⟩

theorem eval₂_toPolynomialOver (F : MvPolynomial (Fin j) K₀) (χ : Fin j → K) (i₀ : Fin j) :
    MvPolynomial.eval₂ ((adjoinOthers K₀ χ i₀).val : adjoinOthers K₀ χ i₀ →+* K) (fun _ => χ i₀) (toPolynomialOver F χ i₀) =
      MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ F := by
  conv_rhs => rw [eq_sum_degreeSlice_mul_X_pow F i₀]
  unfold toPolynomialOver
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
    Finsupp.prod_single_index (h := fun (_ : Unit) (e : ℕ) => χ i₀ ^ e) (pow_zero _)]
  rfl

theorem coeff_toPolynomialOver (F : MvPolynomial (Fin j) K₀) (χ : Fin j → K) (i₀ : Fin j) (n : ℕ) (hn : n ≤ degreeIn F i₀) :
    ((MvPolynomial.coeff (Finsupp.single () n) (toPolynomialOver F χ i₀) : adjoinOthers K₀ χ i₀) : K) =
      MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ (degreeSlice F i₀ n) := by
  classical
  unfold toPolynomialOver
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single n]
  · rw [MvPolynomial.coeff_monomial, if_pos rfl]
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    exact hb (Finsupp.single_injective () h)
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) h

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeSlice
