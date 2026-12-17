import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CoordinatesWithTheta
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.PolynomialOverChartRing
noncomputable section

open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def coordsWithThetaAndBoundaryProduct (C : ValuationChart w K) (θ : Ω) : Unit ⊕ (Unit ⊕ C.CoordinateIndex) → Ω := Sum.elim (fun _ => θ) (Sum.elim (fun _ => C.x0) C.coord)

theorem exists_eq_div_of_isStandardEtalePresentation {C : ValuationChart w K} {θ : Ω} {G : Polynomial Ω} (h : C.IsStandardEtalePresentation θ G) {f : Ω} (hf : f ∈ C.R) :
    ∃ g h' : MvPolynomial (Unit ⊕ (Unit ⊕ C.CoordinateIndex)) (groundValuationRing k w), f = aeval (coordsWithThetaAndBoundaryProduct C θ) g / aeval (coordsWithThetaAndBoundaryProduct C θ) h' ∧
      w (aeval (coordsWithThetaAndBoundaryProduct C θ) h') = 1 := by
  have hA : Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))) = (aeval (coordsWithThetaAndBoundaryProduct C θ)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, coordsWithThetaAndBoundaryProduct, Set.Sum.elim_range, Set.Sum.elim_range, Set.range_const,
      Set.range_const, Set.insert_eq, Set.insert_eq C.x0]
  have hR := h.2.2.2.2.2
  rw [RootsNearChartPoints.baseAlgebra_sup_adjoin_eq C θ] at hR
  rw [hR] at hf
  obtain ⟨g, hg, h', hh, h1, rfl⟩ := hf
  rw [hA] at hg hh
  obtain ⟨g', rfl⟩ := hg
  obtain ⟨h'', rfl⟩ := hh
  exact ⟨g', h'', rfl, h1⟩

theorem pderiv_inl_rename_inr_of_commRing {A : Type*} [CommRing A] {ι : Type*} (p : MvPolynomial ι A) :
    pderiv (Sum.inl () : Unit ⊕ ι) (rename Sum.inr p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => simp [Derivation.leibniz, h]

theorem exists_etale_equation_of_isStandardEtalePresentation {C : ValuationChart w K} {θ : Ω} {G : Polynomial Ω} (h : C.IsStandardEtalePresentation θ G) :
    ∃ Γ : MvPolynomial (Unit ⊕ (Unit ⊕ C.CoordinateIndex)) (groundValuationRing k w), aeval (coordsWithThetaAndBoundaryProduct C θ) Γ = 0 ∧
      w (aeval (coordsWithThetaAndBoundaryProduct C θ) (pderiv (.inl ()) Γ)) = 1 := by
  have hB : C.baseAlgebra = (aeval (R := groundValuationRing k w) (Sum.elim (fun _ : Unit => C.x0) C.coord)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Set.Sum.elim_range, Set.range_const, ValuationChart.baseAlgebra, Set.insert_eq]
  have hc : ∀ n, ∃ c : MvPolynomial (Unit ⊕ C.CoordinateIndex) (groundValuationRing k w),
      aeval (Sum.elim (fun _ : Unit => C.x0) C.coord) c = G.coeff n := fun n => by
    have := h.2.1 n; rw [hB] at this; exact this
  choose c hc using hc
  have hcr : ∀ n, aeval (coordsWithThetaAndBoundaryProduct C θ) (rename Sum.inr (c n)) = G.coeff n := fun n => by
    rw [aeval_rename, ← hc n]; rfl
  have hX : aeval (R := groundValuationRing k w) (coordsWithThetaAndBoundaryProduct C θ) (X (Sum.inl ())) = θ := by rw [aeval_X]; rfl
  refine ⟨∑ n ∈ Finset.range (G.natDegree + 1), rename Sum.inr (c n) * X (Sum.inl ()) ^ n, ?_, ?_⟩
  · rw [map_sum, ← h.2.2.2.1, Polynomial.eval_eq_sum_range]
    exact Finset.sum_congr rfl fun n _ => by rw [map_mul, map_pow, hcr, hX]
  · have e : aeval (coordsWithThetaAndBoundaryProduct C θ) (pderiv (Sum.inl ())
        (∑ n ∈ Finset.range (G.natDegree + 1), rename Sum.inr (c n) * X (Sum.inl ()) ^ n)) =
        (Polynomial.derivative G).eval θ := by
      rw [Polynomial.derivative_eval, Polynomial.sum_over_range _ (fun n => by simp), map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Derivation.leibniz, pderiv_inl_rename_inr_of_commRing, Derivation.leibniz_pow, pderiv_X_self]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one, nsmul_eq_mul, map_mul, map_pow, map_natCast, hcr, hX]
      ring
    rw [e]; exact h.2.2.2.2.1

theorem derivation_aeval_eq_sum_pderiv_of_aeval_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation k K Ω) (τK : Unit ⊕ ι → K)
    (Γ : MvPolynomial (Unit ⊕ ι) k) (hΓ : aeval τK Γ = 0) (γ : Ω)
    (hγ : ((aeval τK (pderiv (.inl ()) Γ) : K) : Ω) = γ) (hγ0 : γ ≠ 0) (n : ι → Ω)
    (hDt : ∀ o, D (τK (.inr o)) = n o) (p : MvPolynomial (Unit ⊕ ι) k) :
    D (aeval τK p) = ∑ o, (((aeval τK (pderiv (.inr o) p) : K) : Ω) - ((aeval τK (pderiv (.inl ()) p) : K) : Ω) *
      (γ⁻¹ * ((aeval τK (pderiv (.inr o) Γ) : K) : Ω))) * n o := by
  classical
  have key : ∀ q : MvPolynomial (Unit ⊕ ι) k, D (aeval τK q) =
      ((aeval τK (pderiv (.inl ()) q) : K) : Ω) * D (τK (.inl ())) +
        ∑ o, ((aeval τK (pderiv (.inr o) q) : K) : Ω) * n o := by
    intro q
    rw [derivation_aeval_eq_sum_pderiv D τK q, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, hDt, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
  have h0 := key Γ
  rw [hΓ, map_zero, hγ] at h0
  rw [key p]
  have hφ : D (τK (.inl ())) = -(∑ o, ((aeval τK (pderiv (.inr o) Γ) : K) : Ω) * n o) / γ := by
    rw [eq_div_iff hγ0]; linear_combination -h0
  have hs : ∑ o, ((aeval τK (pderiv (.inl ()) p) : K) : Ω) * (γ⁻¹ * ((aeval τK (pderiv (.inr o) Γ) : K) : Ω)) * n o =
      ((aeval τK (pderiv (.inl ()) p) : K) : Ω) * γ⁻¹ * ∑ o, ((aeval τK (pderiv (.inr o) Γ) : K) : Ω) * n o := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun o _ => by ring
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hs, hφ]; ring

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems
