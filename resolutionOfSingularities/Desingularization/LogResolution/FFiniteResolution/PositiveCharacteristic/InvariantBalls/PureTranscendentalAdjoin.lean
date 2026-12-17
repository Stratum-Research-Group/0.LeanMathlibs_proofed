import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionNorm
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem exists_eval₂_eq_of_mem_adjoin (i : K →ₐ[k] K') (v : Fin s → K') (R₀ : Subalgebra k K) :
    ∀ g ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v), ∃ P : MvPolynomial (Fin s) K,
      (∀ d, P.coeff d ∈ R₀) ∧ g = MvPolynomial.eval₂ (i : K →+* K') v P := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨MvPolynomial.C r, fun d => ?_, by rw [MvPolynomial.eval₂_C]; rfl⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact hr
      · exact R₀.zero_mem
    · refine ⟨MvPolynomial.X a, fun d => ?_, by rw [MvPolynomial.eval₂_X]⟩
      rw [MvPolynomial.coeff_X]
      split_ifs
      · exact R₀.one_mem
      · exact R₀.zero_mem
  | algebraMap r =>
    refine ⟨MvPolynomial.C (algebraMap k K r), fun d => ?_, ?_⟩
    · rw [MvPolynomial.coeff_C]
      split_ifs
      · exact R₀.algebraMap_mem r
      · exact R₀.zero_mem
    · rw [MvPolynomial.eval₂_C]
      exact (i.commutes r).symm
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P + Q, fun d => ?_, by rw [MvPolynomial.eval₂_add]⟩
    rw [MvPolynomial.coeff_add_apply]
    exact R₀.add_mem (hP d) (hQ d)
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun d => ?_, by rw [MvPolynomial.eval₂_mul]⟩
    rw [MvPolynomial.coeff_mul]
    exact R₀.sum_mem fun x _ => R₀.mul_mem (hP _) (hQ _)

theorem toFun_eval₂_le {η' : SeminormPoint k K'} (hw : η'.R = ⊤) (i : K →ₐ[k] K') (v : Fin s → K') (P : MvPolynomial (Fin s) K)
    (t : ℝ) (ht : 0 ≤ t) (h : ∀ d, η'.v (i (P.coeff d)) * radiusPow (fun a => η'.v (v a)) d ≤ t) :
    η'.v (MvPolynomial.eval₂ (i : K →+* K') v P) ≤ t := by
  rw [MvPolynomial.eval₂_eq]
  refine toFun_sum_le hw _ _ t ht fun d _ => ?_
  rw [toFun_mul hw, toFun_prod hw]
  simp only [toFun_pow hw]
  exact h d

theorem isFractionSubalgebra_adjoin {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) {S : Subalgebra k K} (hS : IsFractionSubalgebra S) :
    IsFractionSubalgebra (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) := by
  set S' := Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤
      IntermediateField.adjoin k (S' : Set K') := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨x, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, c, hc, -, rfl⟩ := hS x
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
        (IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)))
    · exact IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  rw [hV.2] at hle
  intro x
  obtain ⟨r, hr, q, hq, rfl⟩ :=
    IntermediateField.mem_adjoin_iff_div.1 (hle (IntermediateField.mem_top (x := x)))
  rw [Algebra.adjoin_eq] at hr hq
  by_cases h0 : q = 0
  · exact ⟨0, S'.zero_mem, 1, S'.one_mem, one_ne_zero, by rw [h0, div_zero, zero_div]⟩
  · exact ⟨r, hr, q, hq, h0, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne
