import Desingularization.LogResolution.HahnFieldEmbeddings.ExtensionValuation
import Desingularization.LogResolution.StableChartRefinement.GaussTupleSwap
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
import Desingularization.LogResolution.StableChartRefinement.FourthChartPointMap
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.HenselianFunctions.HenselLemma

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isGaussTuple_scaledParams_adjoinTuple (Y : PushedValuationWithFamilies X) : IsGaussTuple (normValuation Ω) (adjoinTuple K ![Y.u]).val Y.s' 1 := by
  have h1 := GaussTupleAppend.isGaussTuple_mono (le_sup_left : K ≤ adjoinTuple K a) Y.gauss
  have h2 := GaussTupleAppend.isGaussTuple_of_append h1
  exact MonomialElements.isGaussTuple_of_append_left h2

theorem isGaussTuple_scaledParams_extensionField (Z : GaussExtension Y) : IsGaussTuple (normValuation Ω) (extensionField Z).val Y.s' 1 := by
  have hle : adjoinTuple (adjoinTuple K ![Y.u]) Y.s' ≤
      adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine le_trans ?_ le_sup_left
    have hK : K ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
      le_trans le_sup_left le_sup_left
    have hT : ∀ j, Fin.append ![Y.u] (Fin.append Y.s' Y.c) j ∈
        adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) := fun j =>
      (le_sup_right : _ ≤ adjoinTuple (adjoinTuple K a) _) (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
    refine sup_le (sup_le hK ?_) ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have := hT (Fin.castAdd (X.e + X.e) 0)
      simp only [Fin.append_left] at this
      simpa using this
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have := hT (Fin.natAdd 1 (Fin.castAdd X.e i))
      simp only [Fin.append_right, Fin.append_left] at this
      exact this
  have h2 := GaussTupleAppend.isGaussTuple_mono hle Z.gauss
  exact MonomialElements.isGaussTuple_adjoinTuple_swap (isGaussTuple_scaledParams_adjoinTuple Y) h2

theorem isGaussPoint_integerInclusion_scaledParams (Z : GaussExtension Y) : Desingularization.HenselianFunctions.IsGaussPoint (integerInclusion Z) Y.s' := by
  have hG := isGaussTuple_scaledParams_extensionField Z
  refine ⟨fun i => ?_, fun q d => ?_⟩
  · have := hG.1 i
    rw [NormedField.valuation_apply] at this
    have h : ‖Y.s' i‖ = 1 := by rw [← coe_nnnorm, this]; simp
    exact h.le
  · have h := hG.2 (MvPolynomial.map (extensionValuation Z).integer.subtype q) d
    rw [coeff_map, eval₂_map] at h
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one,
      NormedField.valuation_apply] at h
    have h' : ‖integerInclusion Z (q.coeff d)‖₊ ≤ ‖Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) Y.s' q‖₊ := h
    exact_mod_cast h'

end Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
