import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PositiveOrthantMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.GradedChartDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AdjoinInverseIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ConvexDualityForFaces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.StarBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceIdealPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerFacets
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SubalgebraEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SpanInUnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDualityOfFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAwayRange
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricPolynomialRingNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalChartOfLocalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionGrading
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.Torification Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization LaurentPolynomial
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

theorem isTranscendentalOverImage_of_transcendental (T : K'') (hT : Transcendental K' T) : IsTranscendentalOverImage (IsScalarTower.toAlgHom k K' K'') T := fun p hp =>
  (transcendental_iff.1 hT) p (by rw [Polynomial.aeval_def]; exact hp)

theorem toAlgHom_apply (x : K') : IsScalarTower.toAlgHom k K' K'' x = algebraMap K' K'' x := rfl

theorem exists_laurentEval_eq_coeff_zero_mem_span {T : K''} (hμ : T ≠ 0) {S : Set K''} (hS : ∀ s ∈ S, ∃ l, HasWeight (K' := K') T l s) {y : K''}
    (hy : y ∈ Submodule.span k S) : ∃ φ : K'[T;T⁻¹], laurentEval (IsScalarTower.toAlgHom k K' K'') T hμ φ = y ∧
      laurentEval (IsScalarTower.toAlgHom k K' K'') T hμ (AddMonoidAlgebra.single 0 (φ.coeff 0)) ∈
        Submodule.span k {s | s ∈ S ∧ HasWeight (K' := K') T 0 s} := by
  set i := IsScalarTower.toAlgHom k K' K''
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, g, hg⟩ := hS x hx
    refine ⟨AddMonoidAlgebra.single l g, by rw [laurentEval_single, hg]; rfl, ?_⟩
    by_cases hl : (0 : ℤ) = l
    · subst hl
      rw [coeff_single_self]
      refine Submodule.subset_span ⟨?_, g, ?_⟩
      · rw [laurentEval_single, toAlgHom_apply, ← hg]; exact hx
      · rw [laurentEval_single, toAlgHom_apply]
    · rw [coeff_single_of_ne hl, AddMonoidAlgebra.single_zero, map_zero]; exact Submodule.zero_mem _
  | zero => exact ⟨0, map_zero _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨φ, h1, h2⟩ := hx
    obtain ⟨ψ, h3, h4⟩ := hy
    refine ⟨φ + ψ, by rw [map_add, h1, h3], ?_⟩
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.single_add, map_add]
    exact Submodule.add_mem _ h2 h4
  | smul a x _ hx =>
    obtain ⟨φ, h1, h2⟩ := hx
    refine ⟨AddMonoidAlgebra.single 0 (algebraMap k K' a) * φ, ?_, ?_⟩
    · rw [map_mul, h1, laurentEval_single, zpow_zero, mul_one, AlgHom.commutes, Algebra.smul_def]
    · have e : (AddMonoidAlgebra.single 0 (algebraMap k K' a) * φ).coeff 0 =
          algebraMap k K' a * φ.coeff 0 := by
        have := coeff_single_mul 0 0 (algebraMap k K' a) φ
        rwa [zero_add] at this
      rw [e]
      have e2 : (AddMonoidAlgebra.single 0 (algebraMap k K' a * φ.coeff 0) : K'[T;T⁻¹]) =
          AddMonoidAlgebra.single 0 (algebraMap k K' a) * AddMonoidAlgebra.single 0 (φ.coeff 0) := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add]
      rw [e2, map_mul, laurentEval_single, zpow_zero, mul_one, AlgHom.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ a h2

theorem algebraMap_mem_span_weightZero_of_mem_span {T : K''} (hT : Transcendental K' T) {S : Set K''} (hS : ∀ s ∈ S, ∃ l, HasWeight (K' := K') T l s)
    {x : K'} (hx : algebraMap K' K'' x ∈ Submodule.span k S) :
    algebraMap K' K'' x ∈ Submodule.span k {s | s ∈ S ∧ HasWeight (K' := K') T 0 s} := by
  have ht := isTranscendentalOverImage_of_transcendental (k := k) T hT
  have hμ : T ≠ 0 := ne_zero_of_isTranscendentalOverImage ht
  obtain ⟨φ, h1, h2⟩ := exists_laurentEval_eq_coeff_zero_mem_span hμ hS hx
  have e : φ = AddMonoidAlgebra.single 0 x := by
    apply laurentEval_injective _ T hμ ht
    rw [h1, laurentEval_single, zpow_zero, mul_one]; rfl
  rw [e, coeff_single_self, laurentEval_single, zpow_zero, mul_one] at h2
  exact h2

end

section
variable (k : Type u) {K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']
  [Algebra K' K''] [IsScalarTower k K' K'']

noncomputable def weightZeroCoeff (T : K'') (hμ : T ≠ 0) (y : K'') : K' := by
  classical
  exact if h : ∃ φ : K'[T;T⁻¹], laurentEval (IsScalarTower.toAlgHom k K' K'') T hμ φ = y then
    (Classical.choose h).coeff 0 else 0

variable {k}

theorem weightZeroCoeff_laurentEval {T : K''} (hT : Transcendental K' T) (hμ : T ≠ 0) (φ : K'[T;T⁻¹]) :
    weightZeroCoeff k T hμ (laurentEval (IsScalarTower.toAlgHom k K' K'') T hμ φ) = φ.coeff 0 := by
  unfold weightZeroCoeff
  have h : ∃ ψ : K'[T;T⁻¹], laurentEval (IsScalarTower.toAlgHom k K' K'') T hμ ψ =
      laurentEval (IsScalarTower.toAlgHom k K' K'') T hμ φ := ⟨φ, rfl⟩
  rw [dif_pos h]
  rw [laurentEval_injective _ T hμ (isTranscendentalOverImage_of_transcendental T hT) (Classical.choose_spec h)]

theorem isIntegral_comapBase_of_isIntegral {T : K''} (hT : Transcendental K' T) {C : Subalgebra k K''} (hC : IsWeightInvariant (K' := K') T C) {x : K'}
    (hx : IsIntegral C (algebraMap K' K'' x)) : IsIntegral (comapBase (K := K') C) x := by
  set i := IsScalarTower.toAlgHom k K' K'' with hi
  have ht := isTranscendentalOverImage_of_transcendental (k := k) T hT
  have hμ : T ≠ 0 := ne_zero_of_isTranscendentalOverImage ht
  have hinv : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization.IsWeightInvariant i T C := fun f hf => hC f hf
  have hmem : ∀ c : C, weightZeroCoeff k T hμ c ∈ comapBase (K := K') C := by
    intro c
    obtain ⟨φ, h1, h2⟩ := exists_laurentEval_eq_and_single_mem i T hμ hinv c.2
    rw [← h1, weightZeroCoeff_laurentEval hT]
    have := h2 0
    rw [laurentEval_single, zpow_zero, mul_one] at this
    exact this
  let f0 : C → comapBase (K := K') C := fun c => ⟨_, hmem c⟩
  have hf0 : f0 0 = 0 := by
    apply Subtype.ext
    show weightZeroCoeff k T hμ 0 = 0
    have := weightZeroCoeff_laurentEval (k := k) hT hμ 0
    rw [map_zero] at this; rw [this]; rfl
  have hf1 : f0 1 = 1 := by
    apply Subtype.ext
    show weightZeroCoeff k T hμ 1 = 1
    have := weightZeroCoeff_laurentEval (k := k) hT hμ (AddMonoidAlgebra.single 0 1)
    rw [laurentEval_single, zpow_zero, mul_one, map_one, coeff_single_self] at this
    exact this
  obtain ⟨P, hPm, hP⟩ := hx
  let P0 : Polynomial (comapBase (K := K') C) :=
    ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j (f0 (P.coeff j))
  have hc : ∀ n, P0.coeff n = f0 (P.coeff n) := fun n => by
    simp only [P0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [Finset.mem_range, not_lt] at hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), hf0]
  have hdeg : P0.natDegree ≤ P.natDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hc, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN), hf0]
  have hmon : P0.Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one P.natDegree hdeg ?_
    rw [hc]
    have : P.coeff P.natDegree = 1 := hPm
    rw [this, hf1]
  refine ⟨P0, hmon, ?_⟩
  have hn : P.natDegree < P.natDegree + 1 := Nat.lt_succ_self _
  have hn0 : P0.natDegree < P.natDegree + 1 := lt_of_le_of_lt hdeg hn
  rw [Polynomial.eval₂_eq_sum_range' _ hn0]
  rw [Polynomial.eval₂_eq_sum_range' _ hn] at hP
  choose φ hφ hφC using fun j => exists_laurentEval_eq_and_single_mem i T hμ hinv (P.coeff j).2
  set Φ : K'[T;T⁻¹] := ∑ j ∈ Finset.range (P.natDegree + 1), φ j * AddMonoidAlgebra.single 0 (x ^ j) with hΦ
  have hev : laurentEval i T hμ Φ = 0 := by
    rw [hΦ, map_sum, ← hP]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hφ, laurentEval_single, zpow_zero, mul_one, map_pow]
    rfl
  have hΦ0 : Φ = 0 := by
    apply laurentEval_injective i T hμ ht
    rw [hev, map_zero]
  have hco := congrArg (fun q : K'[T;T⁻¹] => q.coeff 0) hΦ0
  simp only [hΦ, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_mul_single_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hco
  rw [← hco]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc]
  show weightZeroCoeff k T hμ (P.coeff j) * x ^ j = _
  rw [← hφ j, weightZeroCoeff_laurentEval hT]

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter
