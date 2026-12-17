import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.IsometryImage
import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ValuationClosure
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem norm_symm_apply_eq_of_norm_apply_eq {g : Ω ≃ₐ[k] Ω} (hg : ∀ z, ‖g z‖ = ‖z‖) (z : Ω) : ‖g.symm z‖ = ‖z‖ := by
  have h := hg (g.symm z)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem symm_apply_eq_self_of_apply_eq_self {g : Ω ≃ₐ[k] Ω} {x : Ω} (h : g x = x) : g.symm x = x :=
  (AlgEquiv.symm_apply_eq g).2 h.symm

theorem mem_henselizationOver_of_mem {F : IntermediateField k Ω} {x : Ω} (hx : x ∈ F) : x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) F :=
  mem_henselizationOver hx

theorem isGaussTuple_of_append {F : IntermediateField k Ω} {N M : ℕ} {a : Fin N → Ω} {c : Fin M → Ω}
    {r : Fin N → ℝ≥0} {r' : Fin M → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) F.val (Fin.append a c) (Fin.append r r')) : IsGaussTuple (normValuation Ω) F.val a r := by
  refine ⟨fun i => by simpa using hG.1 (Fin.castAdd M i), fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename (Fin.castAdd M) p) (d.mapDomain (Fin.castAdd M))
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective _ _), MvPolynomial.eval₂_rename] at h
  have e : (Fin.append a c ∘ Fin.castAdd M) = a := by
    funext i
    simp
  rw [e] at h
  have h1 : ∀ i : Fin M, (d.mapDomain (Fin.castAdd M)) (Fin.natAdd N i) = 0 := fun i =>
    Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this
      omega)
  have hp : ∏ i, (Fin.append r r') i ^ (d.mapDomain (Fin.castAdd M)) i = ∏ i, r i ^ d i := by
    rw [Fin.prod_univ_add]
    simp [Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective _ _), h1]
  rwa [hp] at h

theorem map_mem_adjoinTuple_of_fixes_of_permutes {L : IntermediateField k Ω} {M : ℕ} {b : Fin M → Ω} (j : Ω ≃ₐ[k] Ω) (τ : Fin M → Fin M)
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (τ i)) : ∀ f ∈ adjoinTuple L b, j f ∈ adjoinTuple L b := by
  have hle : adjoinTuple L b ≤ (adjoinTuple L b).map (j.symm : Ω →ₐ[k] Ω) := by
    refine sup_le (fun f hf => ⟨f, (le_sup_left : L ≤ adjoinTuple L b) hf, symm_apply_eq_self_of_apply_eq_self (hjL f hf)⟩) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨b (τ i), (le_sup_right : IntermediateField.adjoin k (Set.range b) ≤ adjoinTuple L b)
      (IntermediateField.subset_adjoin k _ ⟨τ i, rfl⟩), by
        rw [← hjb]
        exact AlgEquiv.symm_apply_apply j (b i)⟩
  intro f hf
  obtain ⟨x, hx, hxf⟩ := hle hf
  have hfx : j f = x := by
    rw [← hxf]
    exact AlgEquiv.apply_symm_apply j x
  rw [hfx]
  exact hx

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend
