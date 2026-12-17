import Desingularization.LogResolution.StableChartRefinement.ChartTowerOfPointTower
import Desingularization.LocalUniformization.PerfectBaseField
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
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
variable {κg : Subfield Ω}

structure GroupLawData (Φ : AutomorphismFamily κg K a) where
  c : Fin N → K
  a' : Fin N → Ω
  a'' : Fin N → Ω
  Q₁ : K →ₐ[k] Ω
  Q₂ : K →ₐ[k] Ω
  Q₃ : K →ₐ[k] Ω
  j' : Ω ≃ₐ[k] Ω
  j'' : Ω ≃ₐ[k] Ω
  jm : Ω ≃ₐ[k] Ω
  θ : ℝ
  hc : ∀ i, ‖(c i : Ω)‖ ≤ 1
  gauss : IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1
  iso : ∀ z, ‖j' z‖ = ‖z‖ ∧ ‖j'' z‖ = ‖z‖ ∧ ‖jm z‖ = ‖z‖
  apply_eq_self_of_mem : ∀ f ∈ K, j' f = f ∧ jm f = f
  j''K : ∀ f : K, j'' f = Q₁ f
  onA : ∀ i, j' (a i) = a' i ∧ j'' (a i) = a'' i ∧ jm (a i) = a' i + a'' i + c i * a' i * a'' i
  Qdef : ∀ f : K, Q₁ f = j' (Φ.g f) ∧ Q₂ f = j'' (Φ.g f) ∧ Q₃ f = jm (Φ.g f)
  θ_lt : θ < 1
  near : ∀ f : K, ‖Q₃ f - Q₂ f‖ ≤ θ * ‖Q₂ f‖
  hensQ : ∀ f : K, Q₂ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append a' a'')) ∧ Q₃ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append a' a''))

theorem nonempty_groupLawData_of_hasGroupLaw [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K)
    (ha : IsGaussTuple (normValuation Ω) K.val a 1) (Φ : AutomorphismFamily κg K a) (hΦ : Φ.HasGroupLaw) : Nonempty (GroupLawData Φ) := by
  obtain ⟨c, a', a'', Q₁, Q₂, Q₃, j', j'', jm, θ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_groupLaw_data hB hK ha Φ hΦ
  exact ⟨⟨c, a', a'', Q₁, Q₂, Q₃, j', j'', jm, θ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

variable {Φ : AutomorphismFamily κg K a}

theorem GroupLawData.norm_secondEmbedding (G : GroupLawData Φ) (f : K) : ‖G.Q₂ f‖ = ‖(f : Ω)‖ := by
  rw [(G.Qdef f).2.1, (G.iso _).2.1, Φ.iso]

theorem logNormalizer_mem_and_ne_zero_and_norm_coords_le (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) : C.logNormalizer i ∈ K ∧ C.logNormalizer i ≠ 0 ∧ ‖C.coords i‖ ≤ ‖C.logNormalizer i‖ := by
  rcases i with j | j
  · exact ⟨C.mem_of_mem_centerRing (C.x_mem j).1, C.monomialCoords_ne_zero j, le_rfl⟩
  · refine ⟨K.one_mem, one_ne_zero, ?_⟩
    change ‖C.coords (Sum.inr j)‖ ≤ ‖(1 : Ω)‖
    rw [norm_one]
    have := C.valuation_le_one (C.coords_mem (Sum.inr j))
    exact_mod_cast this

theorem GroupLawData.exists_lt_one_norm_sub_le_of_mem_centerRing (G : GroupLawData Φ) (C : ValuationChart (normValuation Ω) K) :
    ∃ θu : ℝ, θu < 1 ∧ ∀ f : K, (f : Ω) ∈ C.R → ‖G.Q₂ f - G.Q₃ f‖ ≤ θu := by
  refine ⟨max G.θ 0, max_lt G.θ_lt one_pos, fun f hf => ?_⟩
  have h1 : ‖(f : Ω)‖ ≤ 1 := by have := C.valuation_le_one hf; exact_mod_cast this
  rw [norm_sub_rev]
  refine (G.near f).trans ?_
  rw [G.norm_secondEmbedding]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) (norm_nonneg _)).trans
    (mul_le_of_le_one_right (le_max_right _ _) h1)

theorem GroupLawData.embedding_sub_div_mem_henselizationOver [CompleteSpace Ω] (G : GroupLawData Φ) (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) (τ : K)
    (hτ : (τ : Ω) = C.coords i) (ϖ : K) (hϖ : max G.θ 0 ≤ ‖(ϖ : Ω)‖) (hϖ0 : (ϖ : Ω) ≠ 0) :
    (G.Q₂ τ - G.Q₃ τ) / ((ϖ : Ω) * C.logNormalizer i) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append G.a' G.a'')) ∧
      ‖(G.Q₂ τ - G.Q₃ τ) / ((ϖ : Ω) * C.logNormalizer i)‖ ≤ 1 := by
  obtain ⟨hnK, hn0, htn⟩ := logNormalizer_mem_and_ne_zero_and_norm_coords_le C i
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField k Ω,
      (E : Set Ω) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append G.a' G.a'')) := ⟨RelativeHenselization.sharpClosureIntermediateField κg _, rfl⟩
  have hKE : ∀ x ∈ K, x ∈ E := fun x hx => by
    rw [← SetLike.mem_coe, hE]; exact mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K _) hx)
  have h2 : G.Q₂ τ ∈ E := by rw [← SetLike.mem_coe, hE]; exact (G.hensQ τ).1
  have h3 : G.Q₃ τ ∈ E := by rw [← SetLike.mem_coe, hE]; exact (G.hensQ τ).2
  refine ⟨?_, ?_⟩
  · rw [← hE]; exact E.div_mem (E.sub_mem h2 h3) (E.mul_mem (hKE _ ϖ.2) (hKE _ hnK))
  · have hpos : 0 < ‖(ϖ : Ω)‖ * ‖C.logNormalizer i‖ := mul_pos (norm_pos_iff.2 hϖ0) (norm_pos_iff.2 hn0)
    rw [norm_div, norm_mul, div_le_one hpos, norm_sub_rev]
    calc ‖G.Q₃ τ - G.Q₂ τ‖ ≤ G.θ * ‖G.Q₂ τ‖ := G.near τ
      _ ≤ max G.θ 0 * ‖C.logNormalizer i‖ := by
        rw [G.norm_secondEmbedding, hτ]; exact mul_le_mul (le_max_left _ _) htn (norm_nonneg _) (le_max_right _ _)
      _ ≤ ‖(ϖ : Ω)‖ * ‖C.logNormalizer i‖ := mul_le_mul_of_nonneg_right hϖ (norm_nonneg _)

theorem toAlgEquiv_monomialCoords_div_mem_henselizationOver [CompleteSpace Ω] (Φ : AutomorphismFamily κg K a) (C : ValuationChart (normValuation Ω) K) (i : Fin C.r) :
    Φ.g (C.x i) / C.x i ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) ∧ ‖Φ.g (C.x i) / C.x i‖ ≤ 1 := by
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField k Ω, (E : Set Ω) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) :=
    ⟨RelativeHenselization.sharpClosureIntermediateField κg _, rfl⟩
  have hx : C.x i ∈ K := C.mem_of_mem_centerRing (C.x_mem i).1
  have h1 : C.x i ∈ E := by
    rw [← SetLike.mem_coe, hE]; exact mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K a) hx)
  have h2 : Φ.g (C.x i) ∈ E := by
    rw [← SetLike.mem_coe, hE, ← Φ.hens_eq]; exact ⟨_, mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K a) hx), rfl⟩
  refine ⟨by rw [← hE]; exact E.div_mem h2 h1, ?_⟩
  rw [norm_div, Φ.iso, div_self (norm_ne_zero_iff.2 (C.monomialCoords_ne_zero i))]

end DominatingCharts
end Desingularization.LogResolution.PushedBall
