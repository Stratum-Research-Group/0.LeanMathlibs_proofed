import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularChartAlongChain
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.BoundaryPSpanningStability
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedNextCoordinate
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.SimpleRootMonomialClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdjoinSeparableRootInvariant
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialInChartToCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeStepMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.InitialChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickUniformizationChain
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HassePartialSums
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CompletionTransferAlongSteps
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RecenteringStepValuations
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdjoinRootMonomialQuotients
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialPairs
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FinitenessOfStepPairs
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RecenteringOrAdjoinStep
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TwistedCaseDominantCoefficient
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DominantCoefficientInCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionEval
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AbsoluteCoordinatesPIndependence
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DominantIndexAndPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeSeriesFactorization
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosestCenterWeierstrassFactorization
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricModification
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricChartEssFiniteType
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdjoinModel
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DominantMonomialTaylorExpansion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldReexpansionIndex
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricCase
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ReductionOrderRootCountBound
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeSeriesReexpansionIndex
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TaylorShiftStrassmannIndex
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.LinkedStepRecords
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.NonarchimedeanRouche
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldValuationClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialTaylorExpansion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldCompletionInclusions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricChartFFinite
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TwistInjectivity
open scoped NNReal IntermediateField
open Polynomial
universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartData Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange
variable (p : ℕ) [Fact p.Prime]

def ToricChartResolutionOfMemClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K : IntermediateField κ₀ Ω), Algebra.EssFiniteType κ₀ K → ThickLocalUniformization.IsFFinite κ₀ p → ∀ (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ)
      (S : Finset (Fin d0.r → ℤ)), (∀ a ∈ S, w (∏ i, ((d0.x i : d0.R) : Ω) ^ a i) < 1) →
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) →
      ∃ (l : IntermediateField d0.κ'' Ω) (C : CoordinateChart p w d0.κ'' l) (hr : 0 < Desingularization.rationalRank (Desingularization.restrict w l))
        (hinv : ∀ f ∈ adicCompletion w C.ambientSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w C.ambientSubring) ∧
          (∏ i, C.boundary p w i) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p),
        adicCompletion w d0.R.toSubring ⊆ adicCompletion w C.ambientSubring ∧
        (∀ i, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ((d0.x i : d0.R) : Ω)) ∧
        (∀ a ∈ S, ∃ u ∈ adicCompletion w C.ambientSubring, ∃ b : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ, (∀ j, 1 ≤ b j) ∧
          ∏ i, ((d0.x i : d0.R) : Ω) ^ a i = u * ∏ j, C.boundary p w j ^ b j) ∧
        CoordsIsPBasisOfClosure p w K (dataOfChart C κ₀ τ d0.triv d0.res hr hinv) ∧
        HasRankAndResidueCoords p w K (dataOfChart C κ₀ τ d0.triv d0.res hr hinv) ∧
        ∀ f ∈ C.ambientSubring, ∃ a ∈ d0.R, ∃ m ∈ d0.R, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) m ∧ f = a / m

def ToricResolutionOfMemClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K : IntermediateField κ₀ Ω), Algebra.EssFiniteType κ₀ K → ThickLocalUniformization.IsFFinite κ₀ p → ∀ (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ)
      (S : Finset (Fin d0.r → ℤ)), (∀ a ∈ S, w (∏ i, ((d0.x i : d0.R) : Ω) ^ a i) < 1) →
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) →
      ∃ d : RegularLocalChartData p w κ₀ τ, adicCompletion w d0.R.toSubring ⊆ adicCompletion w d.R.toSubring ∧
        (∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ((d0.x i : d0.R) : Ω)) ∧
        (∀ a ∈ S, ∃ u ∈ adicCompletion w d.R.toSubring, ∃ b : Fin d.r → ℕ, (∀ j, 1 ≤ b j) ∧
          ∏ i, ((d0.x i : d0.R) : Ω) ^ a i = u * ∏ j, ((d.x j : d.R) : Ω) ^ b j) ∧
        CoordsIsPBasisOfClosure p w K d ∧ HasRankAndResidueCoords p w K d ∧
        ∀ f ∈ d.R, ∃ a ∈ d0.R, ∃ m ∈ d0.R, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) m ∧ f = a / m

def MonomialPairsOrderedOfMemClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K : IntermediateField κ₀ Ω), Algebra.EssFiniteType κ₀ K → ThickLocalUniformization.IsFFinite κ₀ p → ∀ (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ)
      (P : Finset (Ω × Ω)),
      (∀ pr ∈ P, (pr.1 = 0 ∨ IsMonomialInCompletion w d0.R.toSubring (fun i => ((d0.x i : d0.R) : Ω)) pr.1) ∧
        (pr.2 = 0 ∨ IsMonomialInCompletion w d0.R.toSubring (fun i => ((d0.x i : d0.R) : Ω)) pr.2)) →
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) →
      ∃ d : RegularLocalChartData p w κ₀ τ, adicCompletion w d0.R.toSubring ⊆ adicCompletion w d.R.toSubring ∧
        (∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ((d0.x i : d0.R) : Ω)) ∧
        QuotientsOfPairsIntegral d (P : Set (Ω × Ω)) ∧ CoordsIsPBasisOfClosure p w K d ∧ HasRankAndResidueCoords p w K d ∧
        ∀ f ∈ d.R, ∃ a ∈ d0.R, ∃ m ∈ d0.R, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) m ∧ f = a / m

def MonomialPairsOrderedPreservingClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K : IntermediateField κ₀ Ω), Algebra.EssFiniteType κ₀ K → ThickLocalUniformization.IsFFinite κ₀ p → ∀ (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ)
      (P : Finset (Ω × Ω)),
      (∀ pr ∈ P, (pr.1 = 0 ∨ IsMonomialInCompletion w d0.R.toSubring (fun i => ((d0.x i : d0.R) : Ω)) pr.1) ∧
        (pr.2 = 0 ∨ IsMonomialInCompletion w d0.R.toSubring (fun i => ((d0.x i : d0.R) : Ω)) pr.2)) →
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) → IsBoundaryPSpanningRegularChart p w d0 →
      ∃ d : RegularLocalChartData p w κ₀ τ, adicCompletion w d0.R.toSubring ⊆ adicCompletion w d.R.toSubring ∧
        (∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ((d0.x i : d0.R) : Ω)) ∧
        QuotientsOfPairsIntegral d (P : Set (Ω × Ω)) ∧ CoordsIsPBasisOfClosure p w K d ∧ HasRankAndResidueCoords p w K d ∧
        ∀ A : Subring Ω, (∀ f ∈ d0.R, f ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
          ∀ f ∈ d.R, f ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))

def ChainFinishOfEssFiniteType : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (K : IntermediateField κ₀ Ω), (K : Set Ω) = K₀ → Algebra.EssFiniteType κ₀ K → ThickLocalUniformization.IsFFinite κ₀ p →
    ∀ (A₀ : Subring Ω) (N : ℕ) (τ : Fin N → Ω) (ch : ThickUniformizationChain p w κ₀ K₀ (n + 1) r₀ d₀ ψ),
      ψ ∈ A₀ → (∀ i, τ i ∈ A₀) → (A₀ : Set Ω) ⊆ adicCompletion w (ch.st 0).centerSubring →
      (ch.st (Fin.last ch.len)).potential = 0 → ch.AdjoinFollowedByMatchingStep → (∀ i, IsBoundaryPSpanning p w (ch.st i) τ) →
      ∃ (d : RegularLocalChartData p w κ₀ τ) (β : Fin (ch.len + 1) → Ω) (βb : Fin ch.len → Ω),
        (A₀ : Set Ω) ⊆ adicCompletion w d.R.toSubring ∧ CoordsIsPBasisOfClosure p w K d ∧ HasRankAndResidueCoords p w K d ∧
        IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ψ ∧
        (∀ i, RefinesStateBoundary d (ch.st i).toUniformizationState) ∧ (∀ i, IsMonomialFactorOfU d (ch.st i).toUniformizationState (β i)) ∧
        (∀ i : Fin ch.len, (ch.rc i).kind = 3 →
          βb i ≠ 0 ∧ ((ch.st i.castSucc).U ^ p ^ (ch.rc i).j - (ch.rc i).a) / βb i ∈ adicCompletion w d.R.toSubring ∧
          ∀ j, 2 ≤ j → βb i ^ (j - 1) * (hasseDeriv j (ch.rc i).f).eval (ch.rc i).a /
            (derivative (ch.rc i).f).eval (ch.rc i).a / d.boundaryProd ∈ adicCompletion w d.R.toSubring) ∧
        (∀ i : Fin ch.len,
          QuotientsOfPairsIntegral d (stepPairsFull p w (ch.st i.castSucc) (ch.rc i) (β i.castSucc) (β i.succ) (βb i))) ∧
        (StateLiesIn (monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) (ch.st (Fin.last ch.len)).toUniformizationState →
          ∀ f ∈ d.R, f ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) ∧
        (∀ g : Ω, IsMonomialInChart p w (ch.st 0).ch g → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g) ∧
        ∀ i, QuotientsOfPairsIntegral d (chartPairs p w (ch.st i))

variable {p}

theorem toricChartResolutionOfMemClosure_of_existsToricChart (hT : ExistsToricChartOfEssFiniteTypeOfFFinite.{u} p) : ToricChartResolutionOfMemClosure.{u} p := by
  intro Ω _ _ _ w hc κ₀ K hEK hFF N τ d0 S hS hSp hRk hF
  obtain ⟨C, hinv, hR, hx, hS', hsp, hpi, hQ⟩ := hT Ω w hc κ₀ K hEK hFF N τ d0 S hS hSp hRk hF
  have hrk : Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) = d0.r := rationalRank_restrict_chartField w K d0 hRk hF
  have hr : 0 < Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) := hrk ▸ d0.rpos
  refine ⟨chartField d0, C, hr, hinv, adicCompletion_mono w (R := d0.R.toSubring) (R' := C.ambientSubring) (fun f hf => hR ⟨f, hf⟩),
    hx, hS', ⟨hsp, hpi⟩, ⟨hrk.trans hRk.1, ?_⟩, hQ⟩
  obtain ⟨W0, hW0⟩ := hRk.2
  exact ⟨fun i => ⟨((W0 i : d0.R) : Ω), hR (W0 i)⟩, fun P hP => hW0 P hP⟩

theorem toricResolutionOfMemClosure_of_toricChartResolution (h : ToricChartResolutionOfMemClosure.{u} p) : ToricResolutionOfMemClosure.{u} p := by
  intro Ω _ _ _ w hc κ₀ K hEK hFF N τ d0 S hS hSp hRk hF
  obtain ⟨l, C, hr, hinv, h1, h2, h3, h4, h5, h6⟩ := h Ω w hc κ₀ K hEK hFF N τ d0 S hS hSp hRk hF
  exact ⟨dataOfChart C κ₀ τ d0.triv d0.res hr hinv, h1, h2, h3, h4, h5, h6⟩

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialExponent

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem monomialPairsOrderedOfMemClosure_of_toricResolution (h : ToricResolutionOfMemClosure.{u} p) : MonomialPairsOrderedOfMemClosure.{u} p := by
  intro Ω _ _ _ w hc κ₀ K hEK hFF N τ d0 P hP hSp hRk hF
  classical
  set X0 : Fin d0.r → Ω := fun i => ((d0.x i : d0.R) : Ω) with hX0
  let ex : Ω → Fin d0.r → ℤ := monomialExponent w d0.R.toSubring X0
  let S : Finset (Fin d0.r → ℤ) :=
    (P.image fun pr => ex pr.1 - ex pr.2).filter fun a => w (∏ i, X0 i ^ a i) < 1
  have hS : ∀ a ∈ S, w (∏ i, X0 i ^ a i) < 1 := fun a ha => (Finset.mem_filter.1 ha).2
  obtain ⟨d, hinc, hx0, hT, hSp', hRk', hst⟩ := h Ω w hc κ₀ K hEK hFF N τ d0 S hS hSp hRk hF
  refine ⟨d, hinc, hx0, ?_, hSp', hRk', hst⟩
  let H := AdicCompletionMembership.completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)
  have hxd : ∀ j, ((d.x j : d.R) : Ω) ∈ H := fun j => AdicCompletionMembership.mem_adicCompletion_of_mem w d.R.toSubring (regularLocalChartData_boundaryCoord_mem d j)
  intro pr hpr h2
  have hprP : pr ∈ P := Finset.mem_coe.1 hpr
  obtain ⟨hm1, hm2⟩ := hP pr hprP
  have hm2' := hm2.resolve_left h2
  by_cases h1 : pr.1 = 0
  · rw [h1, zero_div, zero_div]; exact ⟨fun _ => H.zero_mem, fun _ => H.zero_mem⟩
  have hm1' := hm1.resolve_left h1
  obtain ⟨e1, he1, he10, he1', hf1⟩ := exists_unit_mul_prod_pow_of_isMonomialInCompletion hm1'
  obtain ⟨e2, he2, he20, he2', hf2⟩ := exists_unit_mul_prod_pow_of_isMonomialInCompletion hm2'
  have hX00 : ∀ i, X0 i ≠ 0 := regularLocalChartData_boundaryCoord_ne_zero d0
  have hq : pr.1 / pr.2 = (e1 * ∏ i, X0 i ^ ex pr.1 i) / (e2 * ∏ i, X0 i ^ ex pr.2 i) := by
    rw [← hf1, ← hf2]
  have hdiv : ∏ i, X0 i ^ (ex pr.1 - ex pr.2) i = (∏ i, X0 i ^ ex pr.1 i) / ∏ i, X0 i ^ ex pr.2 i := by
    rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.sub_apply, zpow_sub₀ (hX00 i)]
  have hid : pr.1 / pr.2 = (e1 * e2⁻¹) * ∏ i, X0 i ^ (ex pr.1 - ex pr.2) i := by
    rw [hq, hdiv, mul_div_mul_comm, div_eq_mul_inv e1]
  have hwe : w (e1 * e2⁻¹) = 1 := by
    rw [map_mul, valuation_eq_one_of_inv_mem_adicCompletion (regularLocalChartData_valuation_le_one d0) he1 he10 he1', map_inv₀, valuation_eq_one_of_inv_mem_adicCompletion (regularLocalChartData_valuation_le_one d0) he2 he20 he2', inv_one,
      one_mul]
  have hwq : w (pr.1 / pr.2) = w (∏ i, X0 i ^ (ex pr.1 - ex pr.2) i) := by rw [hid, map_mul, hwe, one_mul]
  have hE : e1 * e2⁻¹ ∈ H := hinc (AdicCompletionMembership.mul_mem_adicCompletion w d0.R.toSubring (regularLocalChartData_valuation_le_one d0) he1 he2')
  have hcase : w (∏ i, X0 i ^ (ex pr.1 - ex pr.2) i) < 1 → ∃ u ∈ adicCompletion w d.R.toSubring, ∃ b : Fin d.r → ℕ,
      (∀ j, 1 ≤ b j) ∧ ∏ i, X0 i ^ (ex pr.1 - ex pr.2) i = u * ∏ j, ((d.x j : d.R) : Ω) ^ b j :=
    fun hlt => hT _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨pr, hprP, rfl⟩, hlt⟩)
  have hw2 : w pr.2 ≠ 0 := (map_ne_zero w).2 h2
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · have hle1 : w (∏ i, X0 i ^ (ex pr.1 - ex pr.2) i) ≤ 1 := by
      rw [← hwq, map_div₀]; exact div_le_one_of_le₀ hle (by positivity)
    rcases lt_or_eq_of_le hle1 with hlt | heq
    · obtain ⟨u, hu, b, hb, hub⟩ := hcase hlt
      rw [hid, hub]; exact H.mul_mem hE (H.mul_mem hu (H.prod_mem fun j _ => H.pow_mem (hxd j) _))
    · have ha0 : ex pr.1 - ex pr.2 = 0 := d0.val.2 _ (by
        rw [map_prod] at heq; simpa [map_zpow₀] using heq)
      rw [hid, ha0]; simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]; exact hE
  · have hlt' : w (∏ i, X0 i ^ (ex pr.1 - ex pr.2) i) < 1 := by
      rw [← hwq, map_div₀]; exact (div_lt_one (pos_iff_ne_zero.2 hw2)).2 hlt
    obtain ⟨u, hu, b, hb, hub⟩ := hcase hlt'
    have hμ0 : d.boundaryProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => regularLocalChartData_boundaryCoord_ne_zero d i
    have hsplit : ∏ j, ((d.x j : d.R) : Ω) ^ b j = (∏ j, ((d.x j : d.R) : Ω) ^ (b j - 1)) * d.boundaryProd := by
      rw [RegularLocalChartData.boundaryProd, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_succ, Nat.sub_add_cancel (hb j)]
    rw [hid, hub, hsplit]
    have e : e1 * e2⁻¹ * (u * ((∏ j, ((d.x j : d.R) : Ω) ^ (b j - 1)) * d.boundaryProd)) / d.boundaryProd =
        e1 * e2⁻¹ * (u * ∏ j, ((d.x j : d.R) : Ω) ^ (b j - 1)) := by
      field_simp
    rw [e]; exact H.mul_mem hE (H.mul_mem hu (H.prod_mem fun j _ => H.pow_mem (hxd j) _))

theorem monomialPairsOrderedPreservingClosure_of_toricResolution (h : ToricResolutionOfMemClosure.{u} p) : MonomialPairsOrderedPreservingClosure.{u} p := by
  intro Ω _ _ _ w hc κ₀ K hEK hFF N τ d0 P hP hSp hRk hF _hIP
  obtain ⟨d, hinc, hx0, hNP, hSp', hRk', hst⟩ := monomialPairsOrderedOfMemClosure_of_toricResolution h Ω w hc κ₀ K hEK hFF N τ d0 P hP hSp hRk hF
  refine ⟨d, hinc, hx0, hNP, hSp', hRk', fun A hD0 f hf => ?_⟩
  obtain ⟨a, ha, m, hm, hmm, rfl⟩ := hst f hf
  exact div_mem_monomialFractionClosure d A (hD0 a ha) (hD0 m hm) hmm (AdicCompletionMembership.mem_adicCompletion_of_mem w d.R.toSubring hf)

theorem monomialPairsOrderedPreservingClosure_of_existsToricChart (hM : ExistsToricChartOfEssFiniteTypeOfFFinite.{u} p) : MonomialPairsOrderedPreservingClosure.{u} p :=
  monomialPairsOrderedPreservingClosure_of_toricResolution (toricResolutionOfMemClosure_of_toricChartResolution (toricChartResolutionOfMemClosure_of_existsToricChart hM))

theorem monomialPairsOrderedPreservingClosure : MonomialPairsOrderedPreservingClosure.{u} p :=
  monomialPairsOrderedPreservingClosure_of_existsToricChart (existsToricChartOfEssFiniteTypeOfFFinite (p := p))

section

theorem chainFinishOfEssFiniteType_of_monomialPairsClosure (hBoundaryPSpanningChart : ExistsBoundaryPSpanningChartAtZeroPotential.{u} p) (hPN : MonomialPairsOrderedPreservingClosure.{u} p) (hM1 : MonomialsTransferAlongStep.{u} p)
    (hMT : MonomialTransfersOfHatSubset.{u}) (hM3 : BackwardMonomialOkOfNamedPairs.{u} p) (hRB : ExistsAdjoinRootRecordMonomial.{u} p) (hSelf : BoundaryCoordIsMonomial.{u} p)
    (hPM : NamedStepPairsMonomial.{u} p) (hM4 : StepPairsOkOfNamedPairsAndBackwardPairOk.{u} p) (hAdjoinRootPairsMonomial : AdjoinRootRecordPairsMonomial.{u} p) (hPF : StepPairsFinite.{u} p)
    (hAdjoinRootPairsFinite : AdjoinRootRecordPairsFinite.{u} p) : ChainFinishOfEssFiniteType.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK hEK hFF A₀ N τ ch hψA hτA hA0 hpot hOk hinv
  classical
  have hF : ∃ F : Subfield Ω, (F : Set Ω) = K₀ := ⟨K.toSubfield, hK⟩
  obtain ⟨d0, βM, hψ0, hM1L, hMonoL, hM3L, hSp0, hRk0, hD0, hYL, hCl, hIP⟩ :=
    hBoundaryPSpanningChart Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK (ch.st (Fin.last ch.len)) N τ hpot (hinv _)
  have hM1all : ∀ i, RefinesStateBoundary d0 (ch.st i).toUniformizationState := by
    intro i
    induction i using Fin.reverseInduction with
    | last => exact hM1L
    | cast j hj =>
      have hs := hM1 Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE _ _ (ch.rc j) (ch.rel j)
      exact ⟨fun f hf => hj.1 (hs.1 hf),
        fun k => hMT Ω w _ _ _ _ hj.1 hj.2 _ (hs.2.1 _ (hSelf Ω w _ _ (ch.st j.castSucc).ch k))⟩
  have hMonoAll : ∀ i, ∀ g : Ω, IsMonomialInChart p w (ch.st i).ch g →
      IsMonomialInCompletion w d0.R.toSubring (fun k => ((d0.x k : d0.R) : Ω)) g := by
    intro i
    induction i using Fin.reverseInduction with
    | last => exact hMonoL
    | cast j _ =>
      intro g hg
      have hs := hM1 Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE _ _ (ch.rc j) (ch.rel j)
      exact hMT Ω w _ _ _ _ (hM1all j.succ).1 (hM1all j.succ).2 _ (hs.2.1 _ hg)
  let β : Fin (ch.len + 1) → Ω := fun i => Fin.reverseInduction (motive := fun _ => Ω) βM
    (fun j b => backwardMonomial (ch.st j.castSucc) (ch.rc j) b) i
  have hβL : β (Fin.last ch.len) = βM := by simp only [β]; exact Fin.reverseInduction_last (motive := fun _ => Ω)
  have hβS : ∀ j : Fin ch.len, β j.castSucc = backwardMonomial (ch.st j.castSucc) (ch.rc j) (β j.succ) :=
    fun j => by simp only [β]; exact Fin.reverseInduction_castSucc (motive := fun _ => Ω) j
  have hβm : ∀ i, IsMonomialInCompletion w d0.R.toSubring (fun k => ((d0.x k : d0.R) : Ω)) (β i) := by
    intro i
    induction i using Fin.reverseInduction with
    | last => rw [hβL]; exact hM3L.1
    | cast j hj =>
      rw [hβS j]
      exact (hPM Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF _ _ (ch.rc j) (ch.rel j) κ₀ N τ d0 (β j.succ) 0
        (hM1all _) (hM1all _) hj).1
  let P1 : Set (Ω × Ω) := ⋃ j : Fin ch.len,
    namedStepPairs p w (ch.st j.castSucc) (ch.rc j) (β j.castSucc) (β j.succ) 0
  let P2 : Set (Ω × Ω) := ⋃ j : Fin ch.len,
    if h : (ch.rc j).kind = 3 ∧ j.val + 1 < ch.len then
      adjoinRootRecordPairs p w (ch.st (⟨j.val + 1, h.2⟩ : Fin ch.len).castSucc) (ch.rc ⟨j.val + 1, h.2⟩)
        (β (⟨j.val + 1, h.2⟩ : Fin ch.len).succ) (ch.rc j).f (ch.rc j).a (p ^ (ch.rc j).j)
    else ∅
  let P3 : Set (Ω × Ω) := (⋃ i : Fin (ch.len + 1), chartPairs p w (ch.st i)) ∪ {(βM, 1)}
  have hfin : (P1 ∪ P2 ∪ P3).Finite := by
    refine ((Set.finite_iUnion fun j => (hPF Ω w κ₀ K₀ (n + 1) r₀ d₀ ψ _ _ _ _ _).subset (monomialStepPairs_subset_stepPairs p w _ _ _ _ _)).union
      (Set.finite_iUnion fun j => ?_)).union ((Set.finite_iUnion fun i => chartPairs_finite _).union (Set.finite_singleton _))
    try dsimp only
    split
    · exact hAdjoinRootPairsFinite Ω w κ₀ K₀ (n + 1) r₀ d₀ ψ _ _ _ _ _ _
    · exact Set.finite_empty
  have hmono : ∀ pr ∈ hfin.toFinset,
      (pr.1 = 0 ∨ IsMonomialInCompletion w d0.R.toSubring (fun k => ((d0.x k : d0.R) : Ω)) pr.1) ∧
      (pr.2 = 0 ∨ IsMonomialInCompletion w d0.R.toSubring (fun k => ((d0.x k : d0.R) : Ω)) pr.2) := by
    intro pr hpr
    rw [Set.Finite.mem_toFinset] at hpr
    rcases hpr with (h1 | h2) | h3
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h1
      have hpm := hPM Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF _ _ (ch.rc j) (ch.rel j) κ₀ N τ d0 (β j.succ) 0
        (hM1all _) (hM1all _) (hβm _)
      rw [hβS j] at hj
      exact hpm.2 pr hj
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h2
      try dsimp only at hj
      split at hj
      · rename_i h
        obtain ⟨hk, hlt⟩ := h
        obtain ⟨h', hk', hjj, haa⟩ := hOk j hk
        have hR1 := isAdjoinRootStep_of_stepRel_of_kind_eq_three (ch.rel j) hk
        have hR2 := isRamifiedStepFull_or_isExchangeStepFull_of_stepRel (ch.rel ⟨j.val + 1, h'⟩) hk'
        exact hAdjoinRootPairsMonomial Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF (ch.st j.castSucc) (ch.st (⟨j.val + 1, hlt⟩ : Fin ch.len).castSucc)
          (ch.st (⟨j.val + 1, hlt⟩ : Fin ch.len).succ) (ch.rc j) (ch.rc ⟨j.val + 1, hlt⟩) hR1 hR2 hjj haa κ₀ N τ d0
          (β (⟨j.val + 1, hlt⟩ : Fin ch.len).succ) (hM1all _) (hM1all _) (hβm _) pr hj
      · exact absurd hj (by simp)
    · rcases h3 with h3 | h3
      swap
      · rw [Set.mem_singleton_iff] at h3
        subst h3
        exact ⟨Or.inr hM3L.1, Or.inr (hatMonomial_one d0)⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h3
      rcases hi with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨Or.inr ((hM1all i).2 k), Or.inr (hatMonomial_one d0)⟩
      · refine ⟨Or.inr ?_, Or.inr (hatMonomial_one d0)⟩
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have hs := hM1 Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE _ _ (ch.rc j) (ch.rel j)
          have hy : IsMonomialInChart p w (ch.rc j).Sp (((ch.st j.castSucc).ch.y k : (ch.st j.castSucc).ch.S) : Ω) :=
            ⟨_, rfl, (refines_of_stepRel (ch.rel j)).2 k⟩
          exact hMT Ω w _ _ _ _ (hM1all j.succ).1 (hM1all j.succ).2 _ (hs.2.2.2 _ hy)
        · exact hYL k
  obtain ⟨d, hinc, hx0d, hNP, hSp, hRk, hDD⟩ := hPN Ω w hc κ₀ K hEK hFF N τ d0 hfin.toFinset hmono hSp0 hRk0 hCl hIP
  have tr : ∀ g, IsMonomialInCompletion w d0.R.toSubring (fun k => ((d0.x k : d0.R) : Ω)) g →
      IsMonomialInCompletion w d.R.toSubring (fun k => ((d.x k : d.R) : Ω)) g := fun g hg => hMT Ω w _ _ _ _ hinc hx0d g hg
  have npok : ∀ S : Set (Ω × Ω), S ⊆ P1 ∪ P2 ∪ P3 → QuotientsOfPairsIntegral d S := fun S hS pr hpr =>
    hNP pr (by rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact hS hpr)
  have hM1d : ∀ i, RefinesStateBoundary d (ch.st i).toUniformizationState := fun i =>
    ⟨fun f hf => hinc ((hM1all i).1 hf), fun k => tr _ ((hM1all i).2 k)⟩
  have hP1 : ∀ j : Fin ch.len, ∀ βb : Ω,
      namedStepPairs p w (ch.st j.castSucc) (ch.rc j) (β j.castSucc) (β j.succ) βb ⊆ P1 ∪ P2 ∪ P3 :=
    fun j βb pr hpr => Or.inl (Or.inl (Set.mem_iUnion.2 ⟨j, hpr⟩))
  have hQ : ∀ i, IsMonomialFactorOfU d (ch.st i).toUniformizationState (β i) ∧ QuotientsOfPairsIntegral d {(β i, 1)} := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      rw [hβL]
      exact ⟨⟨tr _ hM3L.1, hM3L.2.1, hinc hM3L.2.2⟩,
        npok _ (fun pr hpr => Or.inr (Or.inr (by rw [Set.mem_singleton_iff] at hpr ⊢; exact hpr)))⟩
    | cast j hj =>
      have hn := npok _ (hP1 j 0)
      have hb := tr _ (hβm j.castSucc)
      rw [hβS j] at hn hb ⊢
      have hn' := hM4 Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF _ _ (ch.rc j) (ch.rel j) κ₀ N τ d (β j.succ) 0
        (hM1d _) (hM1d _) hj.1 hj.2 hn
      refine ⟨hM3 Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE _ _ (ch.rc j) (ch.rel j) κ₀ N τ d (β j.succ) 0 (hM1d _) (hM1d _) hj.1
        hb hn', fun pr hpr => hn' pr ?_⟩
      rw [Set.mem_singleton_iff] at hpr
      subst hpr
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hM3d : ∀ i, IsMonomialFactorOfU d (ch.st i).toUniformizationState (β i) := fun i => (hQ i).1
  have hfull : ∀ j : Fin ch.len, ∀ βb : Ω,
      QuotientsOfPairsIntegral d (stepPairsFull p w (ch.st j.castSucc) (ch.rc j) (β j.castSucc) (β j.succ) βb) := by
    intro j βb
    have hn := npok _ (hP1 j βb)
    rw [hβS j] at hn ⊢
    exact hM4 Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF _ _ (ch.rc j) (ch.rel j) κ₀ N τ d (β j.succ) βb
      (hM1d _) (hM1d _) (hM3d j.succ) (hQ j.succ).2 hn
  have hRBj : ∀ j : Fin ch.len, (ch.rc j).kind = 3 → ∃ βb : Ω, βb ≠ 0 ∧
      ((ch.st j.castSucc).U ^ p ^ (ch.rc j).j - (ch.rc j).a) / βb ∈ adicCompletion w d.R.toSubring ∧
      ∀ jj, 2 ≤ jj → βb ^ (jj - 1) * (hasseDeriv jj (ch.rc j).f).eval (ch.rc j).a /
        (derivative (ch.rc j).f).eval (ch.rc j).a / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
    intro j hk
    obtain ⟨h', hk', hjj, haa⟩ := hOk j hk
    have hR1 := isAdjoinRootStep_of_stepRel_of_kind_eq_three (ch.rel j) hk
    have hR2 := isRamifiedStepFull_or_isExchangeStepFull_of_stepRel (ch.rel ⟨j.val + 1, h'⟩) hk'
    refine hRB Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF (ch.st j.castSucc) (ch.st (⟨j.val + 1, h'⟩ : Fin ch.len).castSucc)
      (ch.st (⟨j.val + 1, h'⟩ : Fin ch.len).succ) (ch.rc j) (ch.rc ⟨j.val + 1, h'⟩) hR1 hR2 hjj haa κ₀ N τ d
      (β (⟨j.val + 1, h'⟩ : Fin ch.len).castSucc) (β (⟨j.val + 1, h'⟩ : Fin ch.len).succ) (hM1d _) (hM1d _)
      (hM3d _) (hM3d _) (hfull _ 0) (npok _ ?_) (npok _ ?_) ?_
    · intro pr hpr
      refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, ?_⟩))
      rw [dif_pos ⟨hk, h'⟩]
      exact hpr
    · intro pr hpr
      exact Or.inr (Or.inl (Set.mem_iUnion.2 ⟨_, hpr⟩))
    · exact fun pr hpr => hfull ⟨j.val + 1, h'⟩ 0 pr (by
        rw [Set.mem_singleton_iff] at hpr
        subst hpr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  let βb : Fin ch.len → Ω := fun j => if hk : (ch.rc j).kind = 3 then Classical.choose (hRBj j hk) else 0
  refine ⟨d, β, βb, fun a ha => hinc ((hM1all 0).1 (hA0 ha)), hSp, hRk, tr _ hψ0, hM1d, hM3d, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hk
    have hb : βb i = Classical.choose (hRBj i hk) := dif_pos hk
    rw [hb]
    exact Classical.choose_spec (hRBj i hk)
  · intro i
    exact hfull i _
  · intro hInD f hf
    exact hDD _ (hD0 _ d hinc hx0d hInD) f hf
  · intro g hg
    exact tr _ (hMonoAll 0 g hg)
  · intro i
    exact npok _ (fun pr hpr => Or.inr (Or.inl (Set.mem_iUnion.2 ⟨i, hpr⟩)))

end

theorem existsRegularChartInClosure_of_chainFinish (hI : ExistsInitialState.{u} p) (hC : ExistsAdmissibleChainToZeroPotential.{u} p) (hV : BoundaryPSpanningStableUnderStep.{u} p) (hF : ChainFinishOfEssFiniteType.{u} p)
    (h0 : ChartedInitialStateInClosure.{u} p) (hD : ChartedClosureStableUnderStep.{u} p)
    (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (hc : ThickLocalUniformization.IsCompleteValuation w) :
    ExistsRegularChartInClosureWithMultiplier p Ω w := by
  intro κ l T n hκ hl hn hT hth hrs hE A₀ hA₀ ψ hψ hψ0
  have hEK : Algebra.EssFiniteType κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) := (adjoinModelFiniteIntegral Ω w κ l T hl hT).1.1
  have hψΩ : (ψ : Ω) ≠ 0 := fun h => hψ0 (Subtype.ext h)
  have hi := hI Ω w hc κ l T n hκ hl hn hT hth hrs hE A₀ hA₀ ψ hψ hψ0
  refine hi.elim fun σ₀ hi => hi.elim fun N hi => hi.elim fun τ hτ => ?_
  have hch := hC Ω w hc κ _ n _ _ (ψ : Ω) hψΩ hE ⟨(l ⊔ κ⟮T⟯ : IntermediateField κ Ω).toSubfield, rfl⟩ σ₀
  refine hch.elim fun ch hch => ?_
  have hinvP : ∀ i, IsBoundaryPSpanning p w (ch.st i) (fun i => (τ i : Ω)) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hch.1]; exact hτ.2.2.1
    | succ i ih => exact hV Ω w hc κ _ n _ _ (ψ : Ω) hψΩ hE _ _ (ch.rc i) N _ (ch.rel i) ih
  have hinv : ∀ i, IsPBasisAwayFromBoundary p w (ch.st i) (fun i => (τ i : Ω)) := fun i => isPBasisAwayFromBoundary_of_isBoundaryPSpanning (hinvP i)
  have hA0 : ∀ g ∈ A₀, ((g : Ω)) ∈ (A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val : Subalgebra κ Ω) :=
    fun g hg => Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩
  have hsub : ((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val : Subalgebra κ Ω) : Set Ω) ⊆ adicCompletion w (ch.st 0).centerSubring := by
    rw [hch.1]; exact hτ.2.2.2.2.2.1
  have hf := hF Ω w hc κ _ n _ _ (ψ : Ω) hψΩ hE (l ⊔ κ⟮T⟯) rfl hEK hκ
    (A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val).toSubring N (fun i => (τ i : Ω)) ch (hA0 ψ hψ)
    (fun i => hA0 _ (hτ.1 i)) hsub hch.2.1 hch.2.2 hinvP
  refine hf.elim fun d hf => hf.elim fun β hf => hf.elim fun βb hf => ?_
  have hdesc : ∀ i, StateLiesIn (monomialFractionClosure w ((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val).toSubring : Set Ω) d.R.toSubring
      (fun i => ((d.x i : d.R) : Ω))) (ch.st i).toUniformizationState := by
    intro i
    have hz : StateLiesIn (monomialFractionClosure w ((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val).toSubring : Set Ω) d.R.toSubring
        (fun i => ((d.x i : d.R) : Ω))) (ch.st 0).toUniformizationState := by
      have hm := hf.2.2.2.2.1 0
      have hD0 : BaseLeMonomialFractionRing p w (((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val).toSubring : Subring Ω) : Set Ω)
          (ch.st 0).ch := by rw [hch.1]; exact hτ.2.2.2.1
      have hU0 : (ch.st 0).U ∈ (A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val).toSubring := by
        rw [hch.1]; exact hτ.2.2.2.2.1
      exact h0 Ω w hc κ _ n _ _ (ψ : Ω) hψΩ hE (ch.st 0) κ N _ d _ hf.1 hD0 hU0 hm
    have hs : ∀ j : Fin ch.len, StateLiesIn (monomialFractionClosure w ((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val).toSubring : Set Ω)
        d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) (ch.st j.castSucc).toUniformizationState →
        StateLiesIn (monomialFractionClosure w ((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val).toSubring : Set Ω) d.R.toSubring
          (fun i => ((d.x i : d.R) : Ω))) (ch.st j.succ).toUniformizationState := fun j ih =>
      hD Ω w hc κ _ n _ _ (ψ : Ω) hψΩ hE _ _ (ch.rc j) (ch.rel j) κ N _ d _ (β j.castSucc) (β j.succ) (βb j) hf.1
        (hf.2.2.2.2.1 _) (hf.2.2.2.2.1 _) (hf.2.2.2.2.2.1 _) (hf.2.2.2.2.2.1 _) (hf.2.2.2.2.2.2.1 j)
        (hf.2.2.2.2.2.2.2.1 j) ih
    exact Fin.induction hz hs i
  refine hτ.2.2.2.2.2.2.elim fun b₀ hb₀ => ?_
  have hb : IsMonomialInChart p w (ch.st 0).ch (b₀ : Ω) := by rw [hch.1]; exact hb₀.2
  exact ⟨N, τ, d, hτ.1, hτ.2.1, fun g hg => hf.1 (hA0 g hg), hf.2.1, hf.2.2.1,
    hf.2.2.2.2.2.2.2.2.1 (hdesc _), hf.2.2.2.1, b₀, hb₀.1, hf.2.2.2.2.2.2.2.2.2.1 _ hb⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
variable {p : ℕ} [Fact p.Prime]

theorem existsRegularChartInClosure_of_existsRamifiedStep (hRamifiedStepFullOverField : ExistsRamifiedStepFullOverField.{u} p) (hReexpansionIndexEq : DominantIndex.ReexpansionIndexEqDominantIndex.{u} p) (hAdjoinChartConclusion : ConclusionOfToricCase.{u} p) :
    ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsRegularChartInClosureWithMultiplier p Ω w := by
  have h32 : ExistsRecentreOrAdjoinStepFullOverField.{u} p := existsRecentreOrAdjoinStepFullOverField p
  have h34 : ExistsExchangeStepFullOverField.{u} p := existsExchangeStepFullOverField_of_listRecord (twistedCaseListRecordExists_of_existsDominantCoeffInCompletion (p := p) (existsDominantCoeffInCompletion p))
    (ExchangeNextChart.twistedCaseSuccessorOfList_of_existsChartOverAlgebra (p := p) (AbsoluteCoordinatePBasis.fieldConditions_and_taylor_hold p) (existsChartOverAlgebraWithMonomials p)
      (ExchangeFieldConditions.expansionInNextCoord_of_reexpansionPotentialMulPowLe (p := p) (DominantIndex.reexpansionPotentialMulPowLe_of_reexpansionIndexEq hReexpansionIndexEq)))
  have hF : ChainFinishOfEssFiniteType.{u} p := chainFinishOfEssFiniteType_of_monomialPairsClosure (existsBoundaryPSpanningChart_of_unitSeries (p := p) (polyChartInputUnitSeriesOrChartOfAdjoin_of_conclusionOfToricCase (p := p) hAdjoinChartConclusion))
    monomialPairsOrderedPreservingClosure
    (monomials_transfer_along_step p) monomialTransfersOfHatSubset (backwardMonomialOkOfNamedPairs p) (existsAdjoinRootRecordMonomial p) (boundaryCoordIsMonomial p) (namedStepPairs_monomial (p := p))
    (stepPairsOk_of_namedPairs_of_backwardPairOk (p := p)) (adjoinRootRecordPairsMonomial p) (stepPairsFinite p) (adjoinRootRecordPairsFinite p)
  intro Ω _ _ _ w hc
  exact existsRegularChartInClosure_of_chainFinish (existsInitialState p)
    (admissibleChainToZeroPotential_of_steps h32 (existsPrepared_of_discsStable p) hRamifiedStepFullOverField h34 (potentialAndDegree_finite p))
    (boundaryPSpanningStableUnderStep_of_stepKinds (boundaryPSpanningStableUnderStepKind_isRecentreStepFull p) (boundaryPSpanningStableUnderStepKind_isAdjoinRootStep p) (boundaryPSpanningStableUnderStepKind_isRamifiedStepFull p) (boundaryPSpanningStableUnderStepKind_isExchangeStepFull p))
    hF (chartedInitialStateInClosure p)
    (chartedClosureStableUnderStep_of_stepKinds chartedClosureStableUnderStepKind_isRecentreStepFull chartedClosureStableUnderStepKind_isAdjoinRootStep chartedClosureStableUnderStepKind_isRamifiedStepFull chartedClosureStableUnderStepKind_isExchangeStepFull) Ω w hc

theorem existsRegularChartInClosure_of_reductionOrderOfLink (hMonomialLinkedRecord : MonomialCaseLinkedListRecordExists.{u} p) (hNf : ReexpansionReductionOrderOfLink.{u} p false) (hNt : ReexpansionReductionOrderOfLink.{u} p true)
    (hOC : ReductionOrderRootCountBound.{u} p) (hReexpansionIndexEq : DominantIndex.ReexpansionIndexEqDominantIndex.{u} p) (hAdjoinChartConclusion : ConclusionOfToricCase.{u} p) :
    ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsRegularChartInClosureWithMultiplier p Ω w :=
  existsRegularChartInClosure_of_existsRamifiedStep (existsRamifiedStepFullOverField_of_reexpansionPotentialMulLe hMonomialLinkedRecord (FoldedFieldConditions.fieldProperties (p := p)) (existsChartOverAlgebraWithMonomials p) (NextFieldConditions.twistInjective p)
    (reexpansionPotentialMulLe_of_rootCountLePotential (RootCount.rootCountLePotential_of_nonarchimedeanRouche NonarchimedeanRouche.nonarchimedeanRouche) hNf hNt hOC)) hReexpansionIndexEq hAdjoinChartConclusion

theorem existsRegularChartInClosure_of_rootCountBound_of_indexEq (hMonomialLinkedRecord : MonomialCaseLinkedListRecordExists.{u} p) (hNt : ReexpansionReductionOrderOfLink.{u} p true)
    (hOC : ReductionOrderRootCountBound.{u} p) (hReexpansionIndexEq : DominantIndex.ReexpansionIndexEqDominantIndex.{u} p) (hAdjoinChartConclusion : ConclusionOfToricCase.{u} p) :
    ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsRegularChartInClosureWithMultiplier p Ω w :=
  existsRegularChartInClosure_of_reductionOrderOfLink hMonomialLinkedRecord (ValuationSums.reexpansionReductionOrderOfLink_false (p := p)) hNt hOC hReexpansionIndexEq hAdjoinChartConclusion

theorem existsRegularChartInClosure_of_rootCountBound_of_toricCase (hMonomialLinkedRecord : MonomialCaseLinkedListRecordExists.{u} p) (hNt : ReexpansionReductionOrderOfLink.{u} p true)
    (hOC : ReductionOrderRootCountBound.{u} p) (hAdjoinChartConclusion : ConclusionOfToricCase.{u} p) :
    ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsRegularChartInClosureWithMultiplier p Ω w :=
  existsRegularChartInClosure_of_rootCountBound_of_indexEq hMonomialLinkedRecord hNt hOC (RootOfUnityAverage.reexpansionIndexEqDominantIndex (p := p)) hAdjoinChartConclusion

theorem existsRegularChartInClosure_of_reductionOrder_of_toricCase (hMonomialLinkedRecord : MonomialCaseLinkedListRecordExists.{u} p) (hNt : ReexpansionReductionOrderOfLink.{u} p true) (hAdjoinChartConclusion : ConclusionOfToricCase.{u} p) :
    ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsRegularChartInClosureWithMultiplier p Ω w :=
  existsRegularChartInClosure_of_rootCountBound_of_toricCase hMonomialLinkedRecord hNt (ReductionOrder.reductionOrderRootCountBound p) hAdjoinChartConclusion

theorem existsRegularChartInClosure_of_linkedList_of_reductionOrder (hMonomialLinkedRecord : MonomialCaseLinkedListRecordExists.{u} p) (hNt : ReexpansionReductionOrderOfLink.{u} p true) :
    ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsRegularChartInClosureWithMultiplier p Ω w :=
  existsRegularChartInClosure_of_reductionOrder_of_toricCase hMonomialLinkedRecord hNt (toric_case_conclusion p)

theorem existsRegularChartInClosure_of_linkedListRecordExists (hMonomialLinkedRecord : MonomialCaseLinkedListRecordExists.{u} p) :
    ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsRegularChartInClosureWithMultiplier p Ω w :=
  existsRegularChartInClosure_of_linkedList_of_reductionOrder hMonomialLinkedRecord (FoldReexpansionIndex.reexpansionReductionOrderOfLink_true (p := p))

theorem existsRegularChartInClosureWithMultiplier :
    ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsRegularChartInClosureWithMultiplier p Ω w :=
  existsRegularChartInClosure_of_linkedListRecordExists (exists_monomialCaseLinkedListRecord p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
