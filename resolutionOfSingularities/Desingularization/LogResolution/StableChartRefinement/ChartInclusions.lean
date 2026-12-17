import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
import Desingularization.HenselianFunctions.TranslationDisc
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormValuationBounds
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.StableChartRefinement.HenselianIdentityPrinciple
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.HenselianFunctions.TranslationDynamics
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
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem firstChart_subset_secondChart (X : ChartTower p K a FF ℓA) : (X.C₁.R : Set Ω) ⊆ X.C₂.R := fun _ h => (X.h₂ true).le.1.1 h

theorem secondChart_subset_thirdChart (X : ChartTower p K a FF ℓA) : (X.C₂.R : Set Ω) ⊆ X.C₃.R := fun _ h => (X.h₃ true).le.1.1 h

theorem centerSubalgebraAdjoin_firstChart_le_secondChart (X : ChartTower p K a FF ℓA) : centerSubalgebraSupAdjoin X.C₁ a ≤ centerSubalgebraSupAdjoin X.C₂ a :=
  centerSubalgebra_mono (sup_le_sup_right (fun _ h => firstChart_subset_secondChart X h) _)

theorem secondChart_le_centerSubalgebraAdjoin (X : ChartTower p K a FF ℓA) : X.C₂.R ≤ centerSubalgebraSupAdjoin X.C₂ a := le_sup_left.trans (le_centerSubalgebra _)

theorem firstChart_le_centerSubalgebraAdjoin (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ centerSubalgebraSupAdjoin X.C₁ a := le_sup_left.trans (le_centerSubalgebra _)

theorem centerRing_le_centerSubalgebraAdjoin (Z : GaussExtension Y) : Z.R₁.R ≤ centerSubalgebraSupAdjoin Z.R₁ a := le_sup_left.trans (le_centerSubalgebra _)

theorem coe_mem_centerRing {C : ValuationChart (normValuation Ω) K} (b : centerSubring C) : ((b : K) : Ω) ∈ C.R := b.2

theorem mem_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : f ∈ L := by
  obtain ⟨_, B, hB, hR⟩ := C.aff
  have : f ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := this
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem exists_centerSubring_coe_eq {C : ValuationChart (normValuation Ω) K} {f : Ω} (hf : f ∈ C.R) : ∃ b : centerSubring C, ((b : K) : Ω) = f :=
  ⟨⟨⟨f, mem_of_mem_centerRing C hf⟩, hf⟩, rfl⟩

def inclusionFirstToSecond (b : centerSubring X.C₁) : centerSubring X.C₂ := ⟨(b : K), firstChart_subset_secondChart X (coe_mem_centerRing b)⟩

theorem normValuation_algebraMap_eq_one_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc =>
  NNReal.eq (hB.triv c hc)

theorem mem_adjoinTuple_of_mem (Z : GaussExtension Y) {f : Ω} (hf : f ∈ K) : f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hf)

theorem exists_extendedPoint_eq_embedding (Z : GaussExtension Y) (b : K) :
    ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = b ∧ Z.Qb f = Y.Q (inclusion le_sup_left b) :=
  ⟨⟨b, mem_adjoinTuple_of_mem Z b.2⟩, rfl, Z.Qb_Q _ _ (by simp)⟩

theorem embedding_mem_centerRing_of_mem_thirdChart (Z : GaussExtension Y) (b : K) (hb : (b : Ω) ∈ X.C₃.R) : Y.Q (inclusion le_sup_left b) ∈ Z.R₁.R := by
  obtain ⟨f, hf, hq⟩ := exists_extendedPoint_eq_embedding Z b
  rw [← hq]
  exact (Z.above f (by rw [hf]; exact hb)).1

theorem embedding_secondChart_mem_centerRing (Z : GaussExtension Y) (b : centerSubring X.C₂) : Y.Q (inclusion le_sup_left (b : K)) ∈ Z.R₁.R :=
  embedding_mem_centerRing_of_mem_thirdChart Z _ (secondChart_subset_thirdChart X (coe_mem_centerRing b))

theorem variables_zero (Z : GaussExtension Y) : allGaussVars Z 0 = Y.u := rfl

theorem variables_succ (Z : GaussExtension Y) (j : Fin Z.m) : allGaussVars Z j.succ = Z.b j := rfl

theorem variables_mem_centerRing (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : allGaussVars Z i ∈ Z.R₁.R := by
  have hden := Z.den.1
  have hmem : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ insert Y.u (Set.range Z.b) → Z.Qb f ∈ Z.R₁.R :=
    fun f hf => hden ⟨f, Algebra.subset_adjoin hf |> (le_sup_right : Algebra.adjoin k _ ≤ Z.A₁ ⊔ _), rfl⟩
  have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ _)
    (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := hmem ⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ _) hu⟩ (Set.mem_insert _ _)
    rwa [Z.Qb_Q ⟨Y.u, hu⟩ _ rfl, Y.Q_u _ rfl] at h
  · have hb : Z.b j ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (le_sup_right : adjoin k (Set.range Z.b) ≤ _)
      (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
    have h := hmem ⟨Z.b j, hb⟩ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    rwa [Z.Qb_b j _ rfl] at h

theorem exists_variables_eq_of_mem (Z : GaussExtension Y) {y : Ω} (h : y ∈ insert Y.u (Set.range Z.b)) : ∃ i, allGaussVars Z i = y := by
  rcases h with rfl | ⟨j, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨j.succ, rfl⟩

theorem variables_mem_insert_range (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : allGaussVars Z i ∈ insert Y.u (Set.range Z.b) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨j, rfl⟩

theorem isInUnitBallOf_val_self (Z : GaussExtension Y) : IsInUnitBallOf Z.R₁.x (centerSubalgebraSupAdjoin Z.R₁ a).val (centerSubalgebraSupAdjoin Z.R₁ a).val := by
  refine ⟨⟨0, one_pos, fun f => by simp⟩, fun i f hf => ?_⟩
  simp only [sub_self, norm_zero, Subalgebra.coe_val, hf, norm_pos_iff]
  exact Z.R₁.valIndep.1 i

theorem isInUnitBall_of_isInUnitBallOf (Z : GaussExtension Y) (ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (h : IsInUnitBallOf Z.R₁.x (centerSubalgebraSupAdjoin Z.R₁ a).val ρ) :
    IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x (ρ.comp (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z))) := by
  obtain ⟨θ, hθ, h1⟩ := h.1
  refine ⟨⟨θ.toNNReal, Real.toNNReal_lt_one.2 hθ, fun f => ?_⟩, fun i f hf => ?_⟩
  · have := h1 (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) f)
    rw [Subalgebra.coe_val, Subalgebra.coe_inclusion] at this
    rw [AlgHom.comp_apply, ← NNReal.coe_le_coe]
    exact this.trans (Real.le_coe_toNNReal θ)
  · have := h.2 i (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) f) ((Subalgebra.coe_inclusion _ f).trans hf)
    rw [Subalgebra.coe_val, Subalgebra.coe_inclusion, hf] at this
    rw [AlgHom.comp_apply, ← NNReal.coe_lt_coe, hf]
    exact this

theorem isInUnitBall_centerRing_comp_inclusion_of_le {L : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω) (h : R₀.R ≤ S)
    (πS : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S R₀.x πS) : IsInUnitBall (normValuation Ω) R₀.R R₀.x (πS.comp (Subalgebra.inclusion h)) := by
  obtain ⟨θ, hθ, h1⟩ := hπ.1
  refine ⟨⟨θ, hθ, fun f => ?_⟩, fun i f hf => ?_⟩
  · have := h1 (Subalgebra.inclusion h f)
    rwa [Subalgebra.coe_inclusion] at this
  · have := hπ.2 i (Subalgebra.inclusion h f) ((Subalgebra.coe_inclusion _ f).trans hf)
    rwa [Subalgebra.coe_inclusion] at this

theorem isConjugateOfIdentity_identityPoint (Z : GaussExtension Y) : IsConjugateOfIdentity Z (identityPoint Z) :=
  ⟨AlgEquiv.refl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
