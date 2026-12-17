import Desingularization.LogResolution.LiftedPoints.NormZpowEstimates
import Desingularization.LogResolution.HahnFieldEmbeddings.LiftedPointCenterRing
import Desingularization.LogResolution.HahnFieldEmbeddings.ExtendedPointGaussVariable
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.AdjoinVariables
import Desingularization.HenselianFunctions.TranslationDynamics
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.MonomialElements
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.StableChartRefinement.ExtendedSeriesHom
import Desingularization.LogResolution.StableChartRefinement.InvariantHenselization
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ValuationClosure
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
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
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
import Desingularization.LogResolution.StableChartRefinement.EvaluationOnAdjoin
import Desingularization.LogResolution.StableChartRefinement.UnitBallPowerSeries
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
import Desingularization.LogResolution.StableChartRefinement.SecondChartRingHom
import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
import Desingularization.LogResolution.StableChartRefinement.GaussExtension
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.ThickLocalUniformization.CoordinateSystemDefs
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.HahnFieldEmbeddings.MapAdjoinPoint
import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleAlgHomExtension
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTuple
import Desingularization.LogResolution.StableChartRefinement.MovedGround
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
import Desingularization.LogResolution.StableChartRefinement.FlowFamilyConstruction
import Desingularization.LogResolution.StableChartRefinement.EqualizerSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.LogResolution.AdjoinedVariables.GaussTupleNorms
import Desingularization.LogResolution.HahnFieldEmbeddings.MonomialBasisChange
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ShiftedDynamicsSurjectivity
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne Desingularization.LogResolution.AdditiveWords.NormOneApply

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
open Desingularization.LogResolution.AdditiveWords.PulledPointFunction

variable {A : Subalgebra k Ω}

theorem variables_zero (Z : GaussExtension Y) : allGaussVars Z 0 = Y.u := rfl

theorem variables_succ (Z : GaussExtension Y) (i : Fin Z.m) : allGaussVars Z i.succ = Z.b i := by simp [ChartDynamics.allGaussVars]

theorem map_letterVarValue_eq_mul (Z : GaussExtension Y) (hA : Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.ContainsChartGenerators Y A) (hvA : ∀ i, allGaussVars Z i ∈ A)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (s : Fin X.e → Ω) (ψ : A →ₐ[k] Ω)
    (hψR : ∀ (f : A) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ f = π f₁)
    (hψc : ∀ i (f : A), (f : Ω) = Y.c i → ψ f = s i * ψ ⟨allGaussVars Z 0, hvA 0⟩) (i : Fin X.e) :
    (ψ : A →+* Ω) (Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.letterVarValue hA i) = π ⟨secondChartRingHom Y X.ν₂, secondChartRingHom_mem_centerSubalgebraAdjoin Z X.ν₂⟩ * s i := by
  have hu : Y.u ≠ 0 := LocalHenselizationCharts.gaussVariable_ne_zero Y
  have hm : (secondChartRingHom Y X.ν₂ / Y.u) * allGaussVars Z 0 = secondChartRingHom Y X.ν₂ := by rw [variables_zero]; exact div_mul_cancel₀ _ hu
  have e1 : Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.letterVarValue hA i = (⟨secondChartRingHom Y X.ν₂ / Y.u, hA.nu⟩ : A) * ⟨Y.c i, hA.c i⟩ := Subtype.ext rfl
  have e2 : ψ ⟨Y.c i, hA.c i⟩ = s i * ψ ⟨allGaussVars Z 0, hvA 0⟩ := hψc i _ rfl
  have e3 : ψ ((⟨secondChartRingHom Y X.ν₂ / Y.u, hA.nu⟩ : A) * ⟨allGaussVars Z 0, hvA 0⟩) = π ⟨secondChartRingHom Y X.ν₂, secondChartRingHom_mem_centerSubalgebraAdjoin Z X.ν₂⟩ := by
    refine hψR _ _ ?_ ?_
    · exact hm
    · show (secondChartRingHom Y X.ν₂ / Y.u) * allGaussVars Z 0 ∈ Z.R₁.R
      rw [hm]; exact secondChartRingHom_mem_chart Z _
  show ψ (Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.letterVarValue hA i) = _
  rw [e1, map_mul, e2, ← e3, map_mul]
  ring

theorem apply_eq_letterMove_of_isPresentedValueAt [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g) (hA : Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.ContainsChartGenerators Y A) (_hvR : ∀ i, allGaussVars Z i ∈ Z.R₁.R) (hvA : ∀ i, allGaussVars Z i ∈ A)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) (Q₀ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hU : Z.LiesUnder π Q₀)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (ψ : A →ₐ[k] Ω)
    (hψR : ∀ (f : A) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ f = π f₁)
    (hψc : ∀ i (f : A), (f : Ω) = Y.c i → ψ f = s i * ψ ⟨allGaussVars Z 0, hvA 0⟩)
    (Hs : Set Ω) (Γ : Algebra.adjoin k Hs →ₐ[k] Ω) (hΓ : IsPresentedValueAt Y.pushedGround A ψ Hs g.symm Γ) :
    ∀ (y : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hy : Z.Qb y ∈ Algebra.adjoin k Hs) (y₀ : centerSubalgebraSupAdjoin X.C₁ a),
      (y : Ω) ∈ X.C₁.R → (y : Ω) = y₀ → Γ ⟨_, hy⟩ = X.mΘ false s Q₀ y₀ := by
  intro y hy y₀ hyC hyy₀
  have hK : (y : Ω) ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hyC
  obtain ⟨b, hbv⟩ : ∃ b : centerSubring X.C₁, ((b : K) : Ω) = y := ⟨⟨⟨y, hK⟩, hyC⟩, rfl⟩
  have hyb : ∀ h, (⟨((b : K) : Ω), h⟩ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) = y := fun _ => Subtype.ext hbv
  have e1 : Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.pulledPointFunction hA b (A.val : A →+* Ω) = g.symm ((⟨_, hy⟩ : Algebra.adjoin k Hs) : Ω) := by
    rw [pulledPointFunction_apply_val_eq_symm Z g hg hA b, hyb]
  have hχr : ∀ r : centerSubring X.C₂, (ψ : A →+* Ω) (Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.centerRingHom hA r) = π ⟨secondChartRingHom Y r, secondChartRingHom_mem_centerSubalgebraAdjoin Z r⟩ :=
    fun r => hψR (Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.centerRingHom hA r) ⟨secondChartRingHom Y r, secondChartRingHom_mem_centerSubalgebraAdjoin Z r⟩ rfl (secondChartRingHom_mem_chart Z r)
  have h2 := (hΓ ⟨_, hy⟩).2 (Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.pulledPointFunction hA b) ⟨_, pulledPointFunction_isPresentedFunctionWithResidue Z hA b⟩ e1
  rw [← h2, Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.pulledPointFunction_apply_eq_letterMove hB Z hGaussAdjoin hGQ hA π hπ Q₀ hU s hs (ψ : A →+* Ω) hχr
    (map_letterVarValue_eq_mul Z hA hvA π s ψ hψR hψc) b]
  congr 1
  exact Subtype.ext (hbv.trans hyy₀)

theorem shiftedParameter_mul_gaussVariable (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (i : Fin X.e) :
    shiftedParameter Z j c i * Y.u = Y.s' i - constantsAtRatio Z j c i := by
  have hu : Y.u ≠ 0 := LocalHenselizationCharts.gaussVariable_ne_zero Y
  show (Y.s' i / Y.u - Polynomial.aeval (allGaussVars Z j.succ / allGaussVars Z 0) (c i) / allGaussVars Z 0) * Y.u = _
  rw [variables_zero, variables_succ, sub_mul, div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu]
  rfl

theorem extendedPoint_eq_variables_of_coe_eq (Z : GaussExtension Y) (i : Fin (Z.m + 1)) (y : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hi : (y : Ω) = allGaussVars Z i) :
    Z.Qb y = allGaussVars Z i := by
  rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩
  · rw [h] at hi ⊢
    have : y = ⟨Y.u, LocalHenselizationCharts.gaussVariable_mem_adjoinTuple_gaussVars Z⟩ := Subtype.ext hi
    rw [this]; exact LocalHenselizationCharts.extendedPoint_gaussVariable Z
  · rw [h] at hi ⊢
    exact Z.Qb_b l y hi

theorem apply_eq_of_isPresentedValueAt_of_isSpecialisationAt [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (hTh : IsSpecialisationAt Z j c ϑ)
    (S : Subalgebra k Ω) (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S)
    (hvS : ∀ i, allGaussVars Z i ∈ S) (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (hL2 : P₀.1 ∈ X.Lev 2)
    (π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁) (ho₁ : LiesOver Z π₁ (thetaMap Z true (shiftedParameter Z j c) P₀))
    (hc' : ∀ i, ‖shiftedParameter Z j c i‖₊ ≤ X.ρ) (hA : Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.ContainsChartGenerators Y A) (hvR : ∀ i, allGaussVars Z i ∈ Z.R₁.R) (hvA : ∀ i, allGaussVars Z i ∈ A)
    (ψ₀ : A →ₐ[k] Ω) (hψR : ∀ (f : A) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ₀ f = π₁ f₁)
    (hψc : ∀ i (f : A), (f : Ω) = Y.c i → ψ₀ f = Y.s' i - constantsAtRatio Z j c i)
    (Hs : Set Ω) (hHsR : Hs ⊆ Z.R₁.R) (hHs1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ Hs)
    (hHsv : ∀ i, allGaussVars Z i ∈ Hs) (Γ₀ : Algebra.adjoin k Hs →ₐ[k] Ω) (hΓ₀ : IsPresentedValueAt Y.pushedGround A ψ₀ Hs g.symm Γ₀) :
    ∀ (y : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hy : Z.Qb y ∈ Algebra.adjoin k Hs), Γ₀ ⟨_, hy⟩ = ϑ y := by
  have hvv : ∀ i, ψ₀ ⟨allGaussVars Z i, hvA i⟩ = allGaussVars Z i := fun i => by
    rw [hψR ⟨allGaussVars Z i, hvA i⟩ ⟨allGaussVars Z i, MonomialElements.centerRing_le_centerSubalgebraAdjoin Z.R₁ a (hvR i)⟩ rfl (hvR i), ho₁.2 i _ rfl]
    show P₀.2 i = allGaussVars Z i
    exact hP₀.2.2 i ⟨allGaussVars Z i, hvS i⟩ rfl
  have hψc' : ∀ i (f : A), (f : Ω) = Y.c i → ψ₀ f = shiftedParameter Z j c i * ψ₀ ⟨allGaussVars Z 0, hvA 0⟩ := fun i f hf => by
    rw [hψc i f hf, hvv 0, variables_zero, shiftedParameter_mul_gaussVariable]
  have hG1 := apply_eq_letterMove_of_isPresentedValueAt hB Z hGaussAdjoin hGQ hg hA hvR hvA π₁ hπ₁ (X.mΘ true (shiftedParameter Z j c) P₀.1) ho₁.1 (shiftedParameter Z j c) hc' ψ₀ hψR hψc'
    Hs Γ₀ hΓ₀
  have hinv := (X.m_inv P₀.1 hL2 true).1 (shiftedParameter Z j c) hc'
  simp only [Bool.not_true] at hinv
  have hgv : ∀ i (y : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (y : Ω) = allGaussVars Z i →
      ∃ hy : Z.Qb y ∈ Algebra.adjoin k Hs, Γ₀ ⟨_, hy⟩ = ϑ y := by
    intro i y hi
    have hQ := extendedPoint_eq_variables_of_coe_eq Z i y hi
    have hy : Z.Qb y ∈ Algebra.adjoin k Hs := by rw [hQ]; exact Algebra.subset_adjoin (hHsv i)
    refine ⟨hy, ?_⟩
    have hF : (fun χ : A →+* Ω => χ ⟨allGaussVars Z i, hvA i⟩) (A.val : A →+* Ω) =
        g.symm ((⟨_, hy⟩ : Algebra.adjoin k Hs) : Ω) := by
      show allGaussVars Z i = g.symm (Z.Qb y)
      rw [hQ]; exact ((g.symm_apply_eq).2 (apply_variables_of_isCompatibleAutomorphism Z hg i).symm).symm
    have h2 := (hΓ₀ ⟨_, hy⟩).2 _ ⟨_, Desingularization.LogResolution.PushedBall.IsPresentedFunction.const (I := normLtOneIdeal A) ⟨allGaussVars Z i, hvA i⟩⟩ hF
    rw [← h2, hTh.2 i y hi]
    exact hvv i
  refine apply_extendedPoint_eq_of_eq_on_generators Z ϑ Hs hHsR Γ₀ (Z.A₁ : Set Ω) (Algebra.adjoin_eq Z.A₁).symm ?_ ?_
  · intro f hf
    have h1 : f ∈ centerLocalization (normValuation Ω) Z.A₁ := le_centerSubalgebra Z.A₁ hf
    rw [← Z.hA₁.2] at h1
    exact mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X (centerRing_firstChart_le_secondChart X h1))
  · intro y hy
    rcases hy with hyA | hyv
    · have hyC : (y : Ω) ∈ X.C₁.R := by
        have h1 : (y : Ω) ∈ centerLocalization (normValuation Ω) Z.A₁ := le_centerSubalgebra Z.A₁ hyA
        rw [← Z.hA₁.2] at h1; exact h1
      refine ⟨Algebra.subset_adjoin (hHs1 y hyA), ?_⟩
      rw [hG1 y _ ⟨y, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hyC⟩ hyC rfl, hinv]
      exact hP₀.1 y _ ⟨ϑ y, hϑS y hyC⟩ hyC rfl rfl
    · obtain ⟨i, hi⟩ : ∃ i, (y : Ω) = allGaussVars Z i := by
        rcases hyv with h | ⟨j, hj⟩
        · exact ⟨0, h⟩
        · exact ⟨j.succ, by rw [variables_succ]; exact hj.symm⟩
      exact hgv i y hi

end
end Desingularization.LogResolution.AdditiveWords.ShiftedDynamicsSurjectivity
