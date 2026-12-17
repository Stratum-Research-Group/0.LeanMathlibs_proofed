import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.LetterMoveSecondPointMap
import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraExtension
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.ValuationCharts.TrivialValuationDerivations
import Desingularization.LogResolution.StableChartRefinement.CenterRingHenselization
import Desingularization.LogResolution.StableChartRefinement.ScaledVariables
import Desingularization.LogResolution.StableChartRefinement.UniformNormBound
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
import Desingularization.LogResolution.StableChartRefinement.MultiplicativelyIndependentValues
import Desingularization.LogResolution.ValuationCharts.NewtonPolynomial
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
import Desingularization.LogResolution.StableChartRefinement.ExtensionData
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionCompositionSubtraction
open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.AdditiveWords.MapAdjoinPoint
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem norm_le_one_of_norm_sub_lt_one {a b : Ω} (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) : ‖a‖ ≤ 1 := by
  have e : a = (a - b) + b := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hb)

theorem norm_lt_one_of_norm_sub_lt_one {a b : Ω} (hb : ‖b‖ < 1) (h : ‖a - b‖ < 1) : ‖a‖ < 1 := by
  have e : a = (a - b) + b := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h hb)

theorem norm_eq_one_of_norm_sub_lt_one {a b : Ω} (hb : ‖b‖ = 1) (h : ‖a - b‖ < 1) : ‖a‖ = 1 := by
  have e : a = (a - b) + b := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hb]; exact h.ne), hb]
  exact max_eq_right h.le

section
variable {L : IntermediateField k Ω} (φ ϑ : L →ₐ[k] Ω) (H₀ : Set L) (T : Subalgebra k Ω)

theorem adjoin_le_comap (hT : ∀ h ∈ H₀, φ h ∈ T) : Algebra.adjoin k (H₀ : Set L) ≤ T.comap φ :=
  Algebra.adjoin_le fun h hh => hT h hh

noncomputable def restrictAdjoin (hT : ∀ h ∈ H₀, φ h ∈ T) : Algebra.adjoin k (H₀ : Set L) →ₐ[k] T :=
  (φ.comp (Algebra.adjoin k (H₀ : Set L)).val).codRestrict T fun x => adjoin_le_comap φ H₀ T hT x.2

noncomputable def adjoinEquivMap : Algebra.adjoin k (H₀ : Set L) ≃ₐ[k] (Algebra.adjoin k (H₀ : Set L)).map ϑ :=
  Subalgebra.equivMapOfInjective _ ϑ ϑ.toRingHom.injective

theorem coe_adjoinEquivMap_apply (x : Algebra.adjoin k (H₀ : Set L)) : ((adjoinEquivMap ϑ H₀ x : Ω)) = ϑ x := rfl

noncomputable def mapAdjoinPoint (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[k] Ω) :
    (Algebra.adjoin k (H₀ : Set L)).map ϑ →ₐ[k] Ω :=
  (Γ.comp (restrictAdjoin φ H₀ T hT)).comp (adjoinEquivMap ϑ H₀).symm.toAlgHom

theorem mapAdjoinPoint_adjoinEquivMap (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[k] Ω) (x : Algebra.adjoin k (H₀ : Set L)) :
    mapAdjoinPoint φ ϑ H₀ T hT Γ (adjoinEquivMap ϑ H₀ x) = Γ ⟨φ x, adjoin_le_comap φ H₀ T hT x.2⟩ := by
  show Γ (restrictAdjoin φ H₀ T hT ((adjoinEquivMap ϑ H₀).symm (adjoinEquivMap ϑ H₀ x))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem norm_mapAdjoinPoint_sub_lt_one (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[k] Ω)
    (hΓ : ∀ (f : L) (hf : φ f ∈ T), ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < 1) (b : (Algebra.adjoin k (H₀ : Set L)).map ϑ) :
    ‖mapAdjoinPoint φ ϑ H₀ T hT Γ b - b‖ < 1 := by
  obtain ⟨x, rfl⟩ := (adjoinEquivMap ϑ H₀).surjective b
  rw [mapAdjoinPoint_adjoinEquivMap, coe_adjoinEquivMap_apply]
  exact hΓ _ _

end

section
variable {L : IntermediateField k Ω} (φ ϑ : L →ₐ[k] Ω) (H₀ : Set L) (T : Subalgebra k Ω)

theorem map_adjoin_eq_adjoin_image : (Algebra.adjoin k (H₀ : Set L)).map ϑ = Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set L)) :=
  AlgHom.map_adjoin ϑ _

theorem centerRing_eq_centerSubalgebra_map_adjoin {K : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) K)
    (hC' : (C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set L)))) :
    C'.R = centerSubalgebra (normValuation Ω) ((Algebra.adjoin k (H₀ : Set L)).map ϑ) :=
  SetLike.coe_injective (by rw [hC', map_adjoin_eq_adjoin_image]; rfl)

theorem exists_centerRing_algHom_near_of_near {K : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) K)
    (hC' : (C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set L))))
    (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[k] Ω)
    (hΓ : ∀ (f : L) (hf : φ f ∈ T), ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < 1) :
    ∃ π₂ : C'.R →ₐ[k] Ω, (∀ f : C'.R, ‖π₂ f - f‖ < 1) ∧
      ∀ (f : L) (hf : φ f ∈ T) (hR : ϑ f ∈ C'.R), π₂ ⟨ϑ f, hR⟩ = Γ ⟨φ f, hf⟩ := by
  classical
  set B := (Algebra.adjoin k (H₀ : Set L)).map ϑ with hBdef
  have hRB : C'.R = centerSubalgebra (normValuation Ω) B := centerRing_eq_centerSubalgebra_map_adjoin ϑ H₀ C' hC'
  have hπ₁ : ∀ f : centerSubalgebra (normValuation Ω) B, ‖(centerSubalgebra (normValuation Ω) B).val f‖ ≤ 1 := fun f => by
    have hf : (f : Ω) ∈ C'.R := by rw [hRB]; exact f.2
    exact (PushedPoint.norm_le_one_and_mem_of_mem_centerRing C' hf).1
  obtain ⟨φ', hφ'e, hφ'n⟩ := PulledPointFunction.exists_extend_centerSubalgebra_near ((centerSubalgebra (normValuation Ω) B).val) hπ₁ (mapAdjoinPoint φ ϑ H₀ T hT Γ)
    (fun f => norm_mapAdjoinPoint_sub_lt_one φ ϑ H₀ T hT Γ hΓ f)
  refine ⟨φ'.comp (Subalgebra.equivOfEq _ _ hRB).toAlgHom, fun f => ?_, fun f hf hR => ?_⟩
  · exact hφ'n ⟨f, hRB ▸ f.2⟩
  · have hc : ϑ f ∈ centerSubalgebra (normValuation Ω) B := hRB ▸ hR
    obtain ⟨g, h, hh, hq⟩ := PulledPointFunction.exists_eq_div_of_mem_centerSubalgebra hc
    obtain ⟨x, rfl⟩ := (adjoinEquivMap ϑ H₀).surjective g
    obtain ⟨y, rfl⟩ := (adjoinEquivMap ϑ H₀).surjective h
    rw [coe_adjoinEquivMap_apply] at hh
    rw [coe_adjoinEquivMap_apply, coe_adjoinEquivMap_apply] at hq
    have hy0 : ϑ (y : L) ≠ 0 := PulledPointFunction.ne_zero_of_norm_eq_one hh
    have hfy : f * y = x := by
      apply ϑ.toRingHom.injective
      show ϑ (f * y) = ϑ x
      rw [map_mul, hq, div_mul_cancel₀ _ hy0]
    have hΓy : ‖Γ ⟨φ y, adjoin_le_comap φ H₀ T hT y.2⟩‖ = 1 := norm_eq_one_of_norm_sub_lt_one hh (hΓ _ _)
    have hΓy0 : Γ ⟨φ y, adjoin_le_comap φ H₀ T hT y.2⟩ ≠ 0 := PulledPointFunction.ne_zero_of_norm_eq_one hΓy
    have e1 : Γ ⟨φ f, hf⟩ * Γ ⟨φ y, adjoin_le_comap φ H₀ T hT y.2⟩ = Γ ⟨φ x, adjoin_le_comap φ H₀ T hT x.2⟩ := by
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      show φ f * φ y = φ x
      rw [← map_mul, hfy]
    have e2 : φ' ⟨ϑ f, hc⟩ * Γ ⟨φ y, adjoin_le_comap φ H₀ T hT y.2⟩ = Γ ⟨φ x, adjoin_le_comap φ H₀ T hT x.2⟩ := by
      rw [← mapAdjoinPoint_adjoinEquivMap φ ϑ H₀ T hT Γ y, ← mapAdjoinPoint_adjoinEquivMap φ ϑ H₀ T hT Γ x, ← hφ'e, ← hφ'e, ← map_mul]
      congr 1
      apply Subtype.ext
      show ϑ f * ϑ y = ϑ x
      rw [hq, div_mul_cancel₀ _ hy0]
    show φ' ⟨ϑ f, _⟩ = _
    exact mul_right_cancel₀ hΓy0 (e2.trans e1.symm)

end
end Desingularization.LogResolution.AdditiveWords.MapAdjoinPoint

namespace Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.MapAdjoinPoint

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem exists_isInUnitBall_centeredPoint_of_near [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω)
    {L : IntermediateField k Ω} (φ ϑ : L →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization (PushedBall.movedGround κg ϑ) (normValuation Ω) C'.R) (H₀ : Finset L)
    (hC' : (C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (groundUnion κg H₀))) ∧ IsLinkedThickChart κg ϑ C')
    (T : Subalgebra k Ω) (hT : ∀ h ∈ groundUnion κg H₀, φ h ∈ T) (Γ : T →ₐ[k] Ω) (hΓ1 : ∀ t, ‖Γ t‖ ≤ 1)
    (hΓ : ∀ (f : L) (hf : φ f ∈ T), ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < 1)
    (hU : ∃ θ : ℝ, θ < 1 ∧ ∀ (f : L) (hf : φ f ∈ T), (f : Ω) ∈ κg → ‖Γ ⟨φ f, hf⟩ - ϑ f‖ ≤ θ)
    (hx : ∀ i, ∃ (f : L) (hf : φ f ∈ T), ϑ f = C'.x i ∧ ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < ‖ϑ f‖) :
    ∃ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧ IsCentredPoint S ![] π ∧
      ∀ (f : L) (hf : φ f ∈ T) (z : S), (z : Ω) = ϑ f → ϑ f ∈ C'.R → π z = Γ ⟨φ f, hf⟩ := by
  classical
  obtain ⟨π₂, hπ₂n, hπ₂v⟩ := exists_centerRing_algHom_near_of_near φ ϑ (groundUnion κg H₀) T C' hC'.1 hT Γ hΓ
  have hle : C'.R ≤ S := LocalHenselizationNorms.centerRing_le_localHenselization hC'.2.2.2 hS
  have hLH := pointsExtendToHenselization (k := k) (Ω := Ω) hB.normValuation_algebraMap_eq_one _ ϑ.fieldRange C' hC'.2.2.2 hC'.2.2.1 S hle hS
  have hpt2 : IsCentredPoint C'.R ![] π₂ :=
    ⟨fun f => ⟨norm_le_one_of_norm_sub_lt_one (PushedPoint.norm_le_one_and_mem_of_mem_centerRing C' f.2).1 (hπ₂n f), fun h => norm_lt_one_of_norm_sub_lt_one h (hπ₂n f)⟩,
      fun i => Fin.elim0 i⟩
  obtain ⟨π', ⟨hπ'pt, hπ'e⟩, -⟩ := hLH.1 π₂ hpt2
  have hS1 : ∀ z : S, ‖(z : Ω)‖ ≤ 1 := fun z => by
    obtain ⟨F, z₀, hz, -, -⟩ := hLH.2.2 z
    exact norm_le_one_of_norm_sub_lt_one (PushedPoint.norm_le_one_and_mem_of_mem_centerRing C' z₀.2).1 hz
  have hSpt : IsCentredPoint S ![] S.val := ⟨fun f => ⟨hS1 f, id⟩, fun i => Fin.elim0 i⟩
  have hR' : ∀ f : C'.R, π' ⟨f, hle f.2⟩ = π₂ f := fun f => by rw [← hπ'e]; rfl
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ f : C'.R, ‖π₂ f - f‖ ≤ θ := by
    obtain ⟨θ₀, t1, ht⟩ := hU
    let nf : L → ℝ≥0 := fun h => if hh : φ h ∈ T then ‖Γ ⟨φ h, hh⟩ - ϑ h‖₊ else 0
    have hs : H₀.sup nf < 1 := (Finset.sup_lt_iff one_pos).2 fun h _ => by
      simp only [nf]; split_ifs with hh
      · exact_mod_cast hΓ h hh
      · exact one_pos
    refine ⟨max θ₀ (H₀.sup nf : ℝ≥0), le_max_of_le_right (NNReal.coe_nonneg _), max_lt t1 (by exact_mod_cast hs),
      LocalHenselizationNorms.norm_sub_le_of_forall_mem_generators hC'.1 π₂ (fun f => (PushedPoint.norm_le_one_and_mem_of_mem_centerRing C' f.2).1) hπ₂n (le_max_of_le_right (NNReal.coe_nonneg _)) ?_⟩
    rintro ⟨_, hy⟩ ⟨h, hh, rfl⟩
    rw [hπ₂v h (hT h hh) hy]
    rcases id hh with hκ | hH
    · exact (ht h _ hκ).trans (le_max_left _ _)
    · refine le_max_of_le_right ?_
      have := Finset.le_sup (f := nf) hH
      simp only [nf, dif_pos (hT h hh)] at this
      exact_mod_cast this
  have hcl : ∀ f : S, ‖π' f - f‖ ≤ θ := fun f =>
    (hLH.2.1 S.val hSpt π' hπ'pt).2 θ (fun g => by rw [hR']; exact hθ g) f
  have hlast : ∀ (f : L) (hf : φ f ∈ T) (z : S), (z : Ω) = ϑ f → ϑ f ∈ C'.R → π' z = Γ ⟨φ f, hf⟩ := by
    intro f hf z hz hR
    have e : z = ⟨ϑ f, hle hR⟩ := Subtype.ext hz
    rw [e, ← hπ₂v f hf hR, ← hR' ⟨ϑ f, hR⟩]
  have key : ∀ a b : Ω, ‖a‖ < ‖b‖ → normValuation Ω a < normValuation Ω b := fun a b h => by
    show NormedField.valuation a < NormedField.valuation b
    rw [NormedField.valuation_apply, NormedField.valuation_apply]
    exact_mod_cast h
  refine ⟨π', ⟨⟨⟨θ, hθ0⟩, by exact_mod_cast hθ1, fun f => ?_⟩, fun i f hf => ?_⟩, hπ'pt, hlast⟩
  · exact (show ‖π' f - f‖₊ ≤ ⟨θ, hθ0⟩ from hcl f)
  · obtain ⟨g, hg, hgx, hgn⟩ := hx i
    have hR : ϑ g ∈ C'.R := hgx ▸ (C'.x_mem i).1
    rw [hlast g hg f (hf.trans hgx.symm) hR, hf, ← hgx]
    exact key _ _ hgn

end Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne
