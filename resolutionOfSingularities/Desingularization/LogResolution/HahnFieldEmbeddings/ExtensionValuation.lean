import Desingularization.LogResolution.StableChartRefinement.DynamicsBallAndTransport
import Desingularization.LogResolution.HahnFieldEmbeddings.PresentedFunctionApproximation
import Desingularization.LogResolution.StableChartRefinement.GroundSubfieldInCharts
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.AdjoinVariables
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

noncomputable abbrev extensionField (Z : GaussExtension Y) : IntermediateField k Ω := adjoinTuple (adjoinTuple K ![Y.u]) Z.b

noncomputable abbrev extensionValuation (Z : GaussExtension Y) : Valuation (extensionField Z) ℝ≥0 := Desingularization.restrict (normValuation Ω) (extensionField Z)

theorem le_extensionField (Z : GaussExtension Y) : K ≤ extensionField Z := le_trans le_sup_left le_sup_left

theorem gaussVariable_mem_extensionField (Z : GaussExtension Y) : Y.u ∈ extensionField Z :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_right : _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩))

theorem gaussVars_mem_extensionField (Z : GaussExtension Y) (i : Fin Z.m) : Z.b i ∈ extensionField Z :=
  (le_sup_right : _ ≤ extensionField Z) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

theorem variables_mem_extensionField (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : ChartDynamics.allGaussVars Z i ∈ extensionField Z := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [ChartDynamics.allGaussVars] using gaussVariable_mem_extensionField Z
  · simpa [ChartDynamics.allGaussVars] using gaussVars_mem_extensionField Z j

theorem extensionValuation_apply (Z : GaussExtension Y) (x : extensionField Z) : extensionValuation Z x = ‖(x : Ω)‖₊ := by
  simp [extensionValuation, Desingularization.restrict, NormedField.valuation_apply]

theorem mem_integer_extensionValuation_iff (Z : GaussExtension Y) (x : extensionField Z) : x ∈ (extensionValuation Z).integer ↔ ‖(x : Ω)‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, extensionValuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem norm_le_one_of_mem_centerRing {L : IntermediateField k Ω} (Ch : ValuationChart (normValuation Ω) L) {x : Ω} (hx : x ∈ Ch.R) :
    ‖x‖ ≤ 1 := by
  exact_mod_cast Ch.valuation_le_one hx

noncomputable def centerSubringToInteger (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) : centerSubring Ch →+* (extensionValuation Z).integer :=
  ((IntermediateField.inclusion (le_extensionField Z)).toRingHom.comp (centerSubring Ch).subtype).codRestrict (extensionValuation Z).integer
    fun b => (mem_integer_extensionValuation_iff Z _).2 (norm_le_one_of_mem_centerRing Ch b.2)

theorem coe_centerSubringToInteger (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (b : centerSubring Ch) :
    (((centerSubringToInteger Z Ch b : (extensionValuation Z).integer) : extensionField Z) : Ω) = ((b : K) : Ω) := rfl

noncomputable def integerInclusion (Z : GaussExtension Y) : (extensionValuation Z).integer →+* Ω :=
  (algebraMap (extensionField Z) Ω).comp (extensionValuation Z).integer.subtype

theorem integerInclusion_apply (Z : GaussExtension Y) (r : (extensionValuation Z).integer) : integerInclusion Z r = ((r : extensionField Z) : Ω) := rfl

noncomputable def divGaussVariable (Z : GaussExtension Y) (ν : K) (hν : ‖(ν : Ω)‖ ≤ ‖Y.u‖) : (extensionValuation Z).integer :=
  ⟨IntermediateField.inclusion (le_extensionField Z) ν / ⟨Y.u, gaussVariable_mem_extensionField Z⟩, (mem_integer_extensionValuation_iff Z _).2 (by
    have hu : Y.u ≠ 0 := by
      intro h0; have := normValuation_gaussVariable Y; rw [h0, map_zero] at this; exact (ne_of_lt Y.ru_pos) this
    show ‖(ν : Ω) / Y.u‖ ≤ 1
    rw [norm_div]; exact div_le_one_of_le₀ hν (norm_nonneg _))⟩

theorem coe_divGaussVariable (Z : GaussExtension Y) (ν : K) (hν : ‖(ν : Ω)‖ ≤ ‖Y.u‖) :
    (((divGaussVariable Z ν hν : (extensionValuation Z).integer) : extensionField Z) : Ω) = (ν : Ω) / Y.u := rfl

noncomputable def scaleVarsHom (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (e : ℕ) (w : (extensionValuation Z).integer) :
    MvPolynomial (Fin e) (centerSubring Ch) →+* MvPolynomial (Fin e) (extensionValuation Z).integer :=
  eval₂Hom (C.comp (centerSubringToInteger Z Ch)) fun i => C w * MvPolynomial.X i

theorem evalPoint_comp_scaleVarsHom (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (e : ℕ) (w : (extensionValuation Z).integer)
    (σ : Fin e → Ω) :
    (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) σ).comp (scaleVarsHom Z Ch e w) = Desingularization.HenselianFunctions.evalPoint ((integerInclusion Z).comp (centerSubringToInteger Z Ch)) fun i => integerInclusion Z w * σ i := by
  ext <;> simp [Desingularization.HenselianFunctions.evalPoint, scaleVarsHom]

theorem maximalIdealMvPolynomial_le_comap_scaleVarsHom (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (e : ℕ) (w : (extensionValuation Z).integer) :
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring Ch) e ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer e).comap (scaleVarsHom Z Ch e w) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨r, hr, rfl⟩
  refine Ideal.subset_span ⟨centerSubringToInteger Z Ch r, ?_, by simp [scaleVarsHom]⟩
  rw [extensionValuation_apply]
  have : Desingularization.restrict (normValuation Ω) K (r : K) = ‖((r : K) : Ω)‖₊ := by simp [Desingularization.restrict, NormedField.valuation_apply]
  rw [this] at hr
  exact hr

theorem groundComapSubfield_le_integer (Z : GaussExtension Y) : (groundComapSubfield κg (extensionField Z)).toSubring ≤ (extensionValuation Z).integer := fun c hc =>
  (mem_integer_extensionValuation_iff Z _).2 (X.vff.1.norm_le_one _ hc)

theorem isFFiniteSubfield_groundComapSubfield_extensionField (Z : GaussExtension Y) : IsFFiniteSubfield (groundComapSubfield κg (extensionField Z)) := by
  have h := GroundSubfield.isFFiniteSubfield_groundComapSubfield X
  refine IsPresentedFunction.RingEquivTransfer.of_ringEquiv (RingEquiv.ofBijective (((IntermediateField.inclusion (le_extensionField Z)).toRingHom.comp
    (groundComapSubfield κg K).subtype).codRestrict (groundComapSubfield κg (extensionField Z)) fun c => c.2) ⟨fun x y e => ?_, fun y => ?_⟩) h
  · exact Subtype.ext (Subtype.ext (congrArg (fun z : groundComapSubfield κg (extensionField Z) => ((z : extensionField Z) : Ω)) e))
  · exact ⟨⟨⟨y, X.vff.1.mem_of_mem_ground _ y.2⟩, y.2⟩, rfl⟩

theorem isGround_groundIn_extensionValuation (Z : GaussExtension Y) : IsGround (groundIn (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer) :=
  (IsPresentedFunction.isGround_groundIn_iff (groundComapSubfield_le_integer Z)).2 (isFFiniteSubfield_groundComapSubfield_extensionField Z)

theorem isPresentedFunctionWithResidue_comp_scaleVarsHom [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (e : ℕ)
    (w : (extensionValuation Z).integer)
    {g : (MvPolynomial (Fin e) (centerSubring Ch) →+* Ω) → Ω} {b}
    (hg : IsPresentedFunctionWithResidue (groundPolynomial (groundComapSubfield κg K) (centerSubring Ch) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring Ch) e) g b) :
    IsPresentedFunctionWithResidue (groundPolynomial (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer e)
      (fun π => g (π.comp (scaleVarsHom Z Ch e w)))
      (scaleVarsHom Z Ch e w b) :=
  IsPresentedFunction.comp_ringHom (g' := groundPolynomial (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer e) (J := Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer e)
    (scaleVarsHom Z Ch e w)
    (fun _ hx => maximalIdealMvPolynomial_le_comap_scaleVarsHom Z Ch e w hx) (fun _ => ⟨(IsPresentedFunction.isGround_groundPolynomial_iff (groundComapSubfield_le_integer Z) e).2 (isFFiniteSubfield_groundComapSubfield_extensionField Z), by
    rintro _ ⟨r, hr, rfl⟩; exact ⟨centerSubringToInteger Z Ch r, hr, by simp [scaleVarsHom]⟩⟩) hg

end Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
