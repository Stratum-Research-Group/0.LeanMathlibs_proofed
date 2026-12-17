import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StrictlyStableDilatation
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FormOfBlowupIdeal
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ResidueFieldFormExistence
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.NonemptyResidueFieldForm
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LargeResidueFieldForms
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ComplementOfOpenZeroLocus
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoefficientSpanFiniteness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.EtaleFlatnessRelation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.SpecialFiberDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ValuedFieldFoundations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartMinimalPrimes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.RankOneValuationDomination
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.PropertiesAtAllLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalStableIdeals
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.HorizontalStableIdeals
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.UnitMonomialExpansionExistence
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.LogHasseCombinations
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.InverseYRescaling
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.MaximalIdealMonomialSpan
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ApproxConstantLifts
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationAtForms.TaylorSeparation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.TaylorStableIdeals
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FieldOfDefinitionExistence
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TranslationPreservesFieldOfDefinition
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.AdjoinFractionField
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.FiniteNormalization.IntegralClosureFG
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.NoetherNormalizationLift
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.IntegralityAfterScaling
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.LogCoordTaylorData
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.UnitMonomialExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.FormModelBlowup
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.FormModelNormalizedBlowup
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.BaseChangeBlowupChart
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.NormalizedBlowupFormCover
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.RadicalPiSpan
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped BigOperators NNReal Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

theorem mapsCoeffsInto_span_mul (hK : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable vk K) (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} (hR : MapsCoeffsInto τ R) {P Q : Set K}
    (hP : MapsCoeffsInto τ P) (hQ : MapsCoeffsInto τ Q) : MapsCoeffsInto τ (span R {f | ∃ a ∈ P, ∃ b ∈ Q, f = a * b}) :=
  fun f hf => hK.kspan τ hR (hasCoeffsIn_span_mul_of_mem τ R hP hQ) f hf

theorem mapsCoeffsInto_span_pow (hK : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable vk K) (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} (hR : MapsCoeffsInto τ R) {I : Set K} (hI : MapsCoeffsInto τ I) :
    ∀ n : ℕ, MapsCoeffsInto τ (((Submodule.span R I) ^ n : Submodule R K) : Set K) := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    intro f hf d
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hf
    exact Submodule.mem_one.2 ⟨⟨_, hR y y.2 d⟩, rfl⟩
  | succ n ih =>
    have hP : (Submodule.span R I) ^ n = Submodule.span R (((Submodule.span R I) ^ n : Submodule R K) : Set K) := (Submodule.span_eq _).symm
    have e : (((Submodule.span R I) ^ (n + 1) : Submodule R K) : Set K) =
        span R {f | ∃ a ∈ (((Submodule.span R I) ^ n : Submodule R K) : Set K), ∃ b ∈ I, f = a * b} := by
      rw [pow_succ]
      conv_lhs => rw [hP, Submodule.span_mul_span]
      unfold span
      congr 2
      ext f
      simp only [Set.mem_mul, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    rw [e]
    exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mapsCoeffsInto_span_mul hK τ hR ih hI

theorem mapsCoeffsInto_integralClosureIdeal (hK : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable vk K) (hIc : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (τ : PowerSeriesHom vk K σ) [Finite σ] {R : Subalgebra vk.integer K} (hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R)
    (hlev : Desingularization.SemistableReduction.TerminalPresentations.MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hn : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal R) (hR : MapsCoeffsInto τ R) {I : Set K} (hIdealSubset : I ⊆ R)
    (hfg : ∃ S : Set K, S.Finite ∧ span R S = span R I) (hI : MapsCoeffsInto τ I) : MapsCoeffsInto τ (integralClosureIdeal R I) :=
  hK.kicl τ (Or.inl hpt) hlev hn hR hIdealSubset hfg fun f hf d => hIc.span.2.2.1 (Submodule.subset_span (hI f hf d))
end

theorem invariantForm_of_fieldFormsDirected {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hd : FieldFormsDirected.{u}) (hX : FieldFormExists.{u}) (hEx : FormsExistAtLargeLevels g)
    (hPts : FormModelVerticalPointsBijective.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) (hRF : EventuallyResidueSpaceEqForm g) (hTor : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE)
    (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hVL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hKL : TaylorExpansionStableAtEveryLevel g)
    (hIL : IntegralClosureAtEveryLevel g) : EventuallyDilatationIdealStrictlyStable g := by
  intro A ξ c D a₁ hin
  have hn : Nonempty (FunctionFieldForm g A.K) := nonempty_functionFieldForm hX (isFunctionField_of_equivariantVariety A.F)
  have hnT : Nonempty (FunctionFieldForm g D.K') := nonempty_functionFieldForm hX D.ff
  have dir := (hd kk g A.K).1
  have hT := EventuallyLarge.and (hd kk g D.K').1 (hEx D.toFrame) (eventuallyLarge_nonempty_formModel D.F'.X D.F'.var hnT)
  refine eventuallyLarge_mono (EventuallyLarge.and dir (hEx A) (EventuallyLarge.and dir (hRF A ξ c D a₁ hin) (eventuallyLarge_forall_residueFieldForm hd D hn hT)))
    fun L hL Rd Fm as has s₀ d => ?_
  obtain ⟨hok, hres, hT'⟩ := hL
  obtain ⟨hokT, ⟨sp⟩⟩ := hT' Rd Fm
  obtain ⟨ts, hts⟩ := exists_descent_of_coeff_mem_formField L A.c.tor.τ fun f d => by
    obtain ⟨c', -, hc'⟩ := hok.tor f trivial d; exact ⟨c', hc'⟩
  obtain ⟨ts', hts'⟩ := exists_descent_of_coeff_mem_formField Fm.toFunctionFieldForm D.c'.tor.τ fun f d => by
    obtain ⟨c', -, hc'⟩ := hokT.tor f trivial d; exact ⟨c', hc'⟩
  have hX' := spread_space_eq_formSpace sp
  have hvarT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Fm.toFunctionFieldForm.formSpace D.F'.X) := hX' ▸ sp.var
  have hB := hBL L.toDiscreteSubfieldOver
  have hV := hVL L.toDiscreteSubfieldOver
  have hK := hKL Fm.toFunctionFieldForm
  have hIc := hIL Fm.toFunctionFieldForm
  have hkR : ∀ R'' ∈ D.F'.X, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto ts' (Fm.toFunctionFieldForm.restrictSubalgebra R'') := fun R'' hR'' =>
    mapsCoeffsInto_restrictSubalgebra_of_descent Fm.toFunctionFieldForm hts' (hTor.keeps_sp D.c'.isTor D.F'.inv R'' hR'')
  have hsub : ∀ {R : Subalgebra Fm.toFunctionFieldForm.valuation.integer Fm.toFunctionFieldForm.FormField} {S : Set Fm.toFunctionFieldForm.FormField}, S ⊆ R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S ⊆ R := by
    intro R S hSR x hx
    have h1 : Submodule.span R S ≤ 1 := Submodule.span_le.2 fun y hy => Submodule.mem_one.2 ⟨⟨y, hSR hy⟩, rfl⟩
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 (h1 hx)
    rw [← hy]; exact y.2
  have hspan2 : ∀ {R : Subalgebra Fm.toFunctionFieldForm.valuation.integer Fm.toFunctionFieldForm.FormField} {S : Set Fm.toFunctionFieldForm.FormField}, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S :=
    fun {R S} => span_span R S
  have hchart : ∀ R'' ∈ D.F'.X, ∃ A' : Subalgebra Fm.toFunctionFieldForm.valuation.integer Fm.toFunctionFieldForm.FormField, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ Fm.toFunctionFieldForm.restrictSubalgebra R'' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ∧
      ∃ S : Set Fm.toFunctionFieldForm.FormField, S.Finite ∧ S ⊆ A' ∧ as (Fm.toFunctionFieldForm.restrictSubalgebra R'') = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Fm.toFunctionFieldForm.restrictSubalgebra R'') S := by
    intro R'' hR''
    obtain ⟨A', hA', hR'A', hA'W⟩ := hV.pt hvarT ⟨R'', hR'', rfl⟩
    obtain ⟨S, hSfin, hSA', -, hS⟩ := has.1 A' hA' hA'W
    exact ⟨A', hA', hR'A', S, hSfin, hSA', hS _ hR'A'⟩
  have hasub : ∀ R'' ∈ D.F'.X, as (Fm.toFunctionFieldForm.restrictSubalgebra R'') ⊆ Fm.toFunctionFieldForm.restrictSubalgebra R'' := by
    intro R'' hR''
    obtain ⟨A', -, hR'A', S, -, hSA', hS⟩ := hchart R'' hR''
    rw [hS]; exact hsub fun x hx => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR'A' (hSA' hx)
  have hka : ∀ R'' ∈ D.F'.X, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto ts' (as (Fm.toFunctionFieldForm.restrictSubalgebra R'')) := by
    intro R'' hR''
    obtain ⟨A', hA', hR'A', S, hSfin, hSA', hS⟩ := hchart R'' hR''
    by_cases hv : IsVertical g R''
    · have hpt := (hPts kk g D.K' D.F'.X Fm.toFunctionFieldForm sp D.F'.var).1 R'' hR'' hv
      have hinv := (hTor.invIdl_iff D.c'.isTor D.F'.inv hin.st.1.1).1 hin.st.1.2.1 R'' hR''
      have hFF' := hFF kk g D.K' Fm.toFunctionFieldForm R'' (Or.inr ⟨hv, hpt⟩) (as (Fm.toFunctionFieldForm.restrictSubalgebra R'')) (by rw [hS, hspan2])
      intro z hz d'
      have h1 : Fm.toFunctionFieldForm.incl z ∈ a₁ R'' := by
        rw [has.2.2.1 R'' hR'']; exact Submodule.subset_span ⟨z, hz, rfl⟩
      have h2 := hinv _ h1 d'
      rw [← inclusion_coeff_eq_coeff_of_map_eq Fm.toFunctionFieldForm hts', has.2.2.1 R'' hR''] at h2
      rw [← hFF']; exact h2
    · have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R'' (algebraMap g.Eb D.K' g.π) := by
        by_contra hn'
        exact hv ⟨R''.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), hn'⟩
      have hUs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Fm.toFunctionFieldForm.restrictSubalgebra R'') Fm.toFunctionFieldForm.uniformizerForm := by
        rw [isUnitIn_restrictSubalgebra_iff]
        have hp : Fm.toFunctionFieldForm.incl Fm.toFunctionFieldForm.uniformizerForm = algebraMap g.Eb D.K' L.ϖ := Fm.toFunctionFieldForm.compat L.subfieldUniformizer
        obtain ⟨y, hy, e⟩ := exists_ground_uniformizer_eq_uniformizer_mul L.toDiscreteSubfieldOver
        rw [hp]
        refine ⟨R''.algebraMap_mem (⟨L.ϖ, L.lt.le⟩ : g.vE.integer), (map_ne_zero _).2 L.ne, ?_⟩
        have e2 : (algebraMap g.Eb D.K' L.ϖ)⁻¹ = algebraMap g.Eb D.K' y * (algebraMap g.Eb D.K' g.π)⁻¹ := by
          rw [e, map_mul, mul_inv, mul_comm (algebraMap g.Eb D.K' y), mul_assoc, inv_mul_cancel₀, mul_one]
          intro h0; rw [e, map_mul] at hU; exact hU.2.1 (by rw [h0, mul_zero])
        rw [e2]; exact R''.mul_mem (R''.algebraMap_mem (⟨y, hy⟩ : g.vE.integer)) hU.2.2
      obtain ⟨n, hn⟩ := has.2.1
      have hpow := hn _ ⟨R'', hR'', rfl⟩
      have heq : as (Fm.toFunctionFieldForm.restrictSubalgebra R'') = (Fm.toFunctionFieldForm.restrictSubalgebra R'' : Set Fm.toFunctionFieldForm.FormField) := by
        refine Set.Subset.antisymm (hasub R'' hR'') fun x hx => ?_
        have hmod : ∀ r ∈ Fm.toFunctionFieldForm.restrictSubalgebra R'', ∀ w ∈ as (Fm.toFunctionFieldForm.restrictSubalgebra R''), r * w ∈ as (Fm.toFunctionFieldForm.restrictSubalgebra R'') := by
          intro r hr w hw
          rw [hS] at hw ⊢
          have := Submodule.smul_mem (Submodule.span (Fm.toFunctionFieldForm.restrictSubalgebra R'') S) (⟨r, hr⟩ : Fm.toFunctionFieldForm.restrictSubalgebra R'') hw
          rwa [Subalgebra.smul_def] at this
        have e3 : x = (x * (Fm.toFunctionFieldForm.uniformizerForm ^ n)⁻¹) * Fm.toFunctionFieldForm.uniformizerForm ^ n := by
          rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hUs.2.1), mul_one]
        rw [e3]
        refine hmod _ ((Fm.toFunctionFieldForm.restrictSubalgebra R'').mul_mem hx ?_) _ hpow
        rw [← inv_pow]; exact (Fm.toFunctionFieldForm.restrictSubalgebra R'').pow_mem hUs.2.2 n
      rw [heq]; exact hkR R'' hR''
  have hkM : ∀ R'' ∈ D.F'.X, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto ts'
      (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L.toDiscreteSubfieldOver Rd.KT) s₀) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow as d)) (Fm.toFunctionFieldForm.restrictSubalgebra R'')) := by
    intro R'' hR''
    obtain ⟨A', hA', hR'A', S, hSfin, hSA', hS⟩ := hchart R'' hR''
    have hkR' := hkR R'' hR''
    have hpi : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto ts' (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L.toDiscreteSubfieldOver Rd.KT (Fm.toFunctionFieldForm.restrictSubalgebra R'')) := by
      refine fun f hf => hK.kspan ts' hkR' ?_ f hf
      rintro _ rfl d'
      rw [ts'.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
      split_ifs
      · exact Submodule.subset_span rfl
      · exact Submodule.zero_mem _
    have hP := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mapsCoeffsInto_span_pow hK ts' hkR' hpi s₀
    have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (Fm.toFunctionFieldForm.restrictSubalgebra R'') := ⟨A', hA', hR'A'⟩
    have hnorm : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal (Fm.toFunctionFieldForm.restrictSubalgebra R'') := (hB.pt hpt).2.1
    have hle1 : ∀ m : ℕ, (Submodule.span (Fm.toFunctionFieldForm.restrictSubalgebra R'') (as (Fm.toFunctionFieldForm.restrictSubalgebra R''))) ^ m ≤ 1 := by
      have hs1 : Submodule.span (Fm.toFunctionFieldForm.restrictSubalgebra R'') (as (Fm.toFunctionFieldForm.restrictSubalgebra R'')) ≤ 1 :=
        Submodule.span_le.2 fun y hy => Submodule.mem_one.2 ⟨⟨y, hasub R'' hR'' hy⟩, rfl⟩
      intro m
      induction m with
      | zero => rw [pow_zero]
      | succ m ih =>
        rw [pow_succ]
        refine Submodule.mul_le.2 fun a ha b hb => ?_
        obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (ih ha)
        obtain ⟨z, rfl⟩ := Submodule.mem_one.1 (hs1 hb)
        exact Submodule.mem_one.2 ⟨y * z, map_mul _ _ _⟩
    have hIdealSubset : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow as d (Fm.toFunctionFieldForm.restrictSubalgebra R'') ⊆ Fm.toFunctionFieldForm.restrictSubalgebra R'' := by
      intro x hx
      obtain ⟨y, hy⟩ := Submodule.mem_one.1 (hle1 d hx)
      rw [← hy]; exact y.2
    have hfg : ∃ S' : Set Fm.toFunctionFieldForm.FormField, S'.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Fm.toFunctionFieldForm.restrictSubalgebra R'') S' =
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Fm.toFunctionFieldForm.restrictSubalgebra R'') (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow as d (Fm.toFunctionFieldForm.restrictSubalgebra R'')) := by
      have hfg1 : (Submodule.span (Fm.toFunctionFieldForm.restrictSubalgebra R'') (as (Fm.toFunctionFieldForm.restrictSubalgebra R''))).FG := by
        rw [hS]; exact fg_span_span_of_finite _ hSfin
      exact exists_finite_span_eq_of_fg _ _ (hfg1.pow d)
    have hQ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mapsCoeffsInto_integralClosureIdeal hK hIc ts' hpt (mapsFieldOfDefinitionToPowerSeries_formField Fm.toFunctionFieldForm ts') hnorm hkR' hIdealSubset hfg
      (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mapsCoeffsInto_span_pow hK ts' hkR' (hka R'' hR'') d)
    exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mapsCoeffsInto_span_mul hK ts' hkR' hP hQ
  obtain ⟨e, -, -, H⟩ := D.res.tor
  rintro _ ⟨R, hR, rfl⟩ p hp f hf d₀
  have hp' : p = A.c.tor := by
    rcases hp with h | ⟨m, hm, -⟩
    · exact h
    · rw [hin.noM] at hm; cases hm
  subst hp'
  refine ⟨coeff d₀ (ts f), ⟨mapsCoeffsInto_restrictSubalgebra_of_descent L hts (hTor.keeps_sp A.c.isTor A.F.inv R hR) f hf.1 d₀, ?_⟩, inclusion_coeff_eq_coeff_of_map_eq L hts f d₀⟩
  intro hc R' hR' hb
  have hfξ : f ∈ L.restrictSubalgebra ξ := hb.2.1 hf.1
  have hM := hf.2 hfξ R' hR' hb
  rw [hres] at hR'
  obtain ⟨R'', hR'', hRR⟩ := hR'
  set d' : Fin D.c'.tor.N →₀ ℕ := Finsupp.equivMapDomain (finCongr e.symm) d₀ with hd'
  have hdd : Finsupp.equivMapDomain (finCongr e) d' = d₀ := by
    rw [hd', ← Finsupp.equivMapDomain_trans]; ext i; simp [Finsupp.equivMapDomain_apply]
  obtain ⟨hcξ, E⟩ := H ⟨L.incl f, hfξ⟩ d'
  have key : Rd.ρs ⟨coeff d₀ (ts f), hc⟩ = coeff d' (ts' (Rd.ρs ⟨f, hfξ⟩)) := by
    apply Fm.toFunctionFieldForm.incl.injective
    show Fm.ι _ = _
    rw [inclusion_coeff_eq_coeff_of_map_eq Fm.toFunctionFieldForm hts', Fm.tie]
    show D.ρ (L.restrictSubalgebraHom ξ ⟨coeff d₀ (ts f), hc⟩) = coeff d' (D.c'.tor.τ (Fm.ι (Rd.ρs ⟨f, hfξ⟩)))
    rw [Fm.tie, show L.restrictSubalgebraHom ξ ⟨f, hfξ⟩ = ⟨L.incl f, hfξ⟩ from rfl, E]
    congr 1
    apply Subtype.ext
    show L.incl (coeff d₀ (ts f)) = coeff (Finsupp.equivMapDomain (finCongr e) d') (A.c.tor.τ (L.incl f))
    rw [inclusion_coeff_eq_coeff_of_map_eq L hts, hdd]
  rw [key]
  have hM' : Rd.ρs ⟨f, hfξ⟩ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L.toDiscreteSubfieldOver Rd.KT) s₀) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow as d)) (Fm.toFunctionFieldForm.restrictSubalgebra R'') := by
    rw [hRR]; exact hM
  have := hkM R'' hR'' _ hM' d'
  rw [hRR] at this
  exact this

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
