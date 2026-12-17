import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationIdealExistence
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogSmoothChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.WeightedCenterIdeal
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.MinorsIdealGeneration
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.NormalizedClosureProperties
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ClosureIdealCoherence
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
import Mathlib
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalGenerators
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GeneratedOnChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RadicalsOfSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MinorsIdealStability
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem pull_eq_span_of_eq_span_on_spec (hB : SpecLocalizationProperties vk) (hId : IdealSheafProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J : IdealSheaf vk K}
    {B : Subalgebra vk.integer K} (hBW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B ⊆ W) {S : Set K} (hg : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B, J R = span R S)
    {T : Subalgebra vk.integer K} (hT : IsLocalSubalgebra T) (hBT : B ≤ T) : pullback W J T = span T S := by
  obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hB.centre hT hBT
  rw [hId.pull_at hW (hBW hR) hT hdom, hg R hR, Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators.span_span_of_le hdom.1]
end
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def uniformizerInteger (L₀ : DiscreteSubfield g) : L₀.valuation.integer := ⟨L₀.subfieldUniformizer, (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := L₀.valuation)).le⟩

theorem uniformizerInField_eq_algebraMap (L₀ : DiscreteSubfield g) (Ks : Type u) [Field Ks] [Algebra L₀.E Ks] : uniformizerInField L₀ Ks = algebraMap L₀.valuation.integer Ks (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerInteger L₀) := rfl

theorem uniformizerInField_mem (L₀ : DiscreteSubfield g) {Ks : Type u} [Field Ks] [Algebra L₀.E Ks] (R : Subalgebra L₀.valuation.integer Ks) : uniformizerInField L₀ Ks ∈ R := by
  rw [uniformizerInField_eq_algebraMap]; exact R.algebraMap_mem _

theorem uniformizerInField_ne_zero (L₀ : DiscreteSubfield g) (Ks : Type u) [Field Ks] [Algebra L₀.E Ks] : uniformizerInField L₀ Ks ≠ 0 :=
  (map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := L₀.valuation))

theorem map_uniformizerInField (L₀ : DiscreteSubfield g) {Ks ResField : Type u} [Field Ks] [Algebra L₀.E Ks] [Field ResField] [Algebra L₀.E ResField]
    {ξ : Subalgebra L₀.valuation.integer Ks} (ρ : ξ →ₐ[L₀.valuation.integer] ResField) : ρ ⟨uniformizerInField L₀ Ks, uniformizerInField_mem L₀ ξ⟩ = uniformizerInField L₀ ResField := by
  have : (⟨uniformizerInField L₀ Ks, uniformizerInField_mem L₀ ξ⟩ : ξ) = algebraMap L₀.valuation.integer ξ (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerInteger L₀) := Subtype.ext rfl
  rw [this, AlgHom.commutes]; rfl

theorem isLogSmoothAt_mono (L₀ : DiscreteSubfield g) {Ks : Type u} [Field Ks] [Algebra L₀.E Ks] {X₁ X₂ : ModelSpace L₀.valuation Ks} (h : X₁ ⊆ X₂)
    {S : Subalgebra L₀.valuation.integer Ks} (hS : IsLogSmoothAt L₀ X₁ S) : IsLogSmoothAt L₀ X₂ S := by
  obtain ⟨A, hA, hSA, hAX⟩ := hS; exact ⟨A, hA, hSA, hAX.trans h⟩

theorem mul_mem_idealMul (L₀ : DiscreteSubfield g) {Kx : Type u} [Field Kx] [Algebra L₀.E Kx] {I J : IdealSheaf L₀.valuation Kx} {R : Subalgebra L₀.valuation.integer Kx} {a b : Kx}
    (ha : a ∈ I R) (hb : b ∈ J R) : a * b ∈ idealMul I J R := Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem pow_mem_idealPow (L₀ : DiscreteSubfield g) {Kx : Type u} [Field Kx] [Algebra L₀.E Kx] {I : IdealSheaf L₀.valuation Kx} {R : Subalgebra L₀.valuation.integer Kx} {a : Kx}
    (ha : a ∈ I R) (n : ℕ) : a ^ n ∈ idealPow I n R := Submodule.pow_mem_pow (Submodule.span R (I R)) (Submodule.subset_span ha) n

theorem mem_idealAdd_of_mem_right (L₀ : DiscreteSubfield g) {Kx : Type u} [Field Kx] [Algebra L₀.E Kx] {I J : IdealSheaf L₀.valuation Kx} {R : Subalgebra L₀.valuation.integer Kx} {b : Kx}
    (hb : b ∈ J R) : b ∈ idealAdd I J R := Submodule.subset_span (Or.inr hb)

theorem uniformizerInField_mem_uniformizerIdeal (L₀ : DiscreteSubfield g) (Kx : Type u) [Field Kx] [Algebra L₀.E Kx] (R : Subalgebra L₀.valuation.integer Kx) : uniformizerInField L₀ Kx ∈ _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L₀ Kx R :=
  Submodule.subset_span (Set.mem_singleton _)

theorem isCoherentIdealSheaf_uniformizerIdeal (L₀ : DiscreteSubfield g) {Kx : Type u} [Field Kx] [Algebra L₀.E Kx] (W : ModelSpace L₀.valuation Kx) : IsCoherentIdealSheaf W (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L₀ Kx) :=
  fun A _ _ => ⟨{uniformizerInField L₀ Kx}, Set.finite_singleton _, Set.singleton_subset_iff.2 (uniformizerInField_mem L₀ A),
    ⟨_, rfl, uniformizerInField_ne_zero L₀ Kx⟩, fun _ _ => rfl⟩
end

theorem horizontalDilatation_of_logSmoothBlowupOnAffineChart {kk : Type u} [Field kk] (g : RankOneBase kk)
    (hI : ∀ (L₀ : DiscreteSubfield g) (K : Type u) [Field K] [Algebra L₀.E K], Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation K → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation (RatFunc K) → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties L₀.valuation K)
    (hN : ∀ (L₀ : DiscreteSubfield g) (K : Type u) [Field K] [Algebra L₀.E K], Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation K → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation (RatFunc K) → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L₀.valuation K)
    (hRB : NormalizedClosurePropertiesAtLevel g) (hC : LogSmoothBlowupOnAffineChart g) (hH : LogSmoothChartInGenericFiber g) : HorizontalDilatation g := by
  classical
  intro L₀ Ks ResField _ _ _ _ Y ξ c ρ y 𝔞 hY hξY hne hhor hc0 hρ hy hlgY hcut ha hapow hprin hlgT hnfS hnftS hnfT hnftT
  have hB : SpecLocalizationProperties L₀.valuation := specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L₀)
  have hV : VarietyProperties L₀.valuation := varietyProperties_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L₀)
  have hId : IdealSheafProperties L₀.valuation := idealSheafProperties_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L₀)
  have hIc := hI L₀ ResField hnfT hnftT
  have hNbT := hN L₀ ResField hnfT hnftT
  have hNbS := hN L₀ Ks hnfS hnftS
  have hRBL := hRB L₀ Ks ResField hnfT
  have RB := hRBL Y ξ ρ hY hξY hρ
  have hTv : IsSeparatedVariety (restrictedSpace Y ρ) := RB.1
  have hcl : IsCoherentIdealSheaf Y (closureIdeal ξ) := isCoherentIdealSheaf_closureIdeal_over_subfield L₀ hY hξY hne
  set φ : ξ := ⟨uniformizerInField L₀ Ks, uniformizerInField_mem L₀ ξ⟩ with hφdef
  have hρφ : ρ φ = uniformizerInField L₀ ResField := map_uniformizerInField L₀ ρ
  have h𝔟 : ∀ s d, IsCoherentIdealSheaf (restrictedSpace Y ρ) (idealMul (idealPow (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L₀ ResField) s) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow 𝔞 d))) := fun s d =>
    (hId.ops ((hId.ops (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isCoherentIdealSheaf_uniformizerIdeal L₀ _) (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isCoherentIdealSheaf_uniformizerIdeal L₀ _)).2.2.1 s) (hIc.idl ((hId.ops ha ha).2.2.1 d))).1
  have hJ0 : ∀ s d, IsCoherentIdealSheaf Y (pullbackIntegralClosureIdeal L₀ Y ρ 𝔞 s d) := fun s d => (RB.2.2.2.2.2 _ (h𝔟 s d)).1
  have hJ : ∀ s d e, IsCoherentIdealSheaf Y (dilatationIdeal L₀ Y ρ 𝔞 s d e) := fun s d e =>
    (hId.ops (hJ0 s d) (hId.ops (hId.ops ((hId.ops (hJ0 s d) (hJ0 s d)).2.2.1 e) hcl).1
      ((hId.ops (hJ0 s d) (hJ0 s d)).2.2.1 (3 * e))).2.1).1
  have hJeq : ∀ s d e, dilatationIdeal L₀ Y ρ 𝔞 s d e = weightedCenterIdeal (pullbackIntegralClosureIdeal L₀ Y ρ 𝔞 s d) zeroIdeal (closureIdeal ξ) e (2 * e) := fun s d e =>
    funext fun R => idealMul_idealAdd_eq_weightedCenterIdeal_zeroIdeal _ _ e R
  obtain ⟨n₀, hn₀⟩ := hapow
  have hJ0pow : ∀ s d, ∀ S ∈ Y, uniformizerInField L₀ Ks ^ (s + n₀ * d) ∈ pullbackIntegralClosureIdeal L₀ Y ρ 𝔞 s d S := by
    intro s d S _
    refine ⟨pow_mem (uniformizerInField_mem L₀ S) _, fun h R' hR' _ => ?_⟩
    have e1 : ρ ⟨uniformizerInField L₀ Ks ^ (s + n₀ * d), h⟩ = uniformizerInField L₀ ResField ^ s * (uniformizerInField L₀ ResField ^ n₀) ^ d := by
      have : (⟨uniformizerInField L₀ Ks ^ (s + n₀ * d), h⟩ : ξ) = φ ^ (s + n₀ * d) := Subtype.ext (by simp [hφdef])
      rw [this, map_pow, hρφ, pow_add, pow_mul]
    rw [e1]
    have hb : (uniformizerInField L₀ ResField ^ n₀) ^ d ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow 𝔞 d) R' :=
      hIc.span.2.2.1 (Submodule.subset_span (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.pow_mem_idealPow L₀ (hn₀ R' hR') d))
    exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mul_mem_idealMul L₀ (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.pow_mem_idealPow L₀ (uniformizerInField_mem_uniformizerIdeal L₀ ResField R') s) hb
  have hJ0one : ∀ s d, ∀ S ∈ Y, IsUnitIn S (uniformizerInField L₀ Ks) → (1 : Ks) ∈ pullbackIntegralClosureIdeal L₀ Y ρ 𝔞 s d S := by
    intro s d S _ hU
    refine ⟨S.one_mem, fun h R' hR' hb => ?_⟩
    have e1 : (⟨1, h⟩ : ξ) = 1 := rfl
    rw [e1, map_one]
    have hiS : (uniformizerInField L₀ Ks)⁻¹ ∈ ξ := hb.2.1 hU.2.2
    have hinv : (uniformizerInField L₀ ResField)⁻¹ ∈ R' := by
      have hm : ρ ⟨(uniformizerInField L₀ Ks)⁻¹, hiS⟩ ∈ residueImage ρ S := Subalgebra.mem_map.2 ⟨⟨_, hiS⟩, hU.2.2, rfl⟩
      have e2 : ρ ⟨(uniformizerInField L₀ Ks)⁻¹, hiS⟩ = (uniformizerInField L₀ ResField)⁻¹ := by
        have h1 : ρ ⟨(uniformizerInField L₀ Ks)⁻¹, hiS⟩ * ρ φ = 1 := by
          rw [← map_mul]
          have : (⟨(uniformizerInField L₀ Ks)⁻¹, hiS⟩ : ξ) * φ = 1 := Subtype.ext (inv_mul_cancel₀ (uniformizerInField_ne_zero L₀ Ks))
          rw [this, map_one]
        rw [hρφ] at h1; exact eq_inv_of_mul_eq_one_left h1
      rw [← e2]; exact hb.2.2.1 hm
    have h1a : (1 : ResField) ∈ idealPow 𝔞 d R' := by
      have hp : (uniformizerInField L₀ ResField ^ n₀) ^ d ∈ idealPow 𝔞 d R' := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.pow_mem_idealPow L₀ (hn₀ R' hR') d
      have : (1 : ResField) = (⟨((uniformizerInField L₀ ResField)⁻¹ ^ n₀) ^ d, pow_mem (pow_mem hinv _) _⟩ : R') • (uniformizerInField L₀ ResField ^ n₀) ^ d := by
        show (1 : ResField) = ((uniformizerInField L₀ ResField)⁻¹ ^ n₀) ^ d * (uniformizerInField L₀ ResField ^ n₀) ^ d
        rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ (uniformizerInField_ne_zero L₀ ResField), one_pow, one_pow]
      rw [this]; exact Submodule.smul_mem _ _ hp
    have hb' : ((uniformizerInField L₀ ResField)⁻¹) ^ s ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow 𝔞 d) R' := by
      refine hIc.span.2.2.1 ?_
      have : ((uniformizerInField L₀ ResField)⁻¹) ^ s = (⟨((uniformizerInField L₀ ResField)⁻¹) ^ s, pow_mem hinv _⟩ : R') • (1 : ResField) := by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span h1a)
    have e3 : (1 : ResField) = uniformizerInField L₀ ResField ^ s * ((uniformizerInField L₀ ResField)⁻¹) ^ s := by
      rw [← mul_pow, mul_inv_cancel₀ (uniformizerInField_ne_zero L₀ ResField), one_pow]
    rw [e3]
    exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mul_mem_idealMul L₀ (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.pow_mem_idealPow L₀ (uniformizerInField_mem_uniformizerIdeal L₀ ResField R') s) hb'
  have hJone : ∀ s d e, ∀ S ∈ Y, IsUnitIn S (uniformizerInField L₀ Ks) → (1 : Ks) ∈ dilatationIdeal L₀ Y ρ 𝔞 s d e S := by
    intro s d e S hS hU
    have h1 := hJ0one s d S hS hU
    have h2 : (1 : Ks) ∈ idealPow (pullbackIntegralClosureIdeal L₀ Y ρ 𝔞 s d) (3 * e) S := by
      have := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.pow_mem_idealPow L₀ h1 (3 * e); rwa [one_pow] at this
    have := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mul_mem_idealMul L₀ h1 (mem_idealAdd_of_mem_right L₀ (I := idealMul (idealPow (pullbackIntegralClosureIdeal L₀ Y ρ 𝔞 s d) e) (closureIdeal ξ)) h2)
    rwa [mul_one] at this
  have hJpow : ∀ s d e, ∀ S ∈ Y, uniformizerInField L₀ Ks ^ ((s + n₀ * d) * (3 * e + 1)) ∈ dilatationIdeal L₀ Y ρ 𝔞 s d e S := by
    intro s d e S hS
    have h1 := hJ0pow s d S hS
    have e1 : uniformizerInField L₀ Ks ^ ((s + n₀ * d) * (3 * e + 1)) = uniformizerInField L₀ Ks ^ (s + n₀ * d) * (uniformizerInField L₀ Ks ^ (s + n₀ * d)) ^ (3 * e) := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [e1]
    exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mul_mem_idealMul L₀ h1 (mem_idealAdd_of_mem_right L₀ (I := idealMul (idealPow (pullbackIntegralClosureIdeal L₀ Y ρ 𝔞 s d) e) (closureIdeal ξ)) (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.pow_mem_idealPow L₀ h1 (3 * e)))
  set Tt := normalizedBlowup (restrictedSpace Y ρ) 𝔞 with hTt
  have hTtv : IsSeparatedVariety Tt := (hNbT.var hTv ha).1
  let Ulg : Subalgebra L₀.valuation.integer ResField → ModelSpace L₀.valuation ResField := fun A =>
    if IsLogSmoothChart L₀ A ∧ spec A ⊆ Tt then spec A else ∅
  have hUlg : ∀ A, IsOpenSubspace (Ulg A) Tt := by
    intro A
    show IsOpenSubspace (if IsLogSmoothChart L₀ A ∧ spec A ⊆ Tt then spec A else ∅) Tt
    split_ifs with hg
    · exact ⟨hg.2, fun R hR => ⟨A, hg.1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1, hR, le_rfl⟩⟩
    · exact ⟨Set.empty_subset _, fun R hR => absurd hR (Set.notMem_empty R)⟩
  obtain ⟨sc, hscf, hsc⟩ := hV.subcover Ulg hTtv hUlg
  let 𝒜 : Set (Subalgebra L₀.valuation.integer ResField) := {A | A ∈ sc ∧ IsLogSmoothChart L₀ A ∧ spec A ⊆ Tt}
  have h𝒜f : 𝒜.Finite := hscf.subset fun A hA => hA.1
  have h𝒜cov : ∀ T ∈ Tt, uniformizerInField L₀ ResField ∈ nonunitsIn T → ∃ A ∈ 𝒜, T ∈ spec A := by
    intro T hT hv
    obtain ⟨A, hAlg, hTA, hATt⟩ := (isLogSmoothAt_iff_exists_isLogSmoothChart _ _ _).1 (hlgT T hT hv)
    have hmem : T ∈ ⋃ i, Ulg i := Set.mem_iUnion.2 ⟨A, by
      show T ∈ (if IsLogSmoothChart L₀ A ∧ spec A ⊆ Tt then spec A else ∅); rw [if_pos ⟨hAlg, hATt⟩]; exact hTA⟩
    rw [hsc] at hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
    obtain ⟨his, hTi⟩ := Set.mem_iUnion.1 hi
    have h' : T ∈ (if IsLogSmoothChart L₀ i ∧ spec i ⊆ Tt then spec i else ∅) := hTi
    by_cases hg : IsLogSmoothChart L₀ i ∧ spec i ⊆ Tt
    · rw [if_pos hg] at h'; exact ⟨i, ⟨his, hg⟩, h'⟩
    · rw [if_neg hg] at h'; exact absurd h' (Set.notMem_empty T)
  let Good : Subalgebra L₀.valuation.integer Ks → Prop := fun O => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O ∧ spec O ⊆ Y ∧ O ≤ ξ
  let U : Option (Subalgebra L₀.valuation.integer Ks) → ModelSpace L₀.valuation Ks := fun i => match i with
    | none => {R ∈ Y | ¬ R ≤ ξ}
    | some O => if Good O then spec O else ∅
  have hUo : ∀ i, IsOpenSubspace (U i) Y := by
    rintro (_ | O)
    · exact (hId.closure hY hξY hne).2
    · show IsOpenSubspace (if Good O then spec O else ∅) Y
      split_ifs with hg
      · exact ⟨hg.2.1, fun R hR => ⟨O, hg.1, hR, le_rfl⟩⟩
      · exact ⟨Set.empty_subset _, fun R hR => absurd hR (Set.notMem_empty R)⟩
  obtain ⟨sc2, hsc2f, hsc2⟩ := hV.subcover U hY hUo
  let G : Set (Subalgebra L₀.valuation.integer Ks) := {O | some O ∈ sc2 ∧ Good O}
  have hGf : G.Finite := (hsc2f.preimage (Option.some_injective _).injOn).subset (fun O hO => hO.1)
  have hcov : ∀ R ∈ Y, R ≤ ξ → ∃ O ∈ G, R ∈ spec O := by
    intro R hRY hRξ
    obtain ⟨A, hA, hRA, hAY⟩ := hV.pt hY hRY
    have hgA : Good A := ⟨hA, hAY, (le_of_mem_spec hRA).trans hRξ⟩
    have hmem : R ∈ ⋃ i, U i := Set.mem_iUnion.2 ⟨some A, by
      show R ∈ (if Good A then spec A else ∅); rw [if_pos hgA]; exact hRA⟩
    rw [hsc2] at hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
    obtain ⟨his, hRi⟩ := Set.mem_iUnion.1 hi
    rcases i with _ | O'
    · exact absurd hRξ hRi.2
    · have h' : R ∈ (if Good O' then spec O' else ∅) := hRi
      by_cases hg : Good O'
      · rw [if_pos hg] at h'; exact ⟨O', ⟨his, hg⟩, h'⟩
      · rw [if_neg hg] at h'; exact absurd h' (Set.notMem_empty R)
  have hstep : ∀ O ∈ G, ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀,
      ∀ R' ∈ normalizedBlowup Y (dilatationIdeal L₀ Y ρ 𝔞 s d e), O ≤ R' → R' ≤ ξ → uniformizerInField L₀ Ks ∈ nonunitsIn R' → IsLogSmoothAt L₀ (normalizedBlowup Y (dilatationIdeal L₀ Y ρ 𝔞 s d e)) R' := by
    rintro O ⟨-, hO, hOY, hOξ⟩
    obtain ⟨hξO, hNc, hNspec, -⟩ := RB.2.2.2.1 O hO hOY hOξ
    have hSpecNormalization : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) ⊆ restrictedSpace Y ρ := fun R' hR' => ((hNspec R').1 hR').1
    obtain ⟨S, hSf, hSN, -, haS⟩ := ha _ hNc hSpecNormalization
    have hπN : ∀ R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)), _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L₀ ResField R' = span R' {ρ φ} := fun R' _ => by rw [hρφ]; rfl
    have hrad : ρ φ ∈ radical (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S := by
      refine mem_radical_of_forall_mem_spec hB hSN fun R' hR' => ?_
      rw [← haS R' hR', hρφ]
      exact ⟨uniformizerInField_mem L₀ R', n₀, Submodule.subset_span (hn₀ R' (hSpecNormalization hR'))⟩
    have hbl : ∀ a₀ ∈ S, a₀ ≠ 0 → ∀ T ∈ spec (normalizedBlowupChart (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S a₀),
        T ∈ Tt ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O) ≤ T ∧ IsLocalSubalgebra T := fun a₀ ha₀ hne T hT =>
      ⟨((hNbT.charts hTv hSpecNormalization ⟨hSN, haS⟩).2 ⟨a₀, ha₀, hne, hT⟩).1,
        ((hNbT.charts hTv hSpecNormalization ⟨hSN, haS⟩).2 ⟨a₀, ha₀, hne, hT⟩).2, (hB.spec_iff.1 hT).1⟩
    have hcovO : ∀ a₀ ∈ S, a₀ ≠ 0 → ∀ T ∈ spec (normalizedBlowupChart (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S a₀), ρ φ ∈ nonunitsIn T → ∃ A ∈ 𝒜, T ∈ spec A :=
      fun a₀ ha₀ hne T hT hv => h𝒜cov T (hbl a₀ ha₀ hne T hT).1 (hρφ ▸ hv)
    obtain ⟨hdg, x, hx, hx0⟩ := Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators.minorsIdeal_isGeneratedOn_mulInvSpan_conormalMinors hB hId hRBL hY hξY hρ hy hcl hO hOY hOξ
    have hdel : ∀ a₀ ∈ S, a₀ ≠ 0 → ∀ T ∈ spec (normalizedBlowupChart (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S a₀),
        ∃ g', g' ≠ 0 ∧ span T (mulInvSpan (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))) = span T {g'} := by
      intro a₀ ha₀ hne T hT
      obtain ⟨hTn, hNT', hTl⟩ := hbl a₀ ha₀ hne T hT
      obtain ⟨g', hg'⟩ := hprin T hTn
      have e := pull_eq_span_of_eq_span_on_spec hB hId hTv hSpecNormalization hdg.2 hTl hNT'
      refine ⟨g', ?_, e.symm.trans hg'⟩
      rintro rfl
      have : x ∈ span T (mulInvSpan (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))) := Submodule.subset_span hx
      rw [e.symm.trans hg'] at this; exact hx0 (eq_zero_of_mem_span_zero this)
    have hcutO : ∀ R ∈ spec O, R ≤ ξ → IsUnitIn R (φ : Ks) → Desingularization.SemistableReduction.LevelIdeals.IsEtaleCutAt (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L₀ Ks) Set.univ ξ R c := fun R hR hRξ hU =>
      Desingularization.SemistableReduction.LevelIdeals.IsEtaleCutAt.univ (hcut R (hOY hR) hRξ hU)
    obtain ⟨s₀, d₀, H⟩ := hC L₀ Ks ResField O ξ ρ c y φ S 𝒜 hO hξO hρ rfl hhor hcutO hSf hSN hrad h𝒜f
      (fun A hA => hA.2.1) hcovO hy hdel hnfS hnftS hnfT hnftT
    refine ⟨s₀, d₀, fun s hs d hd => ?_⟩
    obtain ⟨e₀, He⟩ := H s hs d hd
    refine ⟨e₀, fun e he R' hR'n hOR' hR'ξ hv => ?_⟩
    have gpre := Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators.preimageIdeal_isGeneratedOn_preimageChartIntegralClosure hB hIc hRBL hY hξY hρ (h𝔟 s d) hO hOY hOξ φ (by rw [hρφ]; exact uniformizerInField_ne_zero L₀ ResField) hπN haS
    have gcl : IsGeneratedOnChart O (closureIdeal ξ) (closureIdeal ξ) := closureIdeal_isGeneratedOn hId hcl hO hOY hOξ hξO
    have gJ := isGeneratedOn_of_isGeneratedOnChart (isGeneratedOnChart_weightedCenterIdeal (isGeneratedOnChart_of_isGeneratedOn gpre) (isGeneratedOnChart_zeroIdeal O) gcl e (2 * e))
    rw [hJeq] at hR'n ⊢
    obtain ⟨g', hgJ, hg0, hRg⟩ := (hNbS.charts hY hOY gJ).1 ⟨hR'n, hOR'⟩
    have hsub : spec (normalizedBlowupChart O (weightedCenterIdeal (fun _ => preimageChartIntegralClosure O ρ φ S s d) (fun _ => Set.range (Fin.elim0 : Fin 0 → Ks)) (closureIdeal ξ) e (2 * e) O) g') ⊆
        normalizedBlowup Y (weightedCenterIdeal (pullbackIntegralClosureIdeal L₀ Y ρ 𝔞 s d) zeroIdeal (closureIdeal ξ) e (2 * e)) := fun R'' hR'' =>
      ((hNbS.charts hY hOY gJ).2 ⟨g', hgJ, hg0, hR''⟩).1
    exact isLogSmoothAt_mono L₀ hsub (He e he g' hg0 R' hgJ hRg hR'ξ hv)
  choose! s₀ d₀ hsd using hstep
  have he : ∀ O ∈ G, ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ R' ∈ normalizedBlowup Y (dilatationIdeal L₀ Y ρ 𝔞 (hGf.toFinset.sup s₀) (hGf.toFinset.sup d₀) e),
      O ≤ R' → R' ≤ ξ → uniformizerInField L₀ Ks ∈ nonunitsIn R' →
        IsLogSmoothAt L₀ (normalizedBlowup Y (dilatationIdeal L₀ Y ρ 𝔞 (hGf.toFinset.sup s₀) (hGf.toFinset.sup d₀) e)) R' := fun O hO =>
    hsd O hO _ (Finset.le_sup (f := s₀) (hGf.mem_toFinset.2 hO)) _ (Finset.le_sup (f := d₀) (hGf.mem_toFinset.2 hO))
  choose! e₀ he₀ using he
  set s := hGf.toFinset.sup s₀
  set d := hGf.toFinset.sup d₀
  set e := hGf.toFinset.sup e₀
  refine ⟨s, d, e, hJ s d e, ⟨(s + n₀ * d) * (3 * e + 1), hJpow s d e⟩, hJone s d e, fun R' hR'n hR'ξ => ?_⟩
  obtain ⟨R0, hR0Y, j, -, -, affineChart, -, -, hdom⟩ := id hR'n
  by_cases hv : uniformizerInField L₀ Ks ∈ nonunitsIn R'
  · obtain ⟨O, hOG, hR0O⟩ := hcov R0 hR0Y (hdom.1.trans hR'ξ)
    exact he₀ O hOG e (Finset.le_sup (f := e₀) (hGf.mem_toFinset.2 hOG)) R' hR'n ((le_of_mem_spec hR0O).trans hdom.1) hR'ξ hv
  · have hU' : IsUnitIn R' (uniformizerInField L₀ Ks) := by
      by_contra hc; exact hv ⟨uniformizerInField_mem L₀ R', hc⟩
    have hU0 : IsUnitIn R0 (uniformizerInField L₀ Ks) := by
      by_contra hc; exact hv (hdom.2 ⟨uniformizerInField_mem L₀ R0, hc⟩)
    have hopen : IsOpenSubspace Y Y := ⟨subset_rfl, fun _ hR => hV.pt hY hR⟩
    have hprinc : ∀ R ∈ Y, IsUnitIn R (uniformizerInField L₀ Ks) → dilatationIdeal L₀ Y ρ 𝔞 s d e R = span R {1} := fun R hR hU =>
      eq_span_one_of_one_mem (hId.at_pt hopen (hJ s d e) hR).1 (hId.at_pt hopen (hJ s d e) hR).2.1 (hJone s d e R hR hU)
    obtain ⟨a, ha1, -, hR'b⟩ := (hNbS.at_pt hY (hJ s d e) hR0Y (hprinc R0 hR0Y hU0)).1 ⟨hR'n, hdom.1⟩
    rw [Set.mem_singleton_iff.1 ha1] at hR'b
    have hnorm : IsNormal R0 := by
      obtain ⟨A, hA, hRA, -⟩ := hV.pt hY hR0Y
      exact (hB.pt ⟨A, hA, hRA⟩).2.1
    have hblc : normalizedBlowupChart R0 {1} 1 = R0 := by
      have e1 : Algebra.adjoin L₀.valuation.integer ((R0 : Set Ks) ∪ (fun f => f / 1) '' {1}) = R0 := by
        apply le_antisymm
        · rw [Algebra.adjoin_le_iff]
          rintro x (hx | ⟨f, hf, rfl⟩)
          · exact hx
          · have hf1 : f = 1 := hf
            subst hf1; show (1 : Ks) / 1 ∈ (R0 : Set Ks); rw [div_one]; exact R0.one_mem
        · exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
      show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization _ = R0
      rw [e1]
      apply le_antisymm
      · rw [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization, Algebra.adjoin_le_iff]; exact fun x hx => hnorm x hx
      · exact le_normalization R0
    rw [hblc] at hR'b
    have hR'Y : R' ∈ Y := ((hV.gen hY hR0Y).1 hR'b).1
    obtain ⟨A', hA', hR'A', hA'Y, hinv⟩ := hH L₀ Ks Y R' (hlgY R' hR'Y hU') hU'
    refine ⟨A', hA', hR'A', fun R'' hR'' => ?_⟩
    have hR''Y := hA'Y hR''
    have hU'' : IsUnitIn R'' (uniformizerInField L₀ Ks) := ⟨uniformizerInField_mem L₀ R'', uniformizerInField_ne_zero L₀ Ks, le_of_mem_spec hR'' hinv⟩
    exact (hNbS.of_princ hY (hJ s d e) hR''Y).2 ⟨1, hprinc R'' hR''Y hU''⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
