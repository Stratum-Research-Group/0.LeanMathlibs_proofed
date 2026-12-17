import Desingularization.SemistableReduction.ResidueCharP.Dilatations.Separation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NormalizedBlowupLogSmoothness
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.NormalizedBlowupLevelModel
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodBlowupAtEveryLevel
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
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodMonomialBlowup
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodNormalizedBlowup
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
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
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K]

private theorem isLogChartPoint_of_subset (L : FunctionFieldForm g K) {X Y : ModelSpace L.valuation L.FormField} {S : Subalgebra L.valuation.integer L.FormField}
    (h : IsLogChartPoint L X S) (hXY : X ⊆ Y) : IsLogChartPoint L Y S := by
  obtain ⟨A', h1, h2, h3⟩ := h
  exact ⟨A', h1, h2, h3.trans hXY⟩

private theorem uniformizerForm_mem_integerSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ S :=
  S.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)

private theorem mem_span_one_of_mem (L : FunctionFieldForm g K) {S : Subalgebra L.valuation.integer L.FormField} {x : L.FormField} (hx : x ∈ S) :
    x ∈ span S {(1 : L.FormField)} := by
  show x ∈ Submodule.span S {(1 : L.FormField)}
  refine Submodule.mem_span_singleton.mpr ⟨⟨x, hx⟩, ?_⟩
  show x * 1 = x
  exact mul_one x

private theorem one_mem_monomials (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : (1 : L.FormField) ∈ monomials L.uniformizerIdeal S := by
  refine ⟨S.one_mem, one_ne_zero, ?_⟩
  intro x hx
  have hx' : x ∈ Submodule.span S {L.uniformizerForm} := hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx'
  have hm : a • L.uniformizerForm ∈ S := by
    show (a : L.FormField) * L.uniformizerForm ∈ S
    exact S.mul_mem a.2 (uniformizerForm_mem_integerSubalgebra L S)
  exact ⟨hm, 1, by rw [pow_one]; exact mem_span_one_of_mem L hm⟩

private theorem eq_span_one_of_one_mem (L : FunctionFieldForm g K) {S : Subalgebra L.valuation.integer L.FormField} {I : Set L.FormField} (hsub : I ⊆ S)
    (hsp : span S I = I) (h1 : (1 : L.FormField) ∈ I) : I = span S {(1 : L.FormField)} := by
  apply Set.Subset.antisymm
  · intro x hx
    exact mem_span_one_of_mem L (hsub hx)
  · intro x hx
    rw [← hsp]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr h1) hx

private theorem isMonomialAt_of_one_mem (L : FunctionFieldForm g K) {J : IdealSheaf L.valuation L.FormField} {S : Subalgebra L.valuation.integer L.FormField} (hsub : J S ⊆ S)
    (hsp : span S (J S) = J S) (h1 : (1 : L.FormField) ∈ J S) : IsMonomialAt L J S := by
  show J S = span S (J S ∩ monomials L.uniformizerIdeal S)
  apply Set.Subset.antisymm
  · intro x hx
    have h := mem_span_one_of_mem L (hsub hx)
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr
      (show (1 : L.FormField) ∈ J S ∩ monomials L.uniformizerIdeal S from ⟨h1, one_mem_monomials L S⟩)) h
  · intro x hx
    rw [← hsp]
    exact Submodule.span_mono Set.inter_subset_left hx

private theorem isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup (L : FunctionFieldForm g K) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) {W : ModelSpace L.valuation L.FormField} {J : IdealSheaf L.valuation L.FormField}
    {S : Subalgebra L.valuation.integer L.FormField} (h : S ∈ normalizedBlowup W J) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S ∧ ∃ R ∈ W, Dominates S R := by
  obtain ⟨R, hR, j, -, -, A', -, hsp, hd⟩ := h
  exact ⟨(hB.spec_iff.1 hsp).1, R, hR, hd⟩

end

theorem dilatationAfterSeparation_of_normalizedBlowupLogSmooth (hT : NormalizedBlowupIsLevelModelEverywhere g) (hBl : NormalizedBlowupLogSmooth g) (hCU : CloseUpMonomialAtLogChartPoints.{u})
    (hN : NormalizedBlowupAtEveryLevel g) : DilatationAfterSeparation g := by
  intro A L φs hL hG D ξ 𝔰₂ Ap Am σ J hS hJ
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation := varietyProperties_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation := idealSheafProperties_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties L.valuation := extendByClosureProperties_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hNb : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField := hN L
  have hX0v : IsSeparatedVariety (L.formSpace A.variety) := hL.var
  have h𝔰i : IsCoherentIdealSheaf (L.formSpace A.variety) 𝔰₂ := hS.gmod.mod.idl
  have hX2v : IsSeparatedVariety (levelModel A L 𝔰₂) := (hNb.var hX0v h𝔰i).1
  have hApO : IsOpenSubspace Ap (levelModel A L 𝔰₂) := hS.setV.op
  have hApv : IsSeparatedVariety Ap := hV.openVar L.FormField Ap (levelModel A L 𝔰₂) hX2v hApO ⟨ξ, hS.setV.memY⟩
  obtain ⟨hJci, hJc, -, -⟩ := hCG hX2v hApv hJ.idl
  obtain ⟨𝔰', d, hm', hN', -, -, hpull⟩ := hT A L 𝔰₂ hL hS.gmod.mod Ap J hApO hJ.idl hJ.pow hJ.sst
  have hApS : IsOpenSubspace Ap Ap := ⟨subset_rfl, fun R h => hV.pt hApv h⟩
  have hX0S : IsOpenSubspace (L.formSpace A.variety) (L.formSpace A.variety) := ⟨subset_rfl, fun R h => hV.pt hX0v h⟩
  refine ⟨𝔰', ⟨hm', ?_, ?_⟩, ?_⟩
  · intro S hSG
    have h1s : (1 : L.FormField) ∈ 𝔰₂ S := hS.gmod.one S hSG
    obtain ⟨hsub, hsp, -⟩ := hI.at_pt hX0S h𝔰i hSG.1
    have hS2 : S ∈ levelModel A L 𝔰₂ := (hNb.of_princ hX0v h𝔰i hSG.1).2 ⟨1, eq_span_one_of_one_mem L hsub hsp h1s⟩
    rw [← hI.pull_self hX0v hm'.idl hSG.1, hpull S hS2]
    have hp : (1 : L.FormField) ∈ idealPow (pullback (L.formSpace A.variety) 𝔰₂) d S := by
      have h1 : (1 : L.FormField) ∈ Submodule.span S (pullback (L.formSpace A.variety) 𝔰₂ S) := by
        apply Submodule.subset_span
        rw [hI.pull_self hX0v h𝔰i hSG.1]
        exact h1s
      have := Submodule.pow_mem_pow _ h1 d
      rw [one_pow] at this
      exact this
    have hc : (1 : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom Ap J S := by
      refine ⟨S.one_mem, fun R' hR' hle => ?_⟩
      have hsp' : R' ∈ spec S := (hV.gen hX2v hS2).2 ⟨hApO.1 hR', hle⟩
      have hR'0 : R' ∈ L.formSpace A.variety := ((hV.gen hX0v hSG.1).1 hsp').1
      apply hJ.one R' hR'
      apply Submodule.subset_span
      refine ⟨R', hR'0, ⟨le_rfl, subset_rfl⟩, ?_⟩
      rw [hI.gen hX0v hG.mod.idl hSG.1 hR'0 hle]
      exact Submodule.subset_span hSG.2
    exact Submodule.subset_span ⟨1, hp, 1, hc, (one_mul 1).symm⟩
  · intro S hS'
    rw [hN'] at hS'
    obtain ⟨hlocS, R, hR, hdSR⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup L hB hS'
    obtain ⟨hlocR, R0, hR0, hdRR0⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup L hB hR
    obtain ⟨g0, hg⟩ := hS.gmod.pr R hR
    refine ⟨g0, ?_⟩
    have hdS0 : Dominates S R0 := ⟨hdRR0.1.trans hdSR.1, hdRR0.2.trans hdSR.2⟩
    rw [hI.pull_at hX0v hR0 hlocS hdS0]
    rw [hI.pull_at hX0v hR0 hlocR hdRR0] at hg
    rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.span_span_of_le hdSR.1 (φs R0), hg, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.span_span_of_le hdSR.1]
  · have hpow : ContainsUniformizerPow L (levelModel A L 𝔰₂) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom Ap J) := by
      obtain ⟨n, hn⟩ := hJ.pow
      exact ⟨n, fun R _ => ⟨R.pow_mem (uniformizerForm_mem_integerSubalgebra L R) n, fun R' hR' _ => hn R' hR'⟩⟩
    have hsubN : normalizedBlowup Ap J ⊆ normalizedBlowup (levelModel A L 𝔰₂) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom Ap J) := by
      rw [show normalizedBlowup Ap J = normalizedBlowup Ap (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom Ap J) from hNb.congr fun R hR => (hJc R hR).symm,
        (hNb.res hX2v hJci hApO).1]
      exact fun x hx => hx.1
    intro ξ' hξ' S hS' hle
    rw [hN'] at hS' ⊢
    obtain ⟨-, R, hR, hdSR⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup L hB hS'
    have hRle : R ≤ ξ' := hdSR.1.trans hle
    have hAm : R ∈ Am → IsLogChartPoint L (normalizedBlowup (levelModel A L 𝔰₂) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom Ap J)) S := by
      intro hRm
      obtain ⟨A', -, hRA', hA'm⟩ := hS.opm.2 R hRm
      have hA'R : A' ≤ R := (hB.spec_iff.1 hRA').2.1
      have hgen : ∀ S₁ ∈ levelModel A L 𝔰₂, R ≤ S₁ → S₁ ∈ Am := fun S₁ h1 h2 =>
        hA'm (hV.chart_mem hX2v (hA'm.trans hS.opm.1) h1 (hA'R.trans h2))
      refine hBl A.K L (levelModel A L 𝔰₂) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom Ap J) hX2v hJci hpow R hR
        (isLogChartPoint_of_subset L (hS.lgm R hRm) hS.opm.1) (fun S₁ h1 h2 => ?_) S hS' hdSR
      have hS₁m := hgen S₁ h1 h2
      refine hCU kk g g.E₀ A.K L (levelModel A L 𝔰₂) Ap J hX2v hApO hJ.idl S₁ h1
        (isLogChartPoint_of_subset L (hS.lgm S₁ hS₁m) hS.opm.1) (fun S₂ hS₂ h12 => ?_)
      have hS₂m : S₂ ∈ Am := hgen S₂ (hApO.1 hS₂) (h2.trans h12)
      have hle2 := hS.le S₂ hS₂ hS₂m
      by_cases h1σ : (1 : L.FormField) ∈ σ S₂
      · obtain ⟨hsub, hsp, -⟩ := hI.at_pt hApS hJ.idl hS₂
        exact isMonomialAt_of_one_mem L hsub hsp (hJ.one S₂ hS₂ (hle2 h1σ))
      · exact hJ.mono S₂ hS₂ (hS.sig.lg S₂ hS₂ h1σ) hle2
    have hRc : R ∈ Ap ∪ Am := by
      rw [← hS.cover]
      exact hR
    rcases hRc with hRp | hRm
    · rcases Set.mem_insert_iff.1 hξ' with h | h
      · rw [h] at hle
        have hSn : S ∈ normalizedBlowup Ap J := by
          rw [show normalizedBlowup Ap J = normalizedBlowup Ap (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom Ap J) from hNb.congr fun R hR => (hJc R hR).symm,
            (hNb.res hX2v hJci hApO).1]
          exact ⟨hS', R, hRp, hdSR⟩
        exact isLogChartPoint_of_subset L (hJ.lg S hSn hle) hsubN
      · exact absurd hRp (hS.notp ξ' h R hR hRle)
    · exact hAm hRm

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
