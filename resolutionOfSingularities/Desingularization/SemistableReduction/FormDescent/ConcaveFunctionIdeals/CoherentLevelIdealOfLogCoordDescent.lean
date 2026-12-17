import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelIdealOfVertical
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FullDimensional
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.VerticalBaseChangePoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.MonomialPullback
import Desingularization.SemistableReduction.LevelModels.RationalCones.LatticeForms
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpennessOfLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChartConstruction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChartExistence
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelTerm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.CoherentLevelIdealOfStratumDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.GoodLocus
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.CellChartsOfLogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.VerticalLocalToricProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.NonunitComponents
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LevelIdealOfVertical
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LocallyFiniteLevelIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.GeneralizingStrata
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelSemistable
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.FormModelBlowup
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LevelSemistability
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.FormMonomials
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.CoherentLevelIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.CellCharts
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.StratumDescent
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem stratum_le_of_isUnitIn_monomials (hT : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.PullbackMonomialsLocallyToric vk) {X : ModelSpace vk K} {π₀ : IdealSheaf vk K} {V : ModelSpace vk K} (hG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.IsGoodAtVerticalPoints X π₀ V)
    (hup : ∀ S ∈ V, ∀ S' ∈ V, S ≤ S' → monomials (pullback X π₀) S ⊆ monomials (pullback X π₀) S')
    {R η η' : Subalgebra vk.integer K} (hR : R ∈ V) (hη : η ∈ V) (hη' : η' ∈ V) (hRη : R ≤ η) (hRη' : R ≤ η')
    (hs : IsStratum (pullback X π₀) η) (hs' : IsStratum (pullback X π₀) η')
    (hu : ∀ m ∈ monomials (pullback X π₀) R, IsUnitIn η m → IsUnitIn R m) (hcη' : (componentsThrough V (pullback X π₀) η').Nonempty) : η ≤ η' := by
  have hA : ∀ ξ ∈ componentsThrough V (pullback X π₀) R, η ≤ ξ := by
    intro ξ hξ
    obtain ⟨⟨m, hm, hmu, hz⟩, -⟩ := hT.gen K X π₀ V hG R hR η hη hRη
    refine (hz ξ hξ).2 ?_
    have hpt : IsPoint ξ := isPoint_of_mem hG.2.2.1 hξ.1
    have hmξ := hup R hR ξ hξ.1 hξ.2.1 hm
    have hUR := hu m hm hmu
    have hUξ : IsUnitIn ξ m := ⟨hξ.2.1 hUR.1, hUR.2.1, hξ.2.1 hUR.2.2⟩
    exact ((hT.ordF K (pullback X π₀) ξ hpt hξ.2.2).1 m hmξ m hmξ).2.2.2.2 hUξ
  obtain ⟨⟨m, hm, -, hz'⟩, -⟩ := hT.gen K X π₀ V hG R hR η' hη' hRη'
  have hface : ∃ ξ ∈ componentsThrough V (pullback X π₀) η, ord (pullback X π₀) ξ m = 0 := by
    obtain ⟨ξ, hξV, hη'ξ, hξc⟩ := hcη'
    have hξR : ξ ∈ componentsThrough V (pullback X π₀) R := ⟨hξV, le_trans hRη' hη'ξ, hξc⟩
    exact ⟨ξ, ⟨hξV, hA ξ hξR, hξc⟩, (hz' ξ hξR).1 hη'ξ⟩
  obtain ⟨ρ, hρV, hηρ, hρs, -, hρz⟩ := hT.face K X π₀ V hG η hη m (hup R hR η hη hRη hm) hface
  have hcomps : componentsThrough V (pullback X π₀) ρ = componentsThrough V (pullback X π₀) η' := by
    ext ξ
    constructor
    · rintro ⟨hξV, hρξ, hξc⟩
      have hξη : ξ ∈ componentsThrough V (pullback X π₀) η := ⟨hξV, le_trans hηρ hρξ, hξc⟩
      have h0 := (hρz ξ hξη).1 hρξ
      have hξR : ξ ∈ componentsThrough V (pullback X π₀) R := ⟨hξV, le_trans hRη (le_trans hηρ hρξ), hξc⟩
      exact ⟨hξV, (hz' ξ hξR).2 h0, hξc⟩
    · rintro ⟨hξV, hη'ξ, hξc⟩
      have hξR : ξ ∈ componentsThrough V (pullback X π₀) R := ⟨hξV, le_trans hRη' hη'ξ, hξc⟩
      have h0 := (hz' ξ hξR).1 hη'ξ
      have hξη : ξ ∈ componentsThrough V (pullback X π₀) η := ⟨hξV, hA ξ hξR, hξc⟩
      exact ⟨hξV, (hρz ξ hξη).2 h0, hξc⟩
  have := hT.uniq K X π₀ V hG R hR ρ hρV η' hη' (le_trans hRη hηρ) hRη' hρs hs' hcomps
  rw [← this]; exact hηρ
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_subset_radical_of_le {S S' : Subalgebra vk.integer K} (h : S ≤ S') {t m : K} (ht : t ∈ S)
    (hm : m ∈ S ∧ m ≠ 0 ∧ span S {t} ⊆ radical S {m}) : m ∈ S' ∧ m ≠ 0 ∧ span S' {t} ⊆ radical S' {m} := by
  obtain ⟨hmS, hm0, hrad⟩ := hm
  obtain ⟨-, n, hn⟩ := hrad (Submodule.subset_span rfl : t ∈ span S {t})
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨h hmS, hm0, fun x hx => ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨by rw [Subalgebra.smul_def, smul_eq_mul]; exact S'.mul_mem b.2 (h ht), n, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨b ^ n * ⟨a, h a.2⟩, ?_⟩
  simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow] at ha ⊢
  rw [mul_pow, mul_assoc, ha]

theorem monomials_congr {π π' : IdealSheaf vk K} {S : Subalgebra vk.integer K} (h : π S = π' S) : monomials π S = monomials π' S := by
  unfold monomials; rw [h]

theorem isStratum_congr {π π' : IdealSheaf vk K} {S : Subalgebra vk.integer K} (h : π S = π' S) : IsStratum π S ↔ IsStratum π' S := by
  unfold IsStratum HasLogCoordinates; rw [monomials_congr h, h]

theorem isUnitIn_prod {ι : Type*} (s : Finset ι) (f : ι → K) {S : Subalgebra vk.integer K} (h : ∀ i ∈ s, IsUnitIn S (f i)) :
    IsUnitIn S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end
theorem existsChartOfGeneralizingStrata_of_logCoordDescends (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hVerticalPointsBijective : FormModelVerticalPointsBijective.{u}) (hCD : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u})
    (hL : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LevelPropertiesOfDiscrete g)
    (hT₀ : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk) (L : DiscreteSubfield g), Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.PullbackMonomialsLocallyToric L.valuation)
    (hSD : StratumDescendsOfVertical.{u}) : ExistsChartOfGeneralizingStrata.{u} := by
  intro p _ kk _ _ _ g K _ _ L V s R hF hV hG hGLs hRV hRv
  classical
  have hLL := hL p kk g
  have hsp := hVerticalPointsBijective kk g K V L s hV
  have hB := hLL.specLocalization_properties L.toDiscreteSubfieldOver
  have hVar := hLL.varietyProperties L.toDiscreteSubfieldOver
  have hI := hLL.idealSheafProperties L.toDiscreteSubfieldOver
  have hT := hT₀ p kk g L.toDiscreteSubfieldOver
  have hGL : ∀ R' ∈ V, IsVertical g R' → HasLogCoordOfLevel L R' := fun R' h1 h2 => (hGLs R' h1 h2).1
  obtain ⟨hvert, hGS, -, hmonoS⟩ := goodLocus_isGoodAtVerticalPoints_and_radical_eq hCD p hLL L V s hsp hF hGL ⟨R, hRV, hRv⟩
  have hNoFreeCoordOfRadicalMonomials : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.NoFreeCoordOfRadicalMonomials L.valuation := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.noFreeCoordOfRadicalMonomials_of_monomialEqUnitMulTerm L.valuation hB (hLL.logChartNearGoodPoint L.toDiscreteSubfieldOver) (hLL.monomialEqUnitMulTerm L.toDiscreteSubfieldOver)
  have hpull : ∀ S ∈ goodLocus s, pullback (goodLocus s) L.uniformizerIdeal S = L.uniformizerIdeal S := fun S hS => hI.pull_self hGS.1 hGS.2.1 hS
  have hup : ∀ S ∈ goodLocus s, ∀ S' ∈ goodLocus s, S ≤ S' →
      monomials (pullback (goodLocus s) L.uniformizerIdeal) S ⊆ monomials (pullback (goodLocus s) L.uniformizerIdeal) S' := by
    intro S hS S' hS' hle m hm
    rw [monomials_congr (hpull S hS)] at hm
    rw [monomials_congr (hpull S' hS')]
    exact span_subset_radical_of_le hle (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerForm_mem L S) hm
  have hPt : ∀ R' ∈ V, ∀ L' : FunctionFieldForm g K, L ≤ L' → IsPoint (L'.restrictSubalgebra R') := fun R' hR' L' hL' =>
    isPoint_of_mem (hSp kk g K L' V hV (isCoveredByFormCharts_mono hL' s.cov)).some.var
      ((hSp kk g K L' V hV (isCoveredByFormCharts_mono hL' s.cov)).some.sub R' hR')
  obtain ⟨η, hηsp, hηs, hηu, hηup, -, -⟩ := hSD p kk g K L R hF hRv (hsp.1 R hRV hRv) (hGL R hRV hRv) (hPt R hRV)
  have hR𝒱 : L.restrictSubalgebra R ∈ goodLocus s := hvert _ (s.sub R hRV) (uniformizerForm_mem_nonunitsIn_restrictSubalgebra_of_isVertical L hRv)
  obtain ⟨A, hA, hRA, hA𝒱⟩ := hVar.pt hGS.1 hR𝒱
  have hη𝒱 : η ∈ goodLocus s := hA𝒱 (hB.trans hRA hηsp)
  have hRη : L.restrictSubalgebra R ≤ η := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hηsp
  have hηs' : IsStratum (pullback (goodLocus s) L.uniformizerIdeal) η := (isStratum_congr (hpull η hη𝒱)).2 hηs
  have hu : ∀ m ∈ monomials (pullback (goodLocus s) L.uniformizerIdeal) (L.restrictSubalgebra R), IsUnitIn η m → IsUnitIn (L.restrictSubalgebra R) m := by
    intro m hm hmu
    rw [monomials_congr (hpull _ hR𝒱)] at hm
    exact (hηu m hm).1 hmu
  set Bd : Set (Subalgebra L.valuation.integer L.FormField) := {η' | η' ∈ strata (goodLocus s) (pullback (goodLocus s) L.uniformizerIdeal) ∧ η' ∈ spec A ∧ ¬ η ≤ η' ∧ ¬ IsUnitIn η' L.uniformizerForm}
    with hBd
  have hBfin : Bd.Finite := (hT.strata L.FormField (goodLocus s) L.uniformizerIdeal (goodLocus s) hGS).subset fun _ h => h.1
  have hex : ∀ η' ∈ Bd, ∃ a ∈ A, IsUnitIn (L.restrictSubalgebra R) a ∧ ¬ IsUnitIn η' a := by
    rintro η' ⟨hs', hsp', hn, hv'⟩
    by_contra hcon
    push_neg at hcon
    apply hn
    have hRη' : L.restrictSubalgebra R ≤ η' := by
      obtain ⟨q, hq, hRq⟩ := id hRA
      have hRq' := hRq
      rw [hRq]
      apply Algebra.adjoin_le
      rintro x (hx | ⟨b, hb, rfl⟩)
      · exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hsp' hx
      · have hb0 : (b : L.FormField) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
        have hbinv : (b : L.FormField)⁻¹ ∈ L.restrictSubalgebra R := by
          rw [hRq']; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
        have hbU : IsUnitIn (L.restrictSubalgebra R) b := ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hRA b.2, hb0, hbinv⟩
        exact (hcon b b.2 hbU).2.2
    have hcη' : (componentsThrough (goodLocus s) (pullback (goodLocus s) L.uniformizerIdeal) η').Nonempty := by
      obtain ⟨ξ, hξ, -⟩ := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.VerticalUnits.exists_component_not_isUnitIn_of_monomial hB hVar hI (hLL.termMemMonomialsAndNonUnitIff L.toDiscreteSubfieldOver) hNoFreeCoordOfRadicalMonomials (hLL.krullDomainProperty L.toDiscreteSubfieldOver)
        (Desingularization.SemistableReduction.LevelIdeals.isDiscretelyValued_discreteSubfieldOver L.toDiscreteSubfieldOver) hGS hs'.1 (hmonoS η' hs'.1) hv'
      exact ⟨ξ, hξ⟩
    exact stratum_le_of_isUnitIn_monomials hT hGS hup hR𝒱 hη𝒱 hs'.1 hRη hRη' hηs' hs'.2 hu hcη'
  choose! a ha using hex
  set f : L.FormField := ∏ η' ∈ hBfin.toFinset, a η' with hfdef
  have hfA : f ∈ A := A.prod_mem fun η' h => (ha η' (hBfin.mem_toFinset.1 h)).1
  have hfU : IsUnitIn (L.restrictSubalgebra R) f := isUnitIn_prod _ _ fun η' h => (ha η' (hBfin.mem_toFinset.1 h)).2.1
  have hfn : ∀ η' ∈ Bd, ¬ IsUnitIn η' f := by
    intro η' hη' hU
    have hmem : η' ∈ hBfin.toFinset := hBfin.mem_toFinset.2 hη'
    have hAη' : A ≤ η' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hη'.2.1
    rw [hfdef, ← Finset.mul_prod_erase _ _ hmem] at hU
    exact (ha η' hη').2.2 (isUnitIn_left_of_mul (hAη' (ha η' hη').1)
      (hAη' (A.prod_mem fun x hx => (ha x (hBfin.mem_toFinset.1 (Finset.mem_of_mem_erase hx))).1)) hU)
  obtain ⟨hA', hspec⟩ := hB.away_chart hA hfA hfU.2.1
  refine ⟨_, hA', by rw [hspec]; exact ⟨hRA, hfU⟩, fun S hS => hA𝒱 (by rw [hspec] at hS; exact hS.1), ?_⟩
  intro R₁ hR₁V hR₁v hR₁A
  obtain ⟨η₁, hη₁sp, hη₁s, -, -, hη₁dn, hη₁v⟩ :=
    hSD p kk g K L R₁ hF hR₁v (hsp.1 R₁ hR₁V hR₁v) (hGL R₁ hR₁V hR₁v) (hPt R₁ hR₁V)
  have hη₁A' := hB.trans hR₁A hη₁sp
  rw [hspec] at hη₁A'
  have hη₁𝒱 := hA𝒱 hη₁A'.1
  have hle : η ≤ η₁ := by
    by_contra hn
    have hη₁u : ¬ IsUnitIn η₁ L.uniformizerForm := by
      have := uniformizerForm_mem_nonunitsIn_restrictSubalgebra_of_isVertical L hη₁v
      rw [hη₁dn] at this; exact this.2
    exact hfn η₁ ⟨⟨hη₁𝒱, (isStratum_congr (hpull η₁ hη₁𝒱)).2 hη₁s⟩, hη₁A'.1, hn, hη₁u⟩ hη₁A'.2
  rw [hηup]
  obtain ⟨C₁⟩ := hG _ (hGLs R₁ hR₁V hR₁v).2
  refine baseChangePoint_le_of_isVertical L η (stratum g R₁) (fun x hx => ?_) hη₁v ⟨_, C₁.maxl.symm⟩
  have : x ∈ L.restrictSubalgebra (stratum g R₁) := by rw [hη₁dn]; exact hle hx
  exact this

theorem existsCoherentLevelIdeal_of_logCoordDescends (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hVerticalPointsBijective : FormModelVerticalPointsBijective.{u}) (hCD : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hFF : FormOfExtendedSubmoduleEq.{u})
    (hL : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LevelPropertiesOfDiscrete g)
    (hT₀ : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk) (L : DiscreteSubfield g), Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.PullbackMonomialsLocallyToric L.valuation)
    (hSD : StratumDescendsOfVertical.{u}) : ExistsCoherentLevelIdeal.{u} :=
  existsCoherentLevelIdeal_of_stratumDescends hSp hVerticalPointsBijective (cellChartExists_of_logCoordDescends hSp hVerticalPointsBijective hCD hL hSD) hCD hFF hL hSD (existsChartOfGeneralizingStrata_of_logCoordDescends hSp hVerticalPointsBijective hCD hL hT₀ hSD)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
