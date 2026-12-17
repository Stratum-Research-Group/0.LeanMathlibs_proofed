import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelIdealCoherenceOnStrata
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.StrataNeighborhoodCoherence
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.CellChartOfStratumDescent
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.GoodLevelLocus

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u

theorem strataNeighborhood_of_stratumDescent (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hSP : FormModelVerticalPointsBijective.{u}) (hCD : LogCoordDescendsToLevel.{u})
    (hL : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g)
    (hT₀ : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb] (L : DiscreteSubfield g), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.BoundaryStratification L.valuation)
    (hSD : StratumDescendsOfGoodLevel.{u}) : ExistsChartNeighborhoodWithMinimalStratum.{u} := by
  intro kk _ _ _ g _ K _ _ L V s R hF hV hG hGLs hRV hRv
  classical
  have hLL := hL kk g
  have hsp := hSP kk g K V L s hV
  have hB := hLL.specLocalizationProperties L.toDiscreteSubfieldOver
  have hVar := hLL.varietyProperties L.toDiscreteSubfieldOver
  have hI := hLL.idealSheafProperties L.toDiscreteSubfieldOver
  have hT := hT₀ kk g L.toDiscreteSubfieldOver
  have hGL : ∀ R' ∈ V, IsVertical g R' → HasLogCoordOfLevel L R' := fun R' h1 h2 => (hGLs R' h1 h2).1
  obtain ⟨hvert, hGS, -, -⟩ := goodLocus_properties_of_spread hCD hLL L V s hsp hF hGL ⟨R, hRV, hRv⟩
  have hpull : ∀ S ∈ logCoordinatesLocus s, pullback (logCoordinatesLocus s) L.uniformizerIdeal S = L.uniformizerIdeal S :=
    fun S hS => hI.pull_self hGS.1 hGS.2.1 hS
  have hup : ∀ S ∈ logCoordinatesLocus s, ∀ S' ∈ logCoordinatesLocus s, S ≤ S' →
      monomials (pullback (logCoordinatesLocus s) L.uniformizerIdeal) S ⊆ monomials (pullback (logCoordinatesLocus s) L.uniformizerIdeal) S' := by
    intro S hS S' hS' hle m hm
    rw [laurentMonomial_congr (hpull S hS)] at hm
    rw [laurentMonomial_congr (hpull S' hS')]
    exact span_monomials_mono hle (uniformizerForm_mem L S) hm
  have hPt : ∀ R' ∈ V, ∀ L' : FunctionFieldForm g K, L ≤ L' → IsPoint (L'.restrictSubalgebra R') := fun R' hR' L' hL' =>
    isPoint_of_isPointDefinedOverForm (hSp kk g K L' V hV (isCoveredByFormCharts_mono hL' s.cov)).some.var
      ((hSp kk g K L' V hV (isCoveredByFormCharts_mono hL' s.cov)).some.sub R' hR')
  obtain ⟨η, hηsp, hηs, hηu, hηup, -, -⟩ :=
    hSD kk g K L R hF hRv (hsp.1 R hRV hRv) (hGL R hRV hRv) (hPt R hRV)
  have hR𝒱 : L.restrictSubalgebra R ∈ logCoordinatesLocus s := hvert _ (s.sub R hRV) (uniformizerForm_mem_nonunitsIn_of_isVertical L hRv)
  obtain ⟨A, hA, hRA, hA𝒱⟩ := hVar.pt hGS.1 hR𝒱
  have hη𝒱 : η ∈ logCoordinatesLocus s := hA𝒱 (hB.trans hRA hηsp)
  have hRη : L.restrictSubalgebra R ≤ η := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hηsp
  have hηs' : IsStratum (pullback (logCoordinatesLocus s) L.uniformizerIdeal) η := (isStratum_congr (hpull η hη𝒱)).2 hηs
  have hu : ∀ m ∈ monomials (pullback (logCoordinatesLocus s) L.uniformizerIdeal) (L.restrictSubalgebra R), IsUnitIn η m → IsUnitIn (L.restrictSubalgebra R) m := by
    intro m hm hmu
    rw [laurentMonomial_congr (hpull _ hR𝒱)] at hm
    exact (hηu m hm).1 hmu
  set Bd : Set (Subalgebra L.valuation.integer L.FormField) :=
    {η' | η' ∈ strata (logCoordinatesLocus s) (pullback (logCoordinatesLocus s) L.uniformizerIdeal) ∧ η' ∈ spec A ∧ ¬ η ≤ η'}
    with hBd
  have hBfin : Bd.Finite :=
    (hT.strata L.FormField (logCoordinatesLocus s) L.uniformizerIdeal (logCoordinatesLocus s) hGS).subset fun _ h => h.1
  have hex : ∀ η' ∈ Bd, ∃ a ∈ A, IsUnitIn (L.restrictSubalgebra R) a ∧ ¬ IsUnitIn η' a := by
    rintro η' ⟨hs', hsp', hn⟩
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
      · have hb0 : (b : L.FormField) ≠ 0 := fun h0 =>
          hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
        have hbinv : (b : L.FormField)⁻¹ ∈ L.restrictSubalgebra R := by
          rw [hRq']; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
        have hbU : IsUnitIn (L.restrictSubalgebra R) b := ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hRA b.2, hb0, hbinv⟩
        exact (hcon b b.2 hbU).2.2
    exact stratum_le_of_isGeneratedOn hT hGS hup hR𝒱 hη𝒱 hs'.1 hRη hRη' hηs' hs'.2 hu
  choose! a ha using hex
  set f : L.FormField := ∏ η' ∈ hBfin.toFinset, a η' with hfdef
  have hfA : f ∈ A := A.prod_mem fun η' h => (ha η' (hBfin.mem_toFinset.1 h)).1
  have hfU : IsUnitIn (L.restrictSubalgebra R) f :=
    isUnitIn_prod _ _ fun η' h => (ha η' (hBfin.mem_toFinset.1 h)).2.1
  have hfn : ∀ η' ∈ Bd, ¬ IsUnitIn η' f := by
    intro η' hη' hU
    have hmem : η' ∈ hBfin.toFinset := hBfin.mem_toFinset.2 hη'
    have hAη' : A ≤ η' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hη'.2.1
    rw [hfdef, ← Finset.mul_prod_erase _ _ hmem] at hU
    exact (ha η' hη').2.2 (isUnitIn_left_of_isUnitIn_mul (hAη' (ha η' hη').1)
      (hAη' (A.prod_mem fun x hx =>
        (ha x (hBfin.mem_toFinset.1 (Finset.mem_of_mem_erase hx))).1)) hU)
  obtain ⟨hA', hspec⟩ := hB.away_chart hA hfA hfU.2.1
  refine ⟨_, hA', by rw [hspec]; exact ⟨hRA, hfU⟩,
    fun S hS => (hA𝒱 (by rw [hspec] at hS; exact hS.1)).1, ?_⟩
  intro R₁ hR₁V hR₁v hR₁A
  obtain ⟨η₁, hη₁sp, hη₁s, -, -, hη₁dn, hη₁v⟩ :=
    hSD kk g K L R₁ hF hR₁v (hsp.1 R₁ hR₁V hR₁v) (hGL R₁ hR₁V hR₁v) (hPt R₁ hR₁V)
  have hη₁A' := hB.trans hR₁A hη₁sp
  rw [hspec] at hη₁A'
  have hη₁𝒱 := hA𝒱 hη₁A'.1
  have hle : η ≤ η₁ := by
    by_contra hn
    exact hfn η₁ ⟨⟨hη₁𝒱, (isStratum_congr (hpull η₁ hη₁𝒱)).2 hη₁s⟩, hη₁A'.1, hn⟩ hη₁A'.2
  rw [hηup]
  obtain ⟨C₁⟩ := hG _ (hGLs R₁ hR₁V hR₁v).2
  refine baseChangePoint_le_of_isVertical L η (stratum g R₁) (fun x hx => ?_) hη₁v ⟨_, C₁.maxl.symm⟩
  have : x ∈ L.restrictSubalgebra (stratum g R₁) := by rw [hη₁dn]; exact hle hx
  exact this

theorem modelIdealCoherent_of_stratumDescent (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hSP : FormModelVerticalPointsBijective.{u}) (hCD : LogCoordDescendsToLevel.{u}) (hFF : FormOfExtendedSubmoduleEq.{u})
    (hL : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g)
    (hT₀ : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb] (L : DiscreteSubfield g), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.BoundaryStratification L.valuation)
    (hSD : StratumDescendsOfGoodLevel.{u}) : CoherenceCriterionOverAllGrounds.{u} :=
  modelIdealCoherent_of_strataNeighborhood hSp hSP (existsCellChart_of_stratumDescent hSp hSP hCD hL hSD) hCD hFF hL hSD
    (strataNeighborhood_of_stratumDescent hSp hSP hCD hL hT₀ hSD)

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
