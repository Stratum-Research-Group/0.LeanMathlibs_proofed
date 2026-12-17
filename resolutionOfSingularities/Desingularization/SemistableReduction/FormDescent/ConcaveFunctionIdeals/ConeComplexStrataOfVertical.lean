import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.VerticalBaseChangePoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.MonomialPullback
import Desingularization.SemistableReduction.LevelModels.RationalCones.LatticeForms
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpennessOfLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.BoundaryComponents
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.GoodLocus
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.ConicalPolyhedralComplex
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.StratumDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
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
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.KnudsenMumfordWaterman Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem eq_of_mem_spec_of_isUnitIn_monomials_iff {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) (π : IdealSheaf vk K) {S η : Subalgebra vk.integer K}
    (hSl : IsLocalSubalgebra S) (hη : η ∈ spec S) (hS : nonunitsIn S ⊆ radical S (nonunitsIn S ∩ monomials π S))
    (hu : ∀ m ∈ monomials π S, IsUnitIn η m ↔ IsUnitIn S m) : η = S := by
  have hηl : IsLocalSubalgebra η := (hB.spec_iff.1 hη).1
  have hle : S ≤ η := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hη
  have hdom : Dominates η S := by
    refine ⟨hle, fun x hx => ?_⟩
    obtain ⟨hxS, N, hN⟩ := hS hx
    have h1 : x ^ N ∈ span η (nonunitsIn η) := by
      refine Submodule.span_mono ?_ (MonomialGenerators.span_subset_of_le hle _ hN)
      rintro m ⟨hm1, hm2⟩
      exact ⟨hle hm1.1, fun h => hm1.2 ((hu m hm2).1 h)⟩
    rw [hB.nonU_add hηl] at h1
    refine ⟨hle hxS, fun hxu => h1.2 ?_⟩
    exact ⟨η.pow_mem hxu.1 N, pow_ne_zero N hxu.2.1, by rw [← inv_pow]; exact η.pow_mem hxu.2.2 N⟩
  obtain ⟨R0, -, huniq⟩ := hB.centre hηl hle
  rw [huniq η ⟨hη, le_rfl, fun _ h => h⟩, huniq S ⟨hB.self hSl, hdom⟩]

theorem exists_coneComplex_strata_of_exists_vertical (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hLevelPropertiesOfDiscrete : LevelPropertiesOfDiscrete g) (hDn : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hVerticalPointsBijective : FormModelVerticalPointsBijective.{u})
    (hSD : StratumDescendsOfVertical.{u}) (L₂ : FunctionFieldForm g K) (hT : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.PullbackMonomialsLocallyToric L₂.valuation)
    (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (s : FormModel L₂ V) (hF : IsFunctionField g K) (hGL : ∀ R ∈ V, IsVertical g R → HasLogCoordOfLevel L₂ R)
    (hne : ∃ R ∈ V, IsVertical g R) :
    ∃ (n : ℕ) (st : Fin n → Subalgebra g.vE.integer K) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)) (ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)),
      IsConicalPolyhedralComplex n r Vc ℓ le gm ∧ Function.Injective st ∧
      (∀ j, st j ∈ V ∧ IsVertical g (st j) ∧ stratum g (st j) = st j) ∧
      (∀ R ∈ V, IsVertical g R → ∃ j, st j = stratum g R) ∧
      (∀ j, (∀ m ∈ levelMonomials L₂ (st j), ∀ m' ∈ levelMonomials L₂ (st j),
          ev j (m * m') = ev j m + ev j m' ∧ (ev j m = ev j m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (st j) (m / m'))) ∧
        (∀ φ, ∃ m ∈ levelMonomials L₂ (st j), ∃ m' ∈ levelMonomials L₂ (st j), φ = ev j m - ev j m') ∧
        (∀ φ, (∀ w ∈ Vc j, 0 ≤ φ w) ↔ ∃ m ∈ levelMonomials L₂ (st j), ev j m = φ) ∧
        ℓ j = ev j (L₂.incl L₂.uniformizerForm)) ∧
      (∀ j j', le j' j ↔ st j ≤ st j') ∧
      (∀ j j', le j' j → ∀ m ∈ levelMonomials L₂ (st j), ∀ w, ev j m (gm j' j w) = ev j' m w) := by
  classical
  have hB := hLevelPropertiesOfDiscrete.specLocalization_properties L₂.toDiscreteSubfieldOver
  have hVar := hLevelPropertiesOfDiscrete.varietyProperties L₂.toDiscreteSubfieldOver
  have hI := hLevelPropertiesOfDiscrete.idealSheafProperties L₂.toDiscreteSubfieldOver
  have hs : s.VerticalPointsBijective := hVerticalPointsBijective kk g K V L₂ s hV
  obtain ⟨hvert, hG, hrad, hmono⟩ := goodLocus_isGoodAtVerticalPoints_and_radical_eq hDn p hLevelPropertiesOfDiscrete L₂ V s hs hF hGL hne
  obtain ⟨n, st', r, Vc, ℓ, le, gm, ev', hinj, hrange, hCC, hle, hcell, hℓ, hcompat⟩ :=
    Desingularization.SemistableReduction.CellComplexes.StrataCells.exists_isConicalPolyhedralComplex_strata hT hI hG L₂.uniformizerForm hrad hmono
  have hpull : ∀ R ∈ goodLocus s, pullback (goodLocus s) L₂.uniformizerIdeal R = L₂.uniformizerIdeal R := fun R hR => hI.pull_self hG.1 hG.2.1 hR
  have hMono : ∀ R ∈ goodLocus s, monomials (pullback (goodLocus s) L₂.uniformizerIdeal) R = monomials L₂.uniformizerIdeal R := by
    intro R hR; unfold monomials; rw [hpull R hR]
  have hst' : ∀ j, st' j ∈ goodLocus s ∧ IsStratum (pullback (goodLocus s) L₂.uniformizerIdeal) (st' j) ∧ ¬ IsUnitIn (st' j) L₂.uniformizerForm := by
    intro j
    have h1 : st' j ∈ {η | η ∈ strata (goodLocus s) (pullback (goodLocus s) L₂.uniformizerIdeal) ∧ ¬ IsUnitIn η L₂.uniformizerForm} := hrange ▸ ⟨j, rfl⟩
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hlift : ∀ j, ∃ R ∈ V, IsVertical g R ∧ st' j = L₂.restrictSubalgebra R := fun j =>
    hs.2 _ (hst' j).1 ⟨uniformizerForm_mem_valuationIntegerSubalgebra L₂ _, (hst' j).2.2⟩
  choose st hstV hstv hstd using hlift
  have hPt : ∀ R ∈ V, IsVertical g R → R = L₂.baseChangePoint (L₂.restrictSubalgebra R) := fun R hR hv => hs.1 R hR hv
  have hIsPt : ∀ R ∈ V, ∀ L' : FunctionFieldForm g K, L₂ ≤ L' → IsPoint (L'.restrictSubalgebra R) := fun R hR L' hL' =>
    BoundaryOrders.isPoint_of_mem (hSp kk g K L' V hV (isCoveredByFormCharts_mono hL' s.cov)).some.var ((hSp kk g K L' V hV (isCoveredByFormCharts_mono hL' s.cov)).some.sub R hR)
  have hstr : ∀ j, stratum g (st j) = st j := by
    intro j
    obtain ⟨η, hηspec, -, hunits, hup, -, -⟩ :=
      hSD p kk g K L₂ (st j) hF (hstv j) (hs.1 _ (hstV j) (hstv j)) (hGL _ (hstV j) (hstv j)) (hIsPt _ (hstV j))
    have hSpt : IsPoint (L₂.restrictSubalgebra (st j)) := BoundaryOrders.isPoint_of_mem s.var (s.sub _ (hstV j))
    have hs2 := (hst' j).2.1.2
    rw [hMono _ (hst' j).1, hstd j] at hs2
    have : η = L₂.restrictSubalgebra (st j) := eq_of_mem_spec_of_isUnitIn_monomials_iff hB L₂.uniformizerIdeal (hB.pt hSpt).1 hηspec hs2 hunits
    rw [hup, this]; exact (hPt _ (hstV j) (hstv j)).symm
  have hall : ∀ R ∈ V, IsVertical g R → ∃ j, st j = stratum g R := by
    intro R hR hv
    obtain ⟨η, hηspec, hηS, -, hup, hdn, hV'⟩ := hSD p kk g K L₂ R hF hv (hs.1 R hR hv) (hGL R hR hv) (hIsPt R hR)
    have hηX : η ∈ s.𝒳 := ((hVar.gen s.var (s.sub R hR)).1 hηspec).1
    have hηG : η ∈ goodLocus s := hηX
    have hηP : IsStratum (pullback (goodLocus s) L₂.uniformizerIdeal) η := by
      refine ⟨?_, ?_⟩
      · unfold HasLogCoordinates; rw [hpull η hηG]; exact hηS.1
      · rw [hMono η hηG]; exact hηS.2
    have hηv : ¬ IsUnitIn η L₂.uniformizerForm := by
      have := uniformizerForm_mem_nonunitsIn_restrictSubalgebra L₂ (stratum g R) hV'
      rw [hdn] at this; exact this.2
    have hmem : η ∈ Set.range st' := by rw [hrange]; exact ⟨⟨hηG, hηP⟩, hηv⟩
    obtain ⟨j, hj⟩ := hmem
    refine ⟨j, ?_⟩
    rw [hup, ← hj, hstd j]; exact hPt _ (hstV j) (hstv j)
  have hinjst : Function.Injective st := by
    intro j j' h
    apply hinj
    rw [hstd j, hstd j', h]
  let ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ) := fun j m =>
    if h : ∃ m₀, L₂.incl m₀ = m then ev' j h.choose else 0
  have hev : ∀ j m₀, ev j (L₂.incl m₀) = ev' j m₀ := by
    intro j m₀
    have h : ∃ m₁, L₂.incl m₁ = L₂.incl m₀ := ⟨m₀, rfl⟩
    show (if h : ∃ m₁, L₂.incl m₁ = L₂.incl m₀ then ev' j h.choose else 0) = _
    rw [dif_pos h, L₂.incl.injective h.choose_spec]
  have hLv : ∀ j m₀, L₂.incl m₀ ∈ levelMonomials L₂ (st j) ↔ m₀ ∈ monomials (pullback (goodLocus s) L₂.uniformizerIdeal) (st' j) := by
    intro j m₀
    rw [hMono _ (hst' j).1, hstd j, ← inclusion_mem_monomials_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, m₀, rfl⟩⟩
  refine ⟨n, st, r, Vc, ℓ, le, gm, ev, hCC, hinjst, fun j => ⟨hstV j, hstv j, hstr j⟩, hall, fun j => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨hm, m₀, rfl⟩ _ ⟨hm', m₀', rfl⟩
    have h1 := (hLv j m₀).1 ⟨hm, m₀, rfl⟩
    have h2 := (hLv j m₀').1 ⟨hm', m₀', rfl⟩
    obtain ⟨ha, hb⟩ := (hcell j).1 m₀ h1 m₀' h2
    rw [← map_mul, hev, hev, hev, ← map_div₀]
    refine ⟨ha, hb.trans ⟨fun h => isUnitIn_inclusion_of_isUnitIn_restrict L₂ (st j) (hstd j ▸ h), fun h => hstd j ▸ isUnitIn_restrictSubalgebra_of_isUnitIn_inclusion L₂ (st j) h⟩⟩
  · intro φ
    obtain ⟨m₀, h1, m₀', h2, rfl⟩ := (hcell j).2.1 φ
    exact ⟨_, (hLv j m₀).2 h1, _, (hLv j m₀').2 h2, by rw [hev, hev]⟩
  · intro φ
    rw [(hcell j).2.2 φ]
    constructor
    · rintro ⟨m₀, h1, rfl⟩
      exact ⟨_, (hLv j m₀).2 h1, hev j m₀⟩
    · rintro ⟨_, ⟨hm, m₀, rfl⟩, rfl⟩
      exact ⟨m₀, (hLv j m₀).1 ⟨hm, m₀, rfl⟩, (hev j m₀).symm⟩
  · rw [hev, hℓ j]
  · intro j j'
    rw [hle j j']
    constructor
    · intro h
      rw [hPt _ (hstV j) (hstv j), ← hstd j]
      obtain ⟨C, -⟩ := hGL _ (hstV j') (hstv j')
      refine baseChangePoint_le_of_isVertical L₂ (st' j) (st j') (fun x hx => ?_) (hstv j') ⟨_, C.maxl.symm⟩
      have := h hx
      rw [hstd j'] at this; exact this
    · intro h x hx
      rw [hstd j] at hx
      rw [hstd j']
      exact h hx
  · rintro j j' hl _ ⟨hm, m₀, rfl⟩ w
    rw [hev, hev]
    exact hcompat j j' hl m₀ ((hLv j m₀).1 ⟨hm, m₀, rfl⟩) w
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
