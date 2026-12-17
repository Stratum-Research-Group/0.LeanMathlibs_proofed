import Desingularization.Statements
import Desingularization.ToricNormalizationOfLogResolution
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionDefs
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionOfResidueChar
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.ResidueCharP.LogChartBlowups.ReductionFromLogCharts
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.ValuationConditionOfIntegralClosure
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Dehomogenization.FinitePresentationTorsionFree
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.ValuationRingEssFiniteType
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Defectless.GaussRingIntegralClosure
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.GaussRings.PolynomialRingIntegralClosure
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.IntegralClosureFiniteType
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.FiniteNormalization.IntegralClosureFG
import Desingularization.SemistableReduction.ResidueCharP.GroundFields.RankOneBase
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman

open AlgebraicGeometry CategoryTheory
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

def SemistableReductionOfResidueCharZero : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    CharZero (IsLocalRing.ResidueField O) → Desingularization.SemistableReduction.KnudsenMumfordWaterman.HasSemistableReduction O

def SemistableReductionEtaleLocallyStandardOfResidueCharZero : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    CharZero (IsLocalRing.ResidueField O) → Desingularization.SemistableReduction.LevelIdeals.SemistableReductionEtaleLocallyStandard O

def SemistableReductionOverDiscreteValuationRings : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], Desingularization.SemistableReduction.KnudsenMumfordWaterman.HasSemistableReduction O

def SemistableReductionEtaleLocallyStandardOverDiscreteValuationRings : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], Desingularization.SemistableReduction.LevelIdeals.SemistableReductionEtaleLocallyStandard O

theorem charZero_residueField_or_exists_prime_mem_maximalIdeal (O : Type u) [CommRing O] [IsLocalRing O] :
    CharZero (IsLocalRing.ResidueField O) ∨
      ∃ (p : ℕ) (_ : Fact p.Prime), (p : O) ∈ IsLocalRing.maximalIdeal O := by
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField O) (ringChar (IsLocalRing.ResidueField O)) with h | h
  · refine Or.inr ⟨ringChar (IsLocalRing.ResidueField O), ⟨h⟩, ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact ringChar.Nat.cast_ringChar
  · have : CharP (IsLocalRing.ResidueField O) 0 := by rw [← h]; exact ringChar.charP _
    exact Or.inl (CharP.charP_to_charZero _)

theorem semistableReduction_of_residueCharZero_of_residueCharP (h0 : SemistableReductionOfResidueCharZero.{u}) (hp : Desingularization.SemistableReduction.LevelIdeals.SemistableReductionOfResidueCharP.{u}) : SemistableReductionOverDiscreteValuationRings.{u} := by
  intro O _ _ _
  rcases charZero_residueField_or_exists_prime_mem_maximalIdeal O with h | ⟨p, _, hp'⟩
  · exact h0 O h
  · exact hp p O hp'

theorem strongSemistableReduction_of_residueCharZero_of_residueCharP (h0 : SemistableReductionEtaleLocallyStandardOfResidueCharZero.{u}) (hp : Desingularization.SemistableReduction.LevelIdeals.SemistableReductionEtaleLocallyStandardOfResidueCharP.{u}) : SemistableReductionEtaleLocallyStandardOverDiscreteValuationRings.{u} := by
  intro O _ _ _
  rcases charZero_residueField_or_exists_prime_mem_maximalIdeal O with h | ⟨p, _, hp'⟩
  · exact h0 O h
  · exact hp p O hp'

theorem semistableReduction_residueCharZero_of_strong (h : SemistableReductionEtaleLocallyStandardOfResidueCharZero.{u}) : SemistableReductionOfResidueCharZero.{u} :=
  fun O _ _ _ h0 => Desingularization.SemistableReduction.LevelIdeals.SemistableReductionEtaleLocallyStandard.hasSemistableReduction O (h O h0)

def CharZeroLocalUniformizationMonomialDenominators : Prop :=
  ∀ (C : Type u) [Field C] (vC : Valuation C ℝ≥0),
    Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued vC → (∀ n : ℕ, 0 < n → vC (n : C) = 1) → ∀ (L : Type u) [Field L] [Algebra C L] (v : Valuation L ℝ≥0),
      Desingularization.SemistableReduction.PositiveCharUniformization.IsEssFiniteTypeValuationExtension vC v → Desingularization.SemistableReduction.PositiveCharUniformization.HasLocalUniformizationMonomialDenominators vC v

theorem natCast_notMem_maximalIdeal_of_pos {O : Type u} [CommRing O] [IsLocalRing O]
    [CharZero (IsLocalRing.ResidueField O)] (n : ℕ) (hn : 0 < n) : (n : O) ∉ IsLocalRing.maximalIdeal O := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
  exact_mod_cast hn.ne'

theorem rankOneBase_charZero {kk : Type u} [Field kk] [CharZero kk] (g : RankOneBase kk) : CharZero g.Eb := by
  have : CharZero g.vE.integer := RingHom.charZero g.ρ
  exact charZero_of_injective_ringHom (f := g.vE.integer.subtype) Subtype.val_injective

theorem rankOneBase_valuation_natCast {kk : Type u} [Field kk] [CharZero kk] (g : RankOneBase kk) (n : ℕ) (hn : 0 < n) :
    g.vE (n : g.Eb) = 1 := by
  have h1 : g.vE ((n : g.vE.integer) : g.Eb) ≤ 1 := (Valuation.mem_integer_iff _ _).1 (n : g.vE.integer).2
  have h2 : ¬ g.vE ((n : g.vE.integer) : g.Eb) < 1 := by
    rw [← g.ρ_ker, map_natCast]
    exact_mod_cast hn.ne'
  push_cast at h1 h2
  exact le_antisymm h1 (not_lt.1 h2)

def ExistsRankOneBaseOfResidueCharZero : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∃ (kk : Type u) (_ : Field kk) (_ : IsAlgClosed kk) (_ : CharZero kk) (g : RankOneBase kk) (ι : O →+* g.Eb), IsRankOneBaseFor O g ι

theorem exists_charZero_base : ExistsRankOneBaseOfResidueCharZero.{u} := by
  intro O _ _ _ _
  obtain ⟨P⟩ := ValuedAlgebraicClosure.valuedAlgClosure_nonempty O
  have hπm : P.ι P.ϖ ∈ P.F₀ := (P.frac _).2 ⟨P.ϖ, 1, one_ne_zero, by simp⟩
  have hπ0 : P.ι P.ϖ ≠ 0 := (map_ne_zero_iff _ P.inj).2 P.irr.ne_zero
  have hπ1 : P.vE (P.ι P.ϖ) < 1 := ((P.le1 P.ϖ).2).2 ((IsLocalRing.mem_maximalIdeal _).2 P.irr.not_isUnit)
  obtain ⟨E₀, hle, hunif, hfull⟩ := ValuedAlgebraicClosure.exists_subfield_surjecting_on_residueField P.Eb P.vE P.F₀ (P.ι P.ϖ) hπm hπ0 hπ1 P.algc P.disc
  have hkk : CharZero (ValuedAlgebraicClosure.residueField P.vE) := charZero_of_inj_zero fun n hn => by
    by_contra h0
    have hlt : P.vE ((n : P.vE.integer) : P.Eb) < 1 := (ValuedAlgebraicClosure.residue_eq_zero_iff P.vE _).1 (by rw [map_natCast]; exact hn)
    have hlt' : P.vE (P.ι (n : O)) < 1 := by rw [map_natCast]; push_cast at hlt; exact hlt
    exact natCast_notMem_maximalIdeal_of_pos n (Nat.pos_of_ne_zero h0) ((P.le1 (n : O)).2.1 hlt')
  exact ⟨ValuedAlgebraicClosure.residueField P.vE, inferInstance, inferInstance, hkk, ValuedAlgebraicClosure.rankOneBaseOfValuedAlgClosure P E₀ hle hunif hfull, P.ι,
    P.inj, P.frac, P.le1, P.int, P.ϖ, P.irr, rfl⟩

def GroundConditionOfResidueCharZero : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE

def GaussRingIntegralClosureFiniteOfCharZero : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], GaussRingFiniteness.GaussRingIntegralClosureFinite g.vE

theorem groundConditionOfResidueCharZero_of_noDefect (h : GaussRingIntegralClosureFiniteOfCharZero.{u}) : GroundConditionOfResidueCharZero.{u} := fun kk _ _ _ g _ =>
  (integralClosureFiniteType_iff_normalizationIsFG g.vE).1 (GaussRingFiniteness.integralClosureFiniteTypeOfPolynomialRing_true g.Eb g.vE g.ground (GaussRingFiniteness.fg_integralClosure_of_charZero g.Eb)
    (GaussRingFiniteness.polynomialRingIntegralClosureFiniteOfGaussRing GaussRingFiniteness.finitePresentation_of_finite_torsionFree_mvPolynomial g.Eb g.vE g.ground (GaussRingFiniteness.fg_integralClosure_of_charZero g.Eb) (h kk g)))

theorem noDefect_of_localUniformization (hR : CharZeroLocalUniformizationMonomialDenominators.{u}) : GaussRingIntegralClosureFiniteOfCharZero.{u} := fun _ _ _ _ g _ =>
  GaussRingFiniteness.gaussRing_integralClosure_finite_of_essFiniteType g.Eb g.vE g.ground (GaussRingFiniteness.valuationRing_essFiniteType_of_etaleCharts g.Eb g.vE g.ground
    (fun L _ _ v hv => hR g.Eb g.vE g.ground (rankOneBase_valuation_natCast g) L v hv))

theorem groundConditionOfResidueCharZero_of_localUniformization (hR : CharZeroLocalUniformizationMonomialDenominators.{u}) : GroundConditionOfResidueCharZero.{u} := groundConditionOfResidueCharZero_of_noDefect (noDefect_of_localUniformization hR)

def ExistsGoodNormalizedBlowupOfCharZero : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsGoodNormalizedBlowup g

def exists_semistableRefinement_charZero : Prop :=
  Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman → ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableMonomialRefinement g

def ExistsSemistableBlowupFormOfRefinement : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsGoodNormalizedBlowup g → ExistsSemistableMonomialRefinement g → ExistsSemistableBlowupForm g

def ExistsLogChartsOfSemistableBlowupForm : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableBlowupForm g → ExistsSemistableBlowupWithLogCharts g

def SemistableReductionEtaleLocallyStandardOfLogCharts : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) [CharZero g.Eb] (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableBlowupWithLogCharts g → SemistableReductionEtaleLocallyStandard O

theorem strongSemistableReduction_residueCharZero_of_knudsenMumfordWaterman (hG : ExistsGoodNormalizedBlowupOfCharZero.{u}) (hS : exists_semistableRefinement_charZero.{u}) (hW : ExistsSemistableBlowupFormOfRefinement.{u})
    (hD : ExistsLogChartsOfSemistableBlowupForm.{u}) (hB : SemistableReductionEtaleLocallyStandardOfLogCharts.{u}) (hRFT : GroundConditionOfResidueCharZero.{u}) (hDilatedUnimodularRefinement : Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman) : SemistableReductionEtaleLocallyStandardOfResidueCharZero.{u} := by
  intro O _ _ _ h0
  obtain ⟨kk, _, _, _, g, ι, hg⟩ := exists_charZero_base O h0
  have : CharZero g.Eb := rankOneBase_charZero g
  have rft : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE := hRFT kk g
  have ssr : ExistsSemistableMonomialRefinement g := hS hDilatedUnimodularRefinement kk g rft
  exact hB kk O g ι hg rft (hD kk g rft (hW kk g rft (hG kk g rft) ssr))

def GoodNormalizedBlowupOfLocallyToricModel : Prop := Desingularization.SemistableModelConstruction.ToricModels.ExistsLocallyToricModelSchemeForm.{u} → ExistsGoodNormalizedBlowupOfCharZero.{u}

theorem strongSemistableReduction_residueCharZero_of_noDefect (hN : GaussRingIntegralClosureFiniteOfCharZero.{u}) (hQE : Desingularization.SemistableModelConstruction.ToricModels.NoetherianQuasiExcellentOfResidueCharZero.{u})
    (hLR : Desingularization.StrictLogResolutionTheorem.{u}) (hH : Desingularization.SemistableModelConstruction.ToricModels.LogResolutionHypothesesOfSpecialFiber.{u}) (hK : Desingularization.SemistableModelConstruction.ToricModels.ExistsKummerNormalizedBaseChange.{u})
    (hD : GoodNormalizedBlowupOfLocallyToricModel.{u}) (hS : exists_semistableRefinement_charZero.{u}) (hW : ExistsSemistableBlowupFormOfRefinement.{u}) (hLD : ExistsLogChartsOfSemistableBlowupForm.{u})
    (hBr : SemistableReductionEtaleLocallyStandardOfLogCharts.{u}) : SemistableReductionEtaleLocallyStandardOfResidueCharZero.{u} :=
  strongSemistableReduction_residueCharZero_of_knudsenMumfordWaterman (hD (Desingularization.SemistableModelConstruction.ToricModels.schemeForm_of_logResolution_of_kummerNormal (Desingularization.SemistableModelConstruction.ToricModels.logResolution_of_strictLogResolutionTheorem hQE hLR hH) hK)) hS hW hLD hBr (groundConditionOfResidueCharZero_of_noDefect hN)
    Desingularization.SemistableReduction.RationalConeComplexes.knudsenMumfordWaterman

theorem strongSemistableReduction_residueCharZero_of_resolution (hR : CharZeroLocalUniformizationMonomialDenominators.{u}) (hQE : Desingularization.SemistableModelConstruction.ToricModels.NoetherianQuasiExcellentOfResidueCharZero.{u})
    (hLR : Desingularization.StrictLogResolutionTheorem.{u}) (hH : Desingularization.SemistableModelConstruction.ToricModels.LogResolutionHypothesesOfSpecialFiber.{u}) (hK : Desingularization.SemistableModelConstruction.ToricModels.ExistsKummerNormalizedBaseChange.{u})
    (hD : GoodNormalizedBlowupOfLocallyToricModel.{u}) (hS : exists_semistableRefinement_charZero.{u}) (hW : ExistsSemistableBlowupFormOfRefinement.{u}) (hLD : ExistsLogChartsOfSemistableBlowupForm.{u})
    (hBr : SemistableReductionEtaleLocallyStandardOfLogCharts.{u}) : SemistableReductionEtaleLocallyStandardOfResidueCharZero.{u} :=
  strongSemistableReduction_residueCharZero_of_noDefect (noDefect_of_localUniformization hR) hQE hLR hH hK hD hS hW hLD hBr

theorem semistableReduction_residueCharZero_of_resolution (hR : CharZeroLocalUniformizationMonomialDenominators.{u}) (hQE : Desingularization.SemistableModelConstruction.ToricModels.NoetherianQuasiExcellentOfResidueCharZero.{u})
    (hLR : Desingularization.StrictLogResolutionTheorem.{u}) (hH : Desingularization.SemistableModelConstruction.ToricModels.LogResolutionHypothesesOfSpecialFiber.{u}) (hK : Desingularization.SemistableModelConstruction.ToricModels.ExistsKummerNormalizedBaseChange.{u})
    (hD : GoodNormalizedBlowupOfLocallyToricModel.{u}) (hS : exists_semistableRefinement_charZero.{u}) (hW : ExistsSemistableBlowupFormOfRefinement.{u}) (hLD : ExistsLogChartsOfSemistableBlowupForm.{u})
    (hBr : SemistableReductionEtaleLocallyStandardOfLogCharts.{u}) : SemistableReductionOfResidueCharZero.{u} :=
  semistableReduction_residueCharZero_of_strong (strongSemistableReduction_residueCharZero_of_resolution hR hQE hLR hH hK hD hS hW hLD hBr)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
