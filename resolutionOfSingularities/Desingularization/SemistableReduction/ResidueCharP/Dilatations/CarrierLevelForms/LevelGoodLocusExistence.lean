import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelGoodLocus
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FiniteNonunitMonomialIdeals
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FrameGoodLocus
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers

variable {kk : Type u} [Field kk]

def LevelFormLogChartedOfGoodLocus (g : RankOneBase kk) : Prop :=
  ∀ A : LocalizedFrame g.vE, EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ S ∈ L.formSpace (frameGoodLocus A), IsLogChartPoint L (L.formSpace (frameGoodLocus A)) S

theorem finite_setOf_isStratum {g : RankOneBase kk} (lB : ∀ L : DiscreteSubfield g, SpecLocalizationProperties L.valuation) (A : LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (hv : IsSeparatedVariety (L.formSpace A.variety)) (φs : IdealSheaf L.valuation L.FormField) :
    {ξ | IsStratum A L φs ξ}.Finite := by
  obtain ⟨⟨t, htf, -, hch, hcov⟩, -⟩ := hv
  have hπ0 : L.uniformizerForm ≠ 0 := by
    intro h
    have h1 : L.subfieldUniformizer = 0 := (map_eq_zero (algebraMap L.E L.FormField)).1 h
    exact L.ne (congrArg Subtype.val h1)
  refine (htf.biUnion fun A' hA' => finite_setOf_nonunits_eq_span_monomials (lB L.toDiscreteSubfieldOver) ((isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver).isNoetherianRing_of_fg A' (hch A' hA').1)
    (A'.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer) : L.uniformizerForm ∈ A') hπ0).subset ?_
  rintro ξ ⟨⟨hξ, -⟩, -, hm⟩
  rw [hcov] at hξ
  obtain ⟨A', hA', hξA⟩ := Set.mem_iUnion₂.1 hξ
  exact Set.mem_biUnion hA' ⟨hξA, hm⟩

theorem levelGoodLocusData_of_isStrictlyStable {g : RankOneBase kk} (oB : SpecLocalizationProperties g.vE) (oI : IdealSheafProperties g.vE) (lB : ∀ L : DiscreteSubfield g, SpecLocalizationProperties L.valuation) (A : LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (hOK : IsAdmissibleLevel A L) (hCa : CarriersHaveLevelForms A L)
    {φ : IdealSheaf g.vE A.K} (hSt : A.IsStableIdeal φ) (hSS : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c φ) (hg : ∀ R ∈ A.variety, (1 : A.K) ∈ φ R ↔ HasLogCoordinates A.F.π R)
    {φs : IdealSheaf L.valuation L.FormField} (hidl : IsCoherentIdealSheaf (L.formSpace A.variety) φs) (hφs : ∀ R ∈ A.variety, φs (L.restrictSubalgebra R) = L.restrictSet (φ R))
    (hlg : ∀ S ∈ L.formSpace (frameGoodLocus A), IsLogChartPoint L (L.formSpace (frameGoodLocus A)) S) : LevelGoodLocusData A L φs := by
  have hone : ∀ R ∈ A.variety, (1 : L.FormField) ∈ φs (L.restrictSubalgebra R) ↔ HasLogCoordinates A.F.π R := by
    intro R hR
    rw [hφs R hR, ← hg R hR]
    show L.incl 1 ∈ φ R ↔ _
    rw [map_one]
  have hG : goodLocus A L φs = L.formSpace (frameGoodLocus A) := by
    ext S
    constructor
    · rintro ⟨⟨R, hR, rfl⟩, h1⟩
      exact ⟨R, ⟨hR, (hone R hR).1 h1⟩, rfl⟩
    · rintro ⟨R, ⟨hR, h1⟩, rfl⟩
      exact ⟨⟨R, hR, rfl⟩, (hone R hR).2 h1⟩
  have hpow := containsUniformizerPow_formSpace_of_isStableIdeal oI A L hSt hφs
  refine ⟨⟨hidl, hpow, isStrictlyStable_formSpace_of_isStrictlyStable oB A L hOK hSS hφs⟩, ?_, ?_, ?_, finite_setOf_isStratum lB A L hOK.var φs, hCa⟩
  · rw [hG]; exact hlg
  · rintro _ ⟨R, hR, rfl⟩ hU
    refine ⟨⟨R, hR, rfl⟩, ?_⟩
    obtain ⟨N, hN⟩ := hpow
    have h1 := hN _ ⟨R, hR, rfl⟩
    rw [hφs R hR] at h1 ⊢
    obtain ⟨A₀, S, -, -, -, -, -, hS⟩ := exists_isAffineChart_finite_span_eq A.F.var hSt.1.1 hR
    have h2 : L.incl (L.uniformizerForm ^ N) ∈ φ R := h1
    show L.incl 1 ∈ φ R
    rw [hS] at h2 ⊢
    have h3 : L.incl (L.uniformizerForm⁻¹ ^ N) ∈ R := by
      rw [map_pow]; exact R.pow_mem hU.2.2 N
    have := Submodule.smul_mem (Submodule.span R S) (⟨_, h3⟩ : R) h2
    rw [Subalgebra.smul_def, smul_eq_mul, ← map_mul, ← mul_pow, inv_mul_cancel₀ hU.2.1, one_pow] at this
    exact this
  · intro R hR
    rw [← hone R hR]
    exact ⟨fun h => ⟨⟨R, hR, rfl⟩, h⟩, fun h => h.2⟩

end Desingularization.SemistableReduction.LevelIdeals
