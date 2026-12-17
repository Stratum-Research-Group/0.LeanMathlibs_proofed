import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.UnitQuotientOfRelation
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.GaussValuation
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.IntegrallyClosedPolynomialRings
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.SemistablePolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.BoundedSubalgebras
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.ResidueTranscendence
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem fg_and_exists_div_of_etale_semistablePolynomialRing {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K] {n : ℕ}
    {w : Valuation K ℝ≥0} (hw : ∀ a : C, w (algebraMap C K a) = vC a) {W : Fin n → K}
    (hres : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC w W) (hb : IsTranscendenceBasis C W) (π : vC.integer)
    (E : Subalgebra vC.integer K) (f : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vC.integer 0 0 n π →ₐ[vC.integer] E) (hf : f.toRingHom.Etale)
    (hWf : ∀ l, ((f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.residueVar vC.integer 0 0 n π l) : E) : K) = W l)
    (hE1 : ∀ e ∈ E, w e ≤ 1) (hfr : ∀ z : K, ∃ a ∈ E, ∃ b ∈ E, z = a / b) :
    E.FG ∧ ∀ g : K, w g ≤ 1 → ∃ a ∈ E, ∃ b ∈ E, w b = 1 ∧ g = a / b := by
  have hdom := isDomain_semistablePolynomialRing vC.integer n π
  have hicP := isIntegrallyClosed_semistablePolynomialRing vC.integer n π
  have hft := finiteType_semistablePolynomialRing vC.integer 0 0 n π
  letI : Algebra (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vC.integer 0 0 n π) E := f.toRingHom.toAlgebra
  haveI : Algebra.Etale (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vC.integer 0 0 n π) E := hf
  haveI : IsScalarTower vC.integer (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vC.integer 0 0 n π) E :=
    IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  constructor
  · rw [Subalgebra.fg_iff_finiteType]
    exact Algebra.FiniteType.trans (S := Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vC.integer 0 0 n π) hft inferInstance
  let φ : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vC.integer 0 0 n π →+* K :=
    (algebraMap E K).comp (algebraMap (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vC.integer 0 0 n π) E)
  have hφ : ∀ Q : MvPolynomial (Fin n) C, (∀ d, vC (Q.coeff d) ≤ 1) → ∃ a, φ a = MvPolynomial.aeval W Q := by
    intro Q hQ
    obtain ⟨a, ha⟩ := aeval_mem_of_valuation_coeff_le_one W (E.val.comp f).range
      (fun l => ⟨Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.residueVar vC.integer 0 0 n π l, hWf l⟩) Q hQ
    exact ⟨a, ha⟩
  haveI : Algebra.IsAlgebraic (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vC.integer 0 0 n π) E := by
    refine ⟨fun e => ?_⟩
    obtain ⟨p, hp0, i, hi⟩ := exists_eval₂_eq_zero_valuation_coeff_eq_one hw hres hb φ hφ (e : K)
    refine ⟨p, ?_, ?_⟩
    · rintro rfl
      simp at hi
    · apply Subtype.val_injective
      show algebraMap E K (aeval e p) = 0
      rw [aeval_def, hom_eval₂]
      exact hp0
  haveI : IsIntegrallyClosed E := isIntegrallyClosed_of_etale (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vC.integer 0 0 n π) E
  haveI : FaithfulSMul E K := (faithfulSMul_iff_algebraMap_injective E K).mpr Subtype.val_injective
  haveI : IsFractionRing E K := IsFractionRing.of_field E K fun z => by
    obtain ⟨a, ha, b, hb, h⟩ := hfr z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩
  intro g hg
  obtain ⟨p, hp0, i, hi⟩ := exists_eval₂_eq_zero_valuation_coeff_eq_one hw hres hb φ hφ g
  obtain ⟨a, b, hb1, hgab⟩ := exists_eq_div_valuation_eq_one_of_aeval_eq_zero (A := E) w (fun a => hE1 _ a.2)
    (fun z hz => IsIntegrallyClosed.isIntegral_iff.mp hz) g hg _
    (p.map (algebraMap (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vC.integer 0 0 n π) E)) le_rfl
    (by rw [aeval_def, eval₂_map]; exact hp0) ⟨i, by rw [coeff_map]; exact hi⟩
  exact ⟨a, a.2, b, b.2, hb1, hgab⟩

theorem valuationRing_essFiniteType_of_etaleCharts : ValuationRingEssFiniteTypeOfEtaleCharts.{u} := by
  intro C _ vC hg hR K _ _ n t w ht hK hw hres
  obtain ⟨r, s, c, hr, hs, htr, H⟩ := hR K w ⟨hK, hw⟩
  obtain ⟨rfl, rfl, rfl⟩ := trdeg_eq_residueFieldTrdeg_of_isResidueAlgIndependent ht hres hs htr
  obtain ⟨A, hAfg, hA1, hAfr⟩ := exists_fg_subalgebra_valuation_le_one_isFractionRing hw hg.2.1 hK
  obtain ⟨π, R, x, y, W, hchart, -, -⟩ := H A hAfg hA1 hAfr ∅ (by simp)
  obtain ⟨-, -, ⟨E, f, hf, -, -, hWf, hE1, hRE⟩, hfr, -, -, hWres, -⟩ := hchart
  have hb := isTranscendenceBasis_of_isResidueAlgIndependent hw ht hWres
  have hfrE : ∀ z : K, ∃ a ∈ E, ∃ b ∈ E, z = a / b := by
    intro z
    obtain ⟨x, y, -, hxy⟩ := IsFractionRing.div_surjective (A := R) z
    obtain ⟨a1, ha1, b1, hb1, -, e1⟩ := (hRE x).mp x.2
    obtain ⟨a2, ha2, b2, hb2, -, e2⟩ := (hRE y).mp y.2
    refine ⟨a1 * b2, E.mul_mem ha1 hb2, b1 * a2, E.mul_mem hb1 ha2, ?_⟩
    rw [← hxy]
    show (x : K) / (y : K) = _
    rw [e1, e2, div_div_div_eq]
  obtain ⟨h1, h2⟩ := fg_and_exists_div_of_etale_semistablePolynomialRing hw hWres hb π E f hf hWf hE1 hfrE
  exact ⟨E, h1, hE1, h2⟩

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
