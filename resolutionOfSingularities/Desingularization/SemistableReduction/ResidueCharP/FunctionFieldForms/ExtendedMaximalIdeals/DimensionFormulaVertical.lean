import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.TranscendenceDegreeFormField
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.UniformizerQuotient
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RestrictedSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ArchimedeanRestriction
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocallyGeneratedIdeal
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HorizontalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BareResidueField
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.PropertiesAtAllLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VerticalPointDimensionFormula
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MaximalIdealSpan
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem aeval_mem_of_valuation_coeff_le_one (R : Subalgebra g.vE.integer K) {σ : Type} (P : MvPolynomial σ g.Eb) (hP : ∀ m, g.vE (P.coeff m) ≤ 1)
    (w : σ → K) (hw : ∀ i, w i ∈ R) : MvPolynomial.aeval w P ∈ R := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact R.sum_mem fun m _ => R.mul_mem (R.algebraMap_mem (⟨P.coeff m, hP m⟩ : g.vE.integer))
    (R.prod_mem fun i _ => R.pow_mem (hw i) _)

theorem isUnit_add_of_mem_maximalIdeal {S : Type*} [CommRing S] [IsLocalRing S] {a b : S} (ha : IsUnit a) (hb : b ∈ IsLocalRing.maximalIdeal S) :
    IsUnit (a + b) := by
  by_contra hn
  have h1 : a + b ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.mem_maximalIdeal _).2 hn
  have h2 := (IsLocalRing.maximalIdeal S).sub_mem h1 hb
  rw [add_sub_cancel_right] at h2
  exact (IsLocalRing.mem_maximalIdeal _).1 h2 ha

theorem isResidueTranscendenceBasis_inclusion (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) [IsLocalRing R]
    (hV : ∀ c : g.Eb, g.vE c < 1 → algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
    (hdec : ∀ r : R, ∃ s : L.restrictSubalgebra R, r - L.restrictSubalgebraHom R s ∈ maximalIdealSpan R) {d : ℕ} (W : Fin d → L.FormField)
    (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsResidueTranscendenceBasis (L.restrictSubalgebra R) W) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsResidueTranscendenceBasis R (fun i => L.incl (W i)) := by
  have hX : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive L.valuation (MvPolynomial.X i : MvPolynomial (Fin d) L.E) := fun i =>
    ⟨fun m => by rw [MvPolynomial.coeff_X']; split_ifs <;> simp, ⟨Finsupp.single i 1, by rw [MvPolynomial.coeff_X]; simp⟩⟩
  have hWm : ∀ i, W i ∈ L.restrictSubalgebra R := fun i => by
    have := (hW.1 _ (hX i)).1
    rwa [MvPolynomial.aeval_X] at this
  constructor
  · intro P hP
    obtain ⟨Q, hQp, hsm⟩ := exists_isPrimitive_sub_valuation_coeff_lt_one L P hP
    have hu := hW.1 Q hQp
    let x1 : R := ⟨L.incl (MvPolynomial.aeval W Q), hu.1⟩
    have hx1 : IsUnit x1 := (subalgebra_isUnit_iff R x1).2 ⟨(map_ne_zero L.incl).2 hu.2.1, by
      show (L.incl (MvPolynomial.aeval W Q))⁻¹ ∈ R
      rw [← map_inv₀]; exact hu.2.2⟩
    let x2 : R := ⟨_, aeval_mem_of_valuation_coeff_le_one R _ (fun m => (hsm m).le) (fun i => L.incl (W i)) hWm⟩
    have hx2 : x2 ∈ maximalIdealSpan R := mem_maximalIdealSpan_of_eq_aeval R _ hsm (fun i => L.incl (W i)) hWm x2 rfl
    have hu2 : IsUnit (x1 + x2) := isUnit_add_of_mem_maximalIdeal hx1 (maximalIdealSpan_le_maximalIdeal R hV hx2)
    have e : ((x1 + x2 : R) : K) = MvPolynomial.aeval (fun i => L.incl (W i)) P := by
      show L.incl (MvPolynomial.aeval W Q) +
        MvPolynomial.aeval (fun i => L.incl (W i)) (P - MvPolynomial.map L.E.subtype Q) = _
      rw [inclusion_aeval, map_sub, add_sub_cancel]
    have h := (subalgebra_isUnit_iff R (x1 + x2)).1 hu2
    rw [e] at h
    exact ⟨e ▸ (x1 + x2).2, h.1, h.2⟩
  · intro f hf
    obtain ⟨s, hs⟩ := hdec ⟨f, hf⟩
    obtain ⟨q, hq, hqm⟩ := hW.2 s s.2
    refine ⟨MvPolynomial.map L.E.subtype q, isPrimitive_map_subtype L q hq, ?_⟩
    let wf : Option (Fin d) → R := fun o => o.elim ⟨f, hf⟩ (fun i => ⟨L.incl (W i), hWm i⟩)
    let ws : Option (Fin d) → R := fun o => o.elim (L.restrictSubalgebraHom R s) (fun i => ⟨L.incl (W i), hWm i⟩)
    let y : R := ⟨_, hqm.1⟩
    have hy : y ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 fun hu => hqm.2 (by
      obtain ⟨h1, h2⟩ := (subalgebra_isUnit_iff R y).1 hu
      refine ⟨hqm.1, fun h0 => h1 (by show L.incl _ = 0; rw [h0, map_zero]), ?_⟩
      show L.incl _ ∈ R
      rw [map_inv₀]; exact h2)
    have hc : ∀ o, wf o - ws o ∈ maximalIdealSpan R := fun o => by
      cases o with
      | none => exact hs
      | some i =>
        show (⟨L.incl (W i), hWm i⟩ : R) - ⟨L.incl (W i), hWm i⟩ ∈ _
        rw [sub_self]; exact Ideal.zero_mem _
    have hqi : ∀ m, g.vE ((MvPolynomial.map L.E.subtype q).coeff m) ≤ 1 := (isPrimitive_map_subtype L q hq).1
    have hA : MvPolynomial.aeval (fun o => ((wf o : R) : K)) (MvPolynomial.map L.E.subtype q) ∈ R :=
      aeval_mem_of_valuation_coeff_le_one R _ hqi _ (fun o => (wf o).2)
    let z : R := ⟨_, hA⟩
    have ews : (fun o => ((ws o : R) : K)) = fun o => L.incl (Option.elim o (s : L.FormField) W) := by
      funext o; cases o <;> rfl
    have hzy : z - y ∈ maximalIdealSpan R := mem_maximalIdealSpan_of_aeval_sub_of_sub_mem R wf ws hc _ hqi (z - y) (by
      show MvPolynomial.aeval (fun o => ((wf o : R) : K)) (MvPolynomial.map L.E.subtype q) -
        L.incl (MvPolynomial.aeval (fun o => Option.elim o (s : L.FormField) W) q) = _
      rw [ews, ← inclusion_aeval])
    have hzm : z ∈ IsLocalRing.maximalIdeal R := by
      have := (IsLocalRing.maximalIdeal R).add_mem (maximalIdealSpan_le_maximalIdeal R hV hzy) hy
      rwa [sub_add_cancel] at this
    have ewf : (fun o => ((wf o : R) : K)) = fun o => Option.elim o f (fun i => L.incl (W i)) := by
      funext o; cases o <;> rfl
    rw [← ewf]
    exact ⟨hA, fun hu => (IsLocalRing.mem_maximalIdeal _).1 hzm ((subalgebra_isUnit_iff R z).2 ⟨hu.2.1, hu.2.2⟩)⟩

theorem span_uniformizerForm_eq_span_valuation_lt_one (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) :
    Ideal.span {(⟨L.uniformizerForm, uniformizerForm_mem_restrictSubalgebra L R⟩ : L.restrictSubalgebra R)} =
      Ideal.span {x : L.restrictSubalgebra R | ∃ c : L.E, L.valuation c < 1 ∧ (x : L.FormField) = algebraMap L.E L.FormField c} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨L.subfieldUniformizer, L.lt, rfl⟩
  · rw [Ideal.span_le]
    rintro x ⟨c, hc, e⟩
    obtain ⟨y, hyE, hy1, hcy⟩ := L.unif (c : g.Eb) c.2 hc
    have hyR : algebraMap L.E L.FormField ⟨y, hyE⟩ ∈ L.restrictSubalgebra R := by
      show L.incl (algebraMap L.E L.FormField ⟨y, hyE⟩) ∈ R
      rw [L.compat]
      exact R.algebraMap_mem (⟨y, hy1⟩ : g.vE.integer)
    have hx : x = (⟨L.uniformizerForm, uniformizerForm_mem_restrictSubalgebra L R⟩ : L.restrictSubalgebra R) * ⟨_, hyR⟩ := by
      apply Subtype.ext
      have hc' : c = L.subfieldUniformizer * ⟨y, hyE⟩ := Subtype.ext hcy
      show (x : L.FormField) = L.uniformizerForm * algebraMap L.E L.FormField ⟨y, hyE⟩
      rw [e, hc', map_mul]
      rfl
    rw [hx]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

end Desingularization.SemistableReduction.LevelIdeals.MaximalIdealSpan

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.MaximalIdealSpan

theorem dimensionFormulaVerticalPoint_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DimensionFormulaVerticalPoint g.vE := by
  intro K _ _ R _ n hR hn hv
  obtain ⟨A, hA, p, hp, hRe⟩ := hR
  obtain ⟨c, hc0, hc⟩ := hv
  haveI := hp
  have hV : ∀ c' : g.Eb, g.vE c' < 1 → algebraMap g.Eb K c' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := fun c' h => algebraMap_mem_nonunitsIn_of_valuation_lt_one R hc0 hc h
  obtain ⟨L, hch, -⟩ := HeightOneLocalization.exists_isChartDefinedOverForm_of_finset A hA ∅
  have e1 : L.restrictSubalgebra R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A)) := by rw [hRe]; exact restrictSubalgebra_localizationAt_eq L hch hp
  have hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (L.restrictSubalgebra R) :=
    ⟨L.restrictSubalgebra A, isAffineChart_restrictSubalgebra L A hA hch, p.comap (L.restrictSubalgebraHom A), Ideal.comap_isPrime _ _, e1⟩
  haveI : IsLocalRing (L.restrictSubalgebra R) := by rw [hRe]; exact isLocalRing_restrictSubalgebra_localizationAt L hp
  have htr : Algebra.trdeg L.E L.FormField = n := by rw [trdeg_subfield_formField_eq L, hn]
  have hpi0 : L.subfieldUniformizer ≠ 0 := fun h => L.ne (congrArg Subtype.val h)
  obtain ⟨h, d, W, hW, hsum, hdim⟩ := dimensionFormulaVerticalPoint_atAllLevels kk g g.E₀ L.toDiscreteSubfieldOver L.FormField (L.restrictSubalgebra R) n hPt htr
    ⟨L.subfieldUniformizer, hpi0, LevelIdeal.uniformizerForm_mem_nonunitsIn_of_isVertical L (hV g.π g.π_lt)⟩
  refine ⟨h, d, fun i => L.incl (W i), isResidueTranscendenceBasis_inclusion L R hV (exists_sub_restrictSubalgebraHom_mem_maximalIdealSpan L A p hp hch R hRe hV) W hW, hsum, ?_⟩
  obtain ⟨e⟩ := nonempty_quotient_uniformizerForm_ringEquiv L A p hp hch R hRe hV
  show ringKrullDim (R ⧸ maximalIdealSpan R) = h
  rw [← ringKrullDim_eq_of_ringEquiv e, span_uniformizerForm_eq_span_valuation_lt_one L R]
  exact hdim

end Desingularization.SemistableReduction.LevelIdeals
