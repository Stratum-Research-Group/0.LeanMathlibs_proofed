import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.KrullDimResidueTranscendence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormFieldTranscendenceDegree
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseMaximalIdealQuotient
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ComapSubalgebraFlatness
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizingCurve
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartSpreading
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VerticalPointDimensionFormula
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem aeval_mem_of_valuation_coeff_lt_one (R : Subalgebra g.vE.integer K) {σ : Type} (P : MvPolynomial σ g.Eb) (hP : ∀ m, g.vE (P.coeff m) < 1)
    (w : σ → K) (hw : ∀ i, w i ∈ R) : MvPolynomial.aeval w P ∈ R := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact R.sum_mem fun m _ => R.mul_mem (R.algebraMap_mem (⟨P.coeff m, (hP m).le⟩ : g.vE.integer))
    (R.prod_mem fun i _ => R.pow_mem (hw i) _)

theorem isUnit_add_of_mem_maximalIdeal {S : Type*} [CommRing S] [IsLocalRing S] {a b : S} (ha : IsUnit a) (hb : b ∈ IsLocalRing.maximalIdeal S) :
    IsUnit (a + b) := by
  by_contra hn
  have h1 : a + b ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.mem_maximalIdeal _).2 hn
  have h2 := (IsLocalRing.maximalIdeal S).sub_mem h1 hb
  rw [add_sub_cancel_right] at h2
  exact (IsLocalRing.mem_maximalIdeal _).1 h2 ha

theorem isResidueTranscendenceBasis_embedding (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) [IsLocalRing R] [IsLocalRing (L.comapSubalgebra R)]
    (hV : ∀ c : g.Eb, g.vE c < 1 → algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
    (hdec : ∀ r : R, ∃ s : L.comapSubalgebra R, r - L.comapSubalgebraHom R s ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseMaximalIdealSpan R) {d : ℕ} (W : Fin d → L.comapSubalgebra R)
    (h1 : ∀ Q : MvPolynomial (Fin d) kk, Q ≠ 0 → IsUnit (MvPolynomial.aeval W Q))
    (h2 : ∀ f : L.comapSubalgebra R, ∃ Q : MvPolynomial (Option (Fin d)) kk, Q ≠ 0 ∧
        MvPolynomial.aeval (fun o => Option.elim o f W) Q ∈ IsLocalRing.maximalIdeal (L.comapSubalgebra R)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsResidueTranscendenceBasis R (fun i => L.incl (W i)) := by
  constructor
  · intro P hP
    obtain ⟨Q, hQ0, hsm⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.exists_sub_map_valuation_coeff_lt_one_of_isPrimitive P hP
    have hw : ∀ i, L.incl (W i) ∈ R := fun i => (W i).2
    let x1 : R := L.comapSubalgebraHom R (MvPolynomial.aeval W Q)
    let x2 : R := ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.aeval_mem_of_valuation_coeff_lt_one R _ hsm (fun i => L.incl (W i)) hw⟩
    have hx2 : x2 ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseMaximalIdealSpan R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.mem_baseMaximalIdealSpan_of_eq_aeval R _ hsm (fun i => L.incl (W i)) hw x2 rfl
    have hu : IsUnit (x1 + x2) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.isUnit_add_of_mem_maximalIdeal ((h1 Q hQ0).map (L.comapSubalgebraHom R)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseMaximalIdealSpan_le_maximalIdeal R hV hx2)
    have e1 : (x1 : K) = MvPolynomial.aeval (fun i => L.incl (W i)) (MvPolynomial.map (algebraMap kk g.Eb) Q) := by
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.coe_eval₂_baseFieldHom L R (fun i => L.comapSubalgebraHom R (W i)) Q
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.eval₂_comapSubalgebraHom_eq] at this
      exact this
    have e : ((x1 + x2 : R) : K) = MvPolynomial.aeval (fun i => L.incl (W i)) P := by
      show (x1 : K) + MvPolynomial.aeval (fun i => L.incl (W i)) (P - MvPolynomial.map (algebraMap kk g.Eb) Q) = _
      rw [e1, map_sub, add_sub_cancel]
    have h := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem R (x1 + x2)).1 hu
    rw [e] at h
    exact ⟨e ▸ (x1 + x2).2, h.1, h.2⟩
  · intro f hf
    obtain ⟨s, hs⟩ := hdec ⟨f, hf⟩
    obtain ⟨Q, hQ0, hQm⟩ := h2 s
    refine ⟨MvPolynomial.map (algebraMap kk g.Eb) Q, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.isPrimitive_map Q hQ0, ?_⟩
    let wf : Option (Fin d) → R := fun o => o.elim ⟨f, hf⟩ (fun i => L.comapSubalgebraHom R (W i))
    have hc := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.eval₂_sub_eval₂_mem_baseMaximalIdealSpan L R wf (fun o => L.comapSubalgebraHom R (o.elim s W)) (fun o => by
      cases o with
      | none => exact hs
      | some i => show L.comapSubalgebraHom R (W i) - L.comapSubalgebraHom R (W i) ∈ _; rw [sub_self]; exact Ideal.zero_mem _) Q
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.eval₂_comapSubalgebraHom_eq] at hc
    have hm : L.comapSubalgebraHom R (MvPolynomial.aeval (fun o => Option.elim o s W) Q) ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal _).2 fun hu => (IsLocalRing.mem_maximalIdeal _).1 hQm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isUnit_of_isUnit_comapSubalgebraHom L R _ hu)
    have hx := (IsLocalRing.maximalIdeal R).add_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseMaximalIdealSpan_le_maximalIdeal R hV hc) hm
    rw [sub_add_cancel] at hx
    have e := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.coe_eval₂_baseFieldHom L R wf Q
    have ew : (fun o => ((wf o : R) : K)) = fun o => Option.elim o f (fun i => L.incl (W i)) := by
      funext o; cases o <;> rfl
    rw [ew] at e
    rw [← e]
    exact ⟨Subtype.property _, fun hu => (IsLocalRing.mem_maximalIdeal _).1 hx ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem R _).2 ⟨hu.2.1, hu.2.2⟩)⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula

theorem dimensionFormulaVerticalPoint_valuation {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DimensionFormulaVerticalPoint g.vE := by
  intro K _ _ R _ n hR hn hv
  obtain ⟨A, hA, p, hp, hRe⟩ := hR
  obtain ⟨c, hc0, hc⟩ := hv
  have hV : ∀ c' : g.Eb, g.vE c' < 1 → algebraMap g.Eb K c' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := fun c' h => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.algebraMap_mem_nonunitsIn_of_valuation_lt_one R hc0 hc h
  have hAR : A ≤ R := fun x hx => by rw [hRe]; exact Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨L₁, h1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallyLevelFormIsLocalizationOfFG_of_existsFGSubalgebra Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsFGSubalgebraLocalizingToLevelRing kk g K A hA.1 hA.2.1
  obtain ⟨L, h12, hch, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} L₁ A hA.1 0
  obtain ⟨A', hfg, hfr, hloc⟩ := h1 L h12
  have hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsChartSpread L A A' := ⟨hfg, hfr, hloc⟩
  obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.exists_trdeg_eq_natCast_of_fg hfg hfr
  have hϖ := hV L.ϖ L.lt
  have hN' : N = n + 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.trdeg_formField_eq_trdeg_add_one hA.2.2 hch hS hN (fun h => hϖ.2 ⟨hϖ.1,
    fun e => L.ne ((algebraMap g.Eb K).injective (by rw [e, map_zero])), hAR h⟩) hn
  have hmod : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) A' := hloc
  have hq : (p.comap (L.comapSubalgebraHom A)).IsPrime := Ideal.comap_isPrime _ _
  have e1 : L.comapSubalgebra R = Desingularization.LogRegularModels.localizationAt A' ((p.comap (L.comapSubalgebraHom A)).comap (Subalgebra.inclusion hmod.le)) := by
    rw [hRe, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hp]; exact hmod.localizationAt_eq hq
  haveI hq' : ((p.comap (L.comapSubalgebraHom A)).comap (Subalgebra.inclusion hmod.le)).IsPrime := Ideal.comap_isPrime _ _
  have hle : A' ≤ L.comapSubalgebra R := fun x hx => hAR (hmod.le hx)
  have hl := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isLocalization_of_eq_localizationAt A' (L.comapSubalgebra R) _ hq' e1 hle
  haveI : IsLocalRing (L.comapSubalgebra R) := by rw [hRe]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_comapSubalgebra_localizationAt L hp
  haveI : IsNoetherianRing (L.comapSubalgebra R) := by rw [hRe]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isNoetherianRing_comapSubalgebra_localizationAt L A hA.1 hch p hp
  obtain ⟨h', d, hdim, htr, hsum⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.ringKrullDim_add_trdeg_residueField_eq hfg hfr hN _ hle hl
  obtain ⟨W, hW1, hW2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.exists_lifts_transcendenceBasis_residueField htr
  have ht0 : (⟨L.formUniformizer, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.formUniformizer_mem_comapSubalgebra L R⟩ : L.comapSubalgebra R) ≠ 0 := fun e => L.formUniformizer_ne_zero_of_form (congrArg Subtype.val e)
  have htm : (⟨L.formUniformizer, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.formUniformizer_mem_comapSubalgebra L R⟩ : L.comapSubalgebra R) ∈ IsLocalRing.maximalIdeal (L.comapSubalgebra R) :=
    (IsLocalRing.mem_maximalIdeal _).2 fun hu => by
      have h := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem R _).1 (hu.map (L.comapSubalgebraHom R))
      have e : ((L.comapSubalgebraHom R ⟨L.formUniformizer, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.formUniformizer_mem_comapSubalgebra L R⟩ : R) : K) = algebraMap g.Eb K L.ϖ := L.embedding_formUniformizer_eq_uniformizer
      rw [e] at h
      exact hϖ.2 ⟨hϖ.1, h.1, h.2⟩
  obtain ⟨h, hh', hqd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.exists_ringKrullDim_quotient_span_singleton_add_one ht0 htm hdim
  refine ⟨h, d, fun i => L.incl (W i), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.isResidueTranscendenceBasis_embedding L R hV (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.exists_sub_comapSubalgebraHom_mem_baseMaximalIdealSpan L A p hp hch R hRe hV) W hW1 hW2, by omega, ?_⟩
  obtain ⟨e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.nonempty_ringEquiv_quotient_baseMaximalIdealSpan L A p hp hch R hRe hV
  show ringKrullDim (R ⧸ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseMaximalIdealSpan R) = h
  rw [← ringKrullDim_eq_of_ringEquiv e]
  exact hqd

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
