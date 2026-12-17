import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.SubalgebraResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ResidueIndependence.MemIdealSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ResidueIndependence.RationalRankResidueTrdeg
noncomputable section
open scoped NNReal
open Polynomial IntermediateField
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueTranscendenceDegree
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AlgebraicResidueExtensions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

abbrev adjoinElement (R : Subalgebra (groundValuationRing k w) Ω) (t : Ω) : Subalgebra (groundValuationRing k w) Ω :=
  R ⊔ Algebra.adjoin (groundValuationRing k w) (insert t (∅ : Set Ω))

theorem valuation_le_one_of_mem_adjoinElement {R : Subalgebra (groundValuationRing k w) Ω} (hRv : R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) {t : Ω} (ht : w t ≤ 1) :
    ∀ f ∈ adjoinElement R t, w f ≤ 1 := by
  intro f hf
  have hle : adjoinElement R t ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) :=
    sup_le hRv (Algebra.adjoin_le (by rintro _ (rfl | h); exacts [ht, h.elim]))
  exact hle hf

theorem le_centerSubalgebra_adjoinElement (R : Subalgebra (groundValuationRing k w) Ω) (t : Ω) : R ≤ localizationAtCenterSubalgebra w (adjoinElement R t) :=
  le_sup_left.trans (le_centerSubalgebra _)

theorem mem_centerSubalgebra_adjoinElement (R : Subalgebra (groundValuationRing k w) Ω) (t : Ω) : t ∈ localizationAtCenterSubalgebra w (adjoinElement R t) :=
  le_centerSubalgebra _ ((le_sup_right : _ ≤ adjoinElement R t) (Algebra.subset_adjoin (Set.mem_insert _ _)))

theorem memIdealSpanSupMaximalIdealOfBase_of_isResidueMinpolyLift {R : Subalgebra (groundValuationRing k w) Ω} (hRv : R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) {ι ι' : Type} [Fintype ι] [Fintype ι']
    {u : ι → Ω} {u' : ι' → Ω} (hgen : ∀ f ∈ R, w f < 1 → MemIdealSpanSupMaximalIdealOfBase R u f) {t : Ω} (ht : w t ≤ 1) {h : Polynomial Ω}
    (hm : IsResidueMinpolyLift w R t h) (hu' : ∀ i, u' i ∈ localizationAtCenterSubalgebra w (adjoinElement R t) ∧ w (u' i) < 1)
    (huu : ∀ i, MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w (adjoinElement R t)) u' (u i)) (hh : MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w (adjoinElement R t)) u' (h.eval t)) :
    ∀ f ∈ localizationAtCenterSubalgebra w (adjoinElement R t), w f < 1 → MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w (adjoinElement R t)) u' f :=
  memIdealSpanSupMaximalIdealOfBase_of_valuation_lt_one rfl (valuation_le_one_of_mem_adjoinElement hRv ht) hu' (fun a ha => ha.elim) fun _ hH h1 =>
    eval_memIdealSpanSupMaximalIdealOfBase_of_isResidueMinpolyLift (le_centerSubalgebra_adjoinElement R t) (mem_centerSubalgebra_adjoinElement R t) hu' (valuation_le_one_of_mem_centerSubalgebra (valuation_le_one_of_mem_adjoinElement hRv ht)) hm hh
      (fun _ hH' h1' => eval_memIdealSpanSupMaximalIdealOfBase_of_coeff_lt_one (le_centerSubalgebra_adjoinElement R t) (mem_centerSubalgebra_adjoinElement R t) huu hgen hH' h1') hH h1

section
variable {κ : Type u} [Field κ] [Algebra (groundValuationRing k w) κ]
  (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →ₐ[groundValuationRing k w] κ) (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1)

include hρ in
theorem memIdealSpanSupMaximalIdealOfBase_of_transcendental {R : Subalgebra (groundValuationRing k w) Ω} (hRv : R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) {ι : Type} [Fintype ι] {u : ι → Ω}
    (hu : ∀ i, u i ∈ R ∧ w (u i) < 1) (hgen : ∀ f ∈ R, w f < 1 → MemIdealSpanSupMaximalIdealOfBase R u f) {t : Ω} (ht : w t ≤ 1)
    (htr : Transcendental (subalgebraResidueField ρ hρ R) (ρ ⟨t, ht⟩)) :
    ∀ f ∈ localizationAtCenterSubalgebra w (adjoinElement R t), w f < 1 → MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w (adjoinElement R t)) u f := by
  refine memIdealSpanSupMaximalIdealOfBase_of_valuation_lt_one rfl (valuation_le_one_of_mem_adjoinElement hRv ht) (fun i => ⟨le_centerSubalgebra_adjoinElement R t (hu i).1, (hu i).2⟩) (fun a ha => ha.elim)
    fun H hH h1 => ?_
  have hF : ∀ f (hf : f ∈ R), ρ ⟨f, hRv hf⟩ ∈ Set.range (algebraMap (subalgebraResidueField ρ hρ R) κ) :=
    fun f hf => ⟨⟨_, residue_mem_subalgebraResidueField ρ hρ hRv hf⟩, rfl⟩
  obtain ⟨q, hq, -, hq0⟩ := exists_aeval_residue_eq_zero_of_valuation_eval_lt_one ρ hρ hRv hF ht hH h1
  have hq' : q = 0 := by_contra fun hne => htr ⟨q, hne, hq⟩
  exact eval_memIdealSpanSupMaximalIdealOfBase_of_coeff_lt_one (le_centerSubalgebra_adjoinElement R t) (mem_centerSubalgebra_adjoinElement R t) (fun j => MemIdealSpanSupMaximalIdealOfBase.generator j) hgen hH (hq0 hq')

include hρ in
theorem exists_isResidueMinpolyLift {R : Subalgebra (groundValuationRing k w) Ω} (hRv : R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) (hc : localizationAtCenterSubalgebra w R = R) {z : Ω}
    (hz : w z ≤ 1) (halg : IsAlgebraic (subalgebraResidueField ρ hρ R) (ρ ⟨z, hz⟩)) : ∃ h, IsResidueMinpolyLift w R z h := by
  have hF : ∀ f (hf : f ∈ R), ρ ⟨f, hRv hf⟩ ∈ Set.range (algebraMap (subalgebraResidueField ρ hρ R) κ) :=
    fun f hf => ⟨⟨_, residue_mem_subalgebraResidueField ρ hρ hRv hf⟩, rfl⟩
  have hint := halg.isIntegral
  have hmon := (minpoly.monic hint).map (algebraMap (subalgebraResidueField ρ hρ R) κ)
  let g : R →+* κ := (ρ.comp (Subalgebra.inclusion hRv)).toRingHom
  have hlift : (minpoly (subalgebraResidueField ρ hρ R) (ρ ⟨z, hz⟩)).map (algebraMap (subalgebraResidueField ρ hρ R) κ) ∈ lifts g := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    obtain ⟨f, hf, hfe⟩ := (mem_subalgebraResidueField_iff ρ hρ hRv hc).1 ((minpoly (subalgebraResidueField ρ hρ R) (ρ ⟨z, hz⟩)).coeff n).2
    exact ⟨⟨f, hf⟩, hfe⟩
  obtain ⟨hL, hLmap, hLdeg, hLmon⟩ := lifts_and_degree_eq_and_monic hlift hmon
  have hinj : Function.Injective (algebraMap R Ω) := fun a b hab => Subtype.ext hab
  have hcoef : ∀ i, (hL.map (algebraMap R Ω)).coeff i ∈ R := fun i => by
    rw [coeff_map]; exact (hL.coeff i).2
  have hdegh : (hL.map (algebraMap R Ω)).degree = (minpoly (subalgebraResidueField ρ hρ R) (ρ ⟨z, hz⟩)).degree := by
    rw [degree_map_eq_of_injective hinj, hLdeg, degree_map]
  refine ⟨hL.map (algebraMap R Ω), hLmon.map _, hcoef, ?_, ?_⟩
  · obtain ⟨Q, hQc, -, hv, hQe⟩ := exists_reduction_eval_eq ρ (fun i => hRv (hcoef i)) hz
    have hQ : Q = (minpoly (subalgebraResidueField ρ hρ R) (ρ ⟨z, hz⟩)).map (algebraMap (subalgebraResidueField ρ hρ R) κ) := by
      ext n; rw [hQc, ← hLmap, Polynomial.coeff_map g]
      show ρ _ = ρ (Subalgebra.inclusion hRv (hL.coeff n))
      exact congrArg ρ (Subtype.ext (coeff_map _ _))
    exact (hρ ⟨_, hv⟩).1 (by rw [hQe, hQ, eval_map, ← aeval_def, minpoly.aeval])
  · intro H hH hdeg h1
    obtain ⟨q, hq, hqd, hq0⟩ := exists_aeval_residue_eq_zero_of_valuation_eval_lt_one ρ hρ hRv hF hz hH h1
    refine hq0 (by_contra fun hne => ?_)
    have := minpoly.degree_le_of_ne_zero (subalgebraResidueField ρ hρ R) (ρ ⟨z, hz⟩) hne hq
    rw [← hdegh] at this
    exact absurd (this.trans hqd) (not_le.2 hdeg)

include hρ in
theorem subalgebraResidueField_centerSubalgebra_adjoinElement {R : Subalgebra (groundValuationRing k w) Ω} (hRv : R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) {t : Ω} (ht : w t ≤ 1) :
    subalgebraResidueField ρ hρ (localizationAtCenterSubalgebra w (adjoinElement R t)) = subalgebraResidueField ρ hρ R ⊔ (baseResidueField ρ hρ)⟮ρ ⟨t, ht⟩⟯ := by
  have hR'v : localizationAtCenterSubalgebra w (adjoinElement R t) ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := valuation_le_one_of_mem_centerSubalgebra (valuation_le_one_of_mem_adjoinElement hRv ht)
  have hval : Subtype.val '' ({f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) | (f : Ω) ∈ R} ∪ {⟨t, ht⟩}) =
      (R : Set Ω) ∪ {t} := by
    rw [Set.image_union, Set.image_singleton]
    congr 1
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hf; exact ⟨⟨f, hRv hf⟩, hf, rfl⟩
  have hadj : Algebra.adjoin (groundValuationRing k w) ((R : Set Ω) ∪ {t}) = adjoinElement R t := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq, adjoinElement, insert_empty_eq]
  have hsup : subalgebraResidueField ρ hρ R ⊔ (baseResidueField ρ hρ)⟮ρ ⟨t, ht⟩⟯ =
      IntermediateField.adjoin (baseResidueField ρ hρ)
        (ρ '' ({f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) | (f : Ω) ∈ R} ∪ {⟨t, ht⟩})) := by
    rw [Set.image_union, Set.image_singleton, IntermediateField.adjoin_union]; rfl
  ext a
  rw [hsup, mem_intermediateField_adjoin_residue_iff ρ hρ, hval, hadj, mem_subalgebraResidueField_iff ρ hρ hR'v (centerSubalgebra_centerSubalgebra _)]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, hR'v hf⟩, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩

end

section
variable {F κ : Type u} [Field F] [Field κ] [Algebra F κ]

theorem trdeg_sup_adjoin_of_isAlgebraic {l : IntermediateField F κ} {a : κ} (h : IsAlgebraic l a) :
    Algebra.trdeg F (l ⊔ F⟮a⟯ : IntermediateField F κ) = Algebra.trdeg F l := by
  refine (trdeg_eq_of_isIntegral (le_sup_left : l ≤ l ⊔ F⟮a⟯) fun b hb => ?_).symm
  have hle : l ⊔ F⟮a⟯ ≤ (algebraicClosure l κ).restrictScalars F := by
    refine sup_le (fun x hx => (algebraicClosure l κ).algebraMap_mem ⟨x, hx⟩) ?_
    rw [IntermediateField.adjoin_simple_le_iff]
    exact mem_algebraicClosure_iff.2 h
  exact (mem_algebraicClosure_iff.1 (hle hb)).isIntegral

end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueTranscendenceDegree
