import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.DescendedIdeal
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.ChartSpecDescent
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.DiscreteValuationRingInteger
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecOfAway
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

private theorem adjoin_adjoin_union {R Y : Type u} [CommSemiring R] [CommRing Y] [Algebra R Y] (s w : Set Y) :
    Algebra.adjoin R (((Algebra.adjoin R s : Subalgebra R Y) : Set Y) ∪ w) = Algebra.adjoin R (s ∪ w) := by
  apply le_antisymm
  · exact Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.adjoin_mono Set.subset_union_left hx)
      (fun x hx => Algebra.subset_adjoin (Or.inr hx)))
  · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Algebra.subset_adjoin)

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_finset_adjoin_union_eq_adjoin_inclusion (M : FunctionFieldFormOver g B K) {A : Subalgebra g.vE.integer K} (hA : IsChartDefinedOverForm M A)
    (hfg : (M.restrictSubalgebra A).FG) (w : Finset M.FormField) :
    ∃ s₁ : Finset M.FormField, Algebra.adjoin g.vE.integer ((A : Set K) ∪ M.incl '' (w : Set M.FormField)) =
        Algebra.adjoin g.vE.integer (M.incl '' (s₁ : Set M.FormField)) ∧
      Algebra.adjoin M.valuation.integer ((M.restrictSubalgebra A : Set M.FormField) ∪ (w : Set M.FormField)) = Algebra.adjoin M.valuation.integer (s₁ : Set M.FormField) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hfg
  have hA' : A = Algebra.adjoin g.vE.integer (M.incl '' (s₀ : Set M.FormField)) := by
    rw [← baseChangeSubalgebra_adjoin, hs₀]; exact hA
  refine ⟨s₀ ∪ w, ?_, ?_⟩
  · rw [Finset.coe_union, Set.image_union, ← adjoin_adjoin_union (M.incl '' (s₀ : Set M.FormField)), ← hA']
  · rw [Finset.coe_union, ← adjoin_adjoin_union (s₀ : Set M.FormField), hs₀]

theorem isChartDefinedOverForm_adjoin_union (h1 : AdjoinHasFormOverSubfield.{u}) (M : FunctionFieldFormOver g B K) {A : Subalgebra g.vE.integer K} (hA : IsChartDefinedOverForm M A)
    (hfg : (M.restrictSubalgebra A).FG) (w : Finset M.FormField) :
    IsChartDefinedOverForm M (Algebra.adjoin g.vE.integer ((A : Set K) ∪ M.incl '' (w : Set M.FormField))) ∧
      M.restrictSubalgebra (Algebra.adjoin g.vE.integer ((A : Set K) ∪ M.incl '' (w : Set M.FormField))) =
        Algebra.adjoin M.valuation.integer ((M.restrictSubalgebra A : Set M.FormField) ∪ (w : Set M.FormField)) := by
  obtain ⟨s₁, e1, e2⟩ := exists_finset_adjoin_union_eq_adjoin_inclusion M hA hfg w
  rw [e1, e2]
  exact h1 kk g B K M s₁

theorem exists_finite_normal_charts_cover (h1 : AdjoinHasFormOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (h5 : ExistsPrimeLyingOverOverSubfield.{u}) (M : FunctionFieldFormOver g B K)
    {A' : Subalgebra g.vE.integer K} (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A') (hl : IsChartDefinedOverForm M A') (s₁ : Finset M.FormField) :
    ∃ 𝒢 : Set (Subalgebra g.vE.integer K), 𝒢.Finite ∧
      (∀ G ∈ 𝒢, IsChartDefinedOverForm M G ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal G ∧ ∀ f ∈ s₁, M.incl f ∈ G) ∧
      ∀ R' ∈ spec A', (∀ f ∈ s₁, M.incl f ∈ R') → ∃ G ∈ 𝒢, G ≤ R' := by
  classical
  have hfg : (M.restrictSubalgebra A').FG := (chartSpecDescends_of_adjoin_of_localization h1 h4 h5 kk g B K M A' hc hl).1.1
  have hdvr : IsDiscreteValuationRing M.valuation.integer := (isDiscreteValuationRingIntegerOfDiscrete M.E M.valuation rfl).1
  have hft : Algebra.FiniteType M.valuation.integer (M.restrictSubalgebra A') := (Subalgebra.fg_iff_finiteType _).1 hfg
  have hno : IsNoetherianRing (M.restrictSubalgebra A') := Algebra.FiniteType.isNoetherianRing M.valuation.integer _
  let 𝔡 : Ideal (M.restrictSubalgebra A') :=
    { carrier := {a | ∀ f ∈ s₁, (a : M.FormField) * f ∈ M.restrictSubalgebra A'}
      add_mem' := fun {a b} ha hb f hf => by
        show ((a : M.FormField) + b) * f ∈ M.restrictSubalgebra A'
        rw [add_mul]; exact add_mem (ha f hf) (hb f hf)
      zero_mem' := fun f _ => by
        show (0 : M.FormField) * f ∈ M.restrictSubalgebra A'
        rw [zero_mul]; exact zero_mem _
      smul_mem' := fun c {a} ha f hf => by
        show ((c : M.FormField) * a) * f ∈ M.restrictSubalgebra A'
        rw [mul_assoc]; exact mul_mem c.2 (ha f hf) }
  obtain ⟨gens, hgens⟩ : 𝔡.FG := IsNoetherian.noetherian 𝔡
  refine ⟨(fun a : M.restrictSubalgebra A' => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A' (M.incl a)) '' {a | a ∈ gens ∧ a ≠ 0},
    (gens.finite_toSet.subset (by intro a h; exact h.1)).image _, ?_, ?_⟩
  · rintro _ ⟨a, ⟨hag, ha0⟩, rfl⟩
    have ha𝔡 : a ∈ 𝔡 := by rw [← hgens]; exact Submodule.subset_span hag
    have ha𝔡' : ∀ f ∈ s₁, (a : M.FormField) * f ∈ M.restrictSubalgebra A' := ha𝔡
    have ha0' : (a : M.FormField) ≠ 0 := fun h => ha0 (Subtype.ext h)
    have hi0 : M.incl a ≠ 0 := (map_ne_zero M.incl).2 ha0'
    refine ⟨?_, (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isAffineChart_away hc a.2 hi0).1.2.2, fun f hf => ?_⟩
    · have h := (isChartDefinedOverForm_adjoin_union h1 M hl hfg {(a : M.FormField)⁻¹}).1
      rw [Finset.coe_singleton, Set.image_singleton, map_inv₀] at h
      exact h
    · have e : M.incl f = (M.incl a)⁻¹ * M.incl ((a : M.FormField) * f) := by
        rw [map_mul, ← mul_assoc, inv_mul_cancel₀ hi0, one_mul]
      rw [e]
      exact mul_mem (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.inv_mem_away _ _) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.le_away _ _ (ha𝔡' f hf))
  · intro R' hR' hf
    have hS' : M.restrictSubalgebra R' ∈ spec (M.restrictSubalgebra A') := restrictSubalgebra_mem_spec h4 M hl hR'
    obtain ⟨hloc, hlo⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hS'
    have hex : ∀ s : Finset M.FormField, (∀ f ∈ s, f ∈ M.restrictSubalgebra R') →
        ∃ a ∈ M.restrictSubalgebra A', IsUnitIn (M.restrictSubalgebra R') a ∧ ∀ f ∈ s, a * f ∈ M.restrictSubalgebra A' := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact fun _ => ⟨1, one_mem _, ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩, by simp⟩
      | insert f s _ ih =>
        intro h
        obtain ⟨a, ha, haU, has⟩ := ih (fun f' hf' => h f' (Finset.mem_insert_of_mem hf'))
        obtain ⟨u, hu, w, hw, hwU, e⟩ := hlo.2 f (h f (Finset.mem_insert_self _ _))
        have hw0 := hwU.2.1
        refine ⟨a * w, mul_mem ha hw, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul haU hwU, fun f' hf' => ?_⟩
        rcases Finset.mem_insert.1 hf' with h' | hf'
        · have e' : a * w * f' = a * u := by rw [h', e]; field_simp
          rw [e']; exact mul_mem ha hu
        · have e' : a * w * f' = w * (a * f') := by ring
          rw [e']; exact mul_mem hw (has f' hf')
    obtain ⟨a₀, ha₀, ha₀U, ha₀s⟩ := hex s₁ hf
    have ha₀𝔡 : (⟨a₀, ha₀⟩ : M.restrictSubalgebra A') ∈ 𝔡 := ha₀s
    by_contra hcon
    push Not at hcon
    have hall : ∀ a ∈ gens, (a : M.FormField) ∈ nonunitsIn (M.restrictSubalgebra R') := by
      intro a ha
      refine ⟨hlo.1 a.2, fun hU => ?_⟩
      have ha0 : a ≠ 0 := fun h => hU.2.1 (by rw [h]; rfl)
      exact hcon _ ⟨a, ⟨ha, ha0⟩, rfl⟩
        (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.away_le (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR') ((isUnitIn_restrictSubalgebra_formField_iff_isUnitIn M).1 hU).2.2)
    have hsp : ∀ x ∈ Submodule.span (M.restrictSubalgebra A') (gens : Set (M.restrictSubalgebra A')),
        (x : M.FormField) ∈ span (M.restrictSubalgebra R') (nonunitsIn (M.restrictSubalgebra R')) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (hall x hx)
      | zero => exact zero_mem _
      | add x y _ _ a b => exact add_mem a b
      | smul r x _ a => exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mul_mem_span (hlo.1 r.2) a
    have h9 := hsp ⟨a₀, ha₀⟩ (by have h8 := ha₀𝔡; rw [← hgens] at h8; exact h8)
    rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.span_nonunitsIn hloc] at h9
    exact h9.2 ha₀U

end

theorem blowupChartDescends (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hD : LinearIndepOverFieldFormOverSubfield.{u}) (h1 : AdjoinHasFormOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (h5 : ExistsPrimeLyingOverOverSubfield.{u})
    (hN : FormOfNormalizationEqIntegralClosureOverSubfield.{u}) : BlowupChartDescends.{u} := by
  classical
  intro kk _ g B K _ _ M X 𝔱 hbO _ _ _ hVl A T hG t ht ht0
  obtain ⟨hc, hl, hsub, hTf, hT, hgen⟩ := hG
  have hfgA : (M.restrictSubalgebra A).FG := (chartSpecDescends_of_adjoin_of_localization h1 h4 h5 kk g B K M A hc hl).1.1
  have hw' : ((hTf.toFinset.image fun f => f / t : Finset M.FormField) : Set M.FormField) = (fun f => f / t) '' T := by
    rw [Finset.coe_image, Set.Finite.coe_toFinset]
  have hw : (fun f => f / M.incl t) '' (M.incl '' T) = M.incl '' ((fun f => f / t) '' T) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun f _ => (map_div₀ M.incl f t).symm
  obtain ⟨hB₀l, hB₀d⟩ := isChartDefinedOverForm_adjoin_union h1 M hl hfgA (hTf.toFinset.image fun f => f / t)
  obtain ⟨s₁, e1, -⟩ := exists_finset_adjoin_union_eq_adjoin_inclusion M hl hfgA (hTf.toFinset.image fun f => f / t)
  rw [hw'] at hB₀l hB₀d e1
  have hblc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart A (M.incl '' T) (M.incl t) =
      normalization (Algebra.adjoin g.vE.integer ((A : Set K) ∪ M.incl '' ((fun f => f / t) '' T))) := by
    unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart; rw [hw]
  have hi0 : M.incl t ≠ 0 := (map_ne_zero M.incl).2 ht0
  obtain ⟨s', hs'f, hs', hVs⟩ := hVl
  have hcov := fun A' (hA' : A' ∈ s') => exists_finite_normal_charts_cover h1 h4 h5 M (hs' A' hA').1 (hs' A' hA').2 s₁
  choose! 𝒢 h𝒢f h𝒢 h𝒢c using hcov
  have hB₀C : ∀ f ∈ s₁, M.incl f ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart A (M.incl '' T) (M.incl t) := fun f hf => by
    rw [hblc, e1]
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_normalization _ (Algebra.subset_adjoin ⟨f, hf, rfl⟩)
  have hpt : ∀ R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart A (M.incl '' T) (M.incl t)), ∃ G ∈ ⋃ A' ∈ s', 𝒢 A', G ≤ R' := by
    intro R' hR'
    have hR'V := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hbO hsub hgen ⟨t, ht, rfl⟩ hi0 hR').1
    rw [hVs] at hR'V
    obtain ⟨A', hA', hR'A'⟩ := Set.mem_iUnion₂.1 hR'V
    obtain ⟨G, hG, hGR⟩ := h𝒢c A' hA' R' hR'A' (fun f hf => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR' (hB₀C f hf))
    exact ⟨G, Set.mem_iUnion₂.2 ⟨A', hA', hG⟩, hGR⟩
  have hCeq : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart A (M.incl '' T) (M.incl t) = sInf (⋃ A' ∈ s', 𝒢 A') := by
    apply le_antisymm
    · refine le_sInf fun G hG => ?_
      obtain ⟨A', hA', hG⟩ := Set.mem_iUnion₂.1 hG
      rw [hblc, e1]
      refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.normalization_le hbO (Algebra.adjoin_le ?_) (h𝒢 A' hA' G hG).2.1
      rintro _ ⟨f, hf, rfl⟩
      exact (h𝒢 A' hA' G hG).2.2 f hf
    · intro x hx
      refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_forall_mem_spec.2 fun R' hR' => ?_
      obtain ⟨G, hG, hGR⟩ := hpt R' hR'
      exact hGR (sInf_le hG hx)
  have hne : (⋃ A' ∈ s', 𝒢 A').Nonempty := by
    obtain ⟨G, hG, -⟩ := hpt (localizationAt _ ⊥) ⟨⊥, Ideal.isPrime_bot, rfl⟩
    exact ⟨G, hG⟩
  have hCl : IsChartDefinedOverForm M (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart A (M.incl '' T) (M.incl t)) := by
    rw [hCeq]
    refine isChartDefinedOverForm_sInf hS hD M _ (hs'f.biUnion h𝒢f) hne fun G hG => ?_
    obtain ⟨A', hA', hG⟩ := Set.mem_iUnion₂.1 hG
    exact (h𝒢 A' hA' G hG).1
  refine ⟨hCl, ?_⟩
  ext y
  have h := hN kk g B K M _ hB₀l (hblc ▸ hCl) y
  rw [hB₀d] at h
  rw [hblc]
  exact h.trans Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.symm

end Desingularization.SemistableReduction.LevelIdeals
