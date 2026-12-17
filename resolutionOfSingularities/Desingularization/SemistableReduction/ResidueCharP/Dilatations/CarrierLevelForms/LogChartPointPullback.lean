import Desingularization.SemistableReduction.ResidueCharP.Dilatations.MinimalStratumCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PresentationPreservation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SaturationNormalEtale
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ClosureIdealProduct
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)

theorem uniformizerForm_mem_integerSubalgebra (S : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ S :=
  S.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)

theorem uniformizerForm_ne_zero : L.uniformizerForm ≠ 0 := by
  unfold FunctionFieldFormOver.uniformizerForm
  exact (map_ne_zero (algebraMap L.E L.FormField)).2 (fun h => L.ne (congrArg Subtype.val h))

theorem uniformizerIdeal_subset (S : Subalgebra L.valuation.integer L.FormField) : L.uniformizerIdeal S ⊆ S :=
  span_subset_of_subset (Set.singleton_subset_iff.2 (uniformizerForm_mem_integerSubalgebra L S))

theorem isLocal_of_mem (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) {W : ModelSpace L.valuation L.FormField} (hW : IsSeparatedVariety W)
    {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ W) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S := by
  obtain ⟨A₀, h1, h2, -⟩ := hV.pt hW hS
  exact (hB.pt ⟨A₀, h1, h2⟩).1

theorem isOpenIn_self (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) {W : ModelSpace L.valuation L.FormField} (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem isLogChartPoint_mono {W W' : ModelSpace L.valuation L.FormField} {R : Subalgebra L.valuation.integer L.FormField} (h : IsLogChartPoint L W R) (hW : W ⊆ W') : IsLogChartPoint L W' R := by
  obtain ⟨A', h1, h2, h3⟩ := h
  exact ⟨A', h1, h2, h3.trans hW⟩

theorem isLogChartPoint_of_isOpenIn (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) {W V : ModelSpace L.valuation L.FormField} {R : Subalgebra L.valuation.integer L.FormField}
    (h : IsLogChartPoint L W R) (hO : IsOpenSubspace V W) (hR : R ∈ V) : IsLogChartPoint L V R := by
  obtain ⟨A', ⟨r, s, m, t, e, z, hA⟩, hRA, -⟩ := h
  obtain ⟨f, hfA, hfU, hsub⟩ := hV.basis hO hR hA.1 hRA
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A' f, ⟨r, s, m, t, e, z, logChartAway_of_specLocalization L hB A' r s m t e z f hA hfA hfU.2.1⟩, ?_, hsub⟩
  rw [(hB.away_chart hA.1 hfA hfU.2.1).2]
  exact ⟨hRA, hfU⟩

theorem isLogChartPoint_of_le (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) {W : ModelSpace L.valuation L.FormField} (hW : IsSeparatedVariety W)
    {R S : Subalgebra L.valuation.integer L.FormField} (h : IsLogChartPoint L W R) (hS : S ∈ W) (hle : R ≤ S) : IsLogChartPoint L W S := by
  obtain ⟨A', hA, hRA, hAW⟩ := h
  exact ⟨A', hA, hV.chart_mem hW hAW hS ((hB.spec_iff.1 hRA).2.1.trans hle), hAW⟩

theorem eq_span_one_of_one_mem_of_isOpenSubspace (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) {W : ModelSpace L.valuation L.FormField} (hWo : IsOpenSubspace W W) {J : IdealSheaf L.valuation L.FormField} (hJ : IsCoherentIdealSheaf W J)
    {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ W) (h1 : (1 : L.FormField) ∈ J S) : J S = span S {1} := by
  obtain ⟨hsub, hsp, -⟩ := hI.at_pt hWo hJ hS
  rw [span_one]
  refine Set.Subset.antisymm hsub ?_
  rw [← hsp]; exact subset_span_of_one_mem (by rw [hsp]; exact h1)

theorem mem_pullback_of_dominates {W : ModelSpace L.valuation L.FormField} {J : IdealSheaf L.valuation L.FormField} {R S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ W) (hd : Dominates R S)
    {f : L.FormField} (hf : f ∈ J S) : f ∈ pullback W J R :=
  subset_span ⟨S, hS, hd, hf⟩

theorem pullback_subset {W : ModelSpace L.valuation L.FormField} {J : IdealSheaf L.valuation L.FormField} (hJ : ∀ S ∈ W, J S ⊆ S) (R : Subalgebra L.valuation.integer L.FormField) :
    pullback W J R ⊆ R :=
  span_subset_of_subset (by rintro f ⟨S, hS, hdom, hf⟩; exact hdom.1 (hJ S hS hf))

theorem pullback_subset_pullback {W : ModelSpace L.valuation L.FormField} {I J : IdealSheaf L.valuation L.FormField} (h : ∀ S ∈ W, I S ⊆ J S) (R : Subalgebra L.valuation.integer L.FormField) :
    pullback W I R ⊆ pullback W J R :=
  span_mono (by rintro f ⟨S, hS, hd, hf⟩; exact ⟨S, hS, hd, h S hS hf⟩)

theorem containsUniformizerPow_pullback {W V : ModelSpace L.valuation L.FormField} {J : IdealSheaf L.valuation L.FormField} (hn : ContainsUniformizerPow L W J) (hOv : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsOver V W) : ContainsUniformizerPow L V (pullback W J) := by
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, fun R hR => ?_⟩
  obtain ⟨S, hS, hd⟩ := hOv R hR
  exact mem_pullback_of_dominates L hS hd (hn S hS)

theorem isPrincipalAt_pullback (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) {W W' : ModelSpace L.valuation L.FormField} (hW : IsSeparatedVariety W)
    (hW' : IsSeparatedVariety W') (hOv : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsOver W' W) {J : IdealSheaf L.valuation L.FormField} (hJ : ∀ R ∈ W, IsPrincipalAt J R) {R : Subalgebra L.valuation.integer L.FormField} (hR : R ∈ W') :
    IsPrincipalAt (pullback W J) R := by
  obtain ⟨R0, hR0, hdom⟩ := hOv R hR
  obtain ⟨a, ha⟩ := hJ R0 hR0
  refine ⟨a, ?_⟩
  rw [hI.pull_at hW hR0 (isLocal_of_mem L hB hV hW' hR) hdom, ha]
  exact Set.Subset.antisymm (span_subset_of_subset_span (fun x hx => mem_span_of_le_of_mem hdom.1 hx)) (span_mono (subset_span (R := R0)))

theorem isCoherentIdealSheaf_one (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) {W : ModelSpace L.valuation L.FormField} {J : IdealSheaf L.valuation L.FormField} (hJ : IsCoherentIdealSheaf W J) : IsCoherentIdealSheaf W (unitIdeal (vk := L.valuation)) :=
  (hI.ops hJ hJ).2.2.2.2

end

section
variable {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K}

theorem isStrictlyStable_closureIdeal_of_maximalIdeal_monomial (hK : LevelModelStrictStability g) (hok : IsAdmissibleLevel A L) {𝔰' : IdealSheaf L.valuation L.FormField} (hm' : DefinesLevelModel A L 𝔰') {ξ : Subalgebra L.valuation.integer L.FormField}
    (hξ : ξ ∈ levelModel A L 𝔰') (hmm : nonunitsIn ξ = span ξ (nonunitsIn ξ ∩ monomialsAtPoint L ξ)) {V : ModelSpace L.valuation L.FormField} (hV : V ⊆ levelModel A L 𝔰') :
    IsStrictlyStable A L V (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) := by
  have hk := hK A L 𝔰' hok hm'
  intro R hR p hp f hf d
  obtain ⟨c, hc, hcd⟩ := hk.1 R (hV hR) p hp f hf.1 d
  refine ⟨c, ⟨hc, fun hle => ?_⟩, hcd⟩
  have hkξ : PresentationPreserves L p (nonunitsIn ξ) :=
    hk.2.1 {ξ} (fun _ => nonunitsIn ξ) (Set.singleton_subset_iff.2 hξ) (fun S hS => by rw [Set.mem_singleton_iff.1 hS]; exact hmm) ξ
      (Set.mem_singleton ξ) p (isPresentationAt_mono hp hle)
  obtain ⟨c', hc', hc'd⟩ := hkξ f (hf.2 hle) d
  rw [L.incl.injective (hcd.trans hc'd.symm)]; exact hc'

end

end Desingularization.SemistableReduction.LevelIdeals
