import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.FormsOfVarietiesAndIdeals
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FormMonotone
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.AdjoinForm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AffineChartsAndValuations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RadicalsOfSpans
open scoped NNReal Pointwise
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FiniteChartCover
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B₀ : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isChartDefinedOverForm_adjoin (L : FunctionFieldFormOver g B₀ K) (T : Set K) (hT : T ⊆ Set.range L.incl) :
    IsChartDefinedOverForm L (Algebra.adjoin g.vE.integer T) := by
  unfold IsChartDefinedOverForm
  refine le_antisymm (Algebra.adjoin_le ?_) (FormsOverSubfield.baseChangeSubalgebra_restrictSubalgebra_le L _)
  intro t ht
  obtain ⟨y, rfl⟩ := hT ht
  exact Algebra.subset_adjoin ⟨y, Algebra.subset_adjoin ht, rfl⟩

theorem isChartDefinedOverForm_away {L : FunctionFieldFormOver g B₀ K} {C : Subalgebra g.vE.integer K} (hC : IsChartDefinedOverForm L C) (h : L.FormField) :
    IsChartDefinedOverForm L (away C (L.incl h)) := by
  have hC' : C = L.baseChangeSubalgebra (L.restrictSubalgebra C) := hC
  unfold IsChartDefinedOverForm
  have hsub : (L.restrictSubalgebra C : Set L.FormField) ⊆ (L.restrictSubalgebra (away C (L.incl h)) : Set L.FormField) := fun y hy => UniformizerPowers.le_away C _ hy
  have hmono : L.baseChangeSubalgebra (L.restrictSubalgebra C) ≤ L.baseChangeSubalgebra (L.restrictSubalgebra (away C (L.incl h))) := by
    show Algebra.adjoin g.vE.integer (L.incl '' (L.restrictSubalgebra C : Set L.FormField)) ≤
      Algebra.adjoin g.vE.integer (L.incl '' (L.restrictSubalgebra (away C (L.incl h)) : Set L.FormField))
    exact Algebra.adjoin_mono (Set.image_mono hsub)
  have hinv : h⁻¹ ∈ L.restrictSubalgebra (away C (L.incl h)) := by
    show L.incl h⁻¹ ∈ away C (L.incl h)
    rw [map_inv₀]
    exact UniformizerPowers.inv_mem_away C _
  have hinv' : (L.incl h)⁻¹ ∈ L.baseChangeSubalgebra (L.restrictSubalgebra (away C (L.incl h))) := by
    show (L.incl h)⁻¹ ∈ Algebra.adjoin g.vE.integer (L.incl '' (L.restrictSubalgebra (away C (L.incl h)) : Set L.FormField))
    exact Algebra.subset_adjoin ⟨h⁻¹, hinv, map_inv₀ _ _⟩
  exact le_antisymm (UniformizerPowers.away_le (hC'.le.trans hmono) hinv') (FormsOverSubfield.baseChangeSubalgebra_restrictSubalgebra_le L _)

theorem exists_finset_eq_adjoin_of_isChartDefinedOverForm (L : FunctionFieldFormOver g B₀ K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (hch : IsChartDefinedOverForm L A) :
    ∃ s : Finset L.FormField, A = Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField)) := by
  classical
  obtain ⟨t, ht⟩ := hA
  have hle : A ≤ L.baseChangeSubalgebra (L.restrictSubalgebra A) := le_of_eq hch
  have h1 : ∀ x ∈ t, ∃ s : Finset L.FormField, (∀ y ∈ s, y ∈ L.restrictSubalgebra A) ∧ x ∈ Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField)) := by
    intro x hx
    have hxA : x ∈ A := ht ▸ Algebra.subset_adjoin hx
    obtain ⟨n, c, b, hcb, rfl⟩ := FormsOverSubfield.exists_sum_eq_of_mem_baseChangeSubalgebra L (L.restrictSubalgebra A) x (hle hxA)
    refine ⟨Finset.univ.image b, fun y hy => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact (hcb i).2
    · refine sum_mem fun i _ => mul_mem ?_ (Algebra.subset_adjoin ⟨b i, by simp, rfl⟩)
      exact Subalgebra.algebraMap_mem _ (⟨c i, (hcb i).1⟩ : g.vE.integer)
  choose! S hS1 hS2 using h1
  refine ⟨t.biUnion S, le_antisymm ?_ ?_⟩
  · rw [← ht]
    refine Algebra.adjoin_le fun x hx => ?_
    refine Algebra.adjoin_mono (Set.image_mono ?_) (hS2 x hx)
    exact Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem S hx)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
    exact hS1 x hx y hyx

theorem isIdealDefinedOverForm_span (L : FunctionFieldFormOver g B₀ K) (R : Subalgebra g.vE.integer K) (S : Set L.FormField) :
    IsIdealDefinedOverForm L R (span R (L.incl '' S)) := by
  unfold IsIdealDefinedOverForm FunctionFieldFormOver.extendIdeal
  apply Set.Subset.antisymm
  · refine SetLike.coe_subset_coe.2 (Submodule.span_mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hy

theorem isIdealDefinedOverForm_finite_inter {L : FunctionFieldFormOver g B₀ K} {A : Subalgebra g.vE.integer K} (hA : IsChartDefinedOverForm L A)
    (s : Set (Subalgebra g.vE.integer K)) (hs : s.Finite) (M : Subalgebra g.vE.integer K → Set K)
    (h : ∀ D ∈ s, IsChartDefinedOverForm L D ∧ A ≤ D ∧ IsIdealDefinedOverForm L D (M D)) :
    IsIdealDefinedOverForm L A {f | f ∈ A ∧ ∀ D ∈ s, f ∈ M D} := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    have e : {f | f ∈ A ∧ ∀ D ∈ (∅ : Set (Subalgebra g.vE.integer K)), f ∈ M D} = (A : Set K) := by
      ext f; simp
    rw [e]; exact FormsOverSubfield.isIdealDefinedOverForm_self L A
  | @insert a s _ _ ih =>
    have h1 := ih (fun D hD => h D (Set.mem_insert_of_mem a hD))
    obtain ⟨ha1, ha2, ha3⟩ := h a (Set.mem_insert a s)
    have h2 := FormsOverSubfield.isIdealDefinedOverForm_inter_subalgebra_of_le FormsOverSubfield.integersSplitOverLevelIntegersOverSubfield FormsOverSubfield.linearIndepOverFieldFormOverSubfield hA ha1 ha2 ha3
    have h3 := FormsOverSubfield.isIdealDefinedOverForm_inter FormsOverSubfield.integersSplitOverLevelIntegersOverSubfield FormsOverSubfield.linearIndepOverFieldFormOverSubfield hA h1 h2
    have e : {f | f ∈ A ∧ ∀ D ∈ insert a s, f ∈ M D} = {f | f ∈ A ∧ ∀ D ∈ s, f ∈ M D} ∩ (M a ∩ A) := by
      ext f
      constructor
      · rintro ⟨hf, hD⟩
        exact ⟨⟨hf, fun D hD' => hD D (Set.mem_insert_of_mem a hD')⟩, hD a (Set.mem_insert a s), hf⟩
      · rintro ⟨⟨hf, hD⟩, hfa, -⟩
        refine ⟨hf, fun D hD' => ?_⟩
        rcases Set.mem_insert_iff.1 hD' with rfl | hD'
        · exact hfa
        · exact hD D hD'
    rw [e]; exact h3

theorem exists_isUnitIn_mem_away {L : FunctionFieldFormOver g B₀ K} {C R : Subalgebra g.vE.integer K} (hC : IsChartDefinedOverForm L C) (hR : R ∈ spec C)
    (F : Finset L.FormField) (hF : ∀ a ∈ F, L.incl a ∈ R) :
    ∃ h : L.FormField, L.incl h ∈ C ∧ IsUnitIn R (L.incl h) ∧ ∀ a ∈ F, L.incl a ∈ away C (L.incl h) := by
  obtain ⟨p, hp, rfl⟩ := hR
  have e := FormsOverSubfield.formOfLocalizationEqOverSubfield kk g B₀ K L C p hp hC
  have hq : (p.comap (L.restrictSubalgebraHom C)).IsPrime := hp.comap _
  have hsp : L.restrictSubalgebra (localizationAt C p) ∈ spec (L.restrictSubalgebra C) := ⟨_, hq, e⟩
  obtain ⟨h, hhC, hU, hsub⟩ := UniformizerPowers.exists_subset_away_of_finite hsp F.finite_toSet (fun a ha => hF a ha)
  have h0 : L.incl h ≠ 0 := (map_ne_zero L.incl).2 hU.2.1
  refine ⟨h, hhC, ⟨hU.1, h0, ?_⟩, fun a ha => ?_⟩
  · rw [← map_inv₀]; exact hU.2.2
  · obtain ⟨n, hn⟩ := (UniformizerPowers.mem_away hhC hU.2.1).1 (hsub ha)
    refine (UniformizerPowers.mem_away (show L.incl h ∈ C from hhC) h0).2 ⟨n, ?_⟩
    rw [← map_pow, ← map_mul]; exact hn

theorem exists_finite_away_cover {L : FunctionFieldFormOver g B₀ K} {C A : Subalgebra g.vE.integer K} (hCc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart C) (hC : IsChartDefinedOverForm L C)
    (hAfg : A.FG) (hA : IsChartDefinedOverForm L A) :
    ∃ H : Set L.FormField, H.Finite ∧ (∀ h ∈ H, L.incl h ∈ C ∧ L.incl h ≠ 0 ∧ A ≤ away C (L.incl h)) ∧
      ∀ R ∈ spec C, A ≤ R → ∃ h ∈ H, IsUnitIn R (L.incl h) := by
  obtain ⟨F, hF⟩ := exists_finset_eq_adjoin_of_isChartDefinedOverForm L A hAfg hA
  let T : Set K := {x | ∃ h : L.FormField, x = L.incl h ∧ L.incl h ∈ C ∧ L.incl h ≠ 0 ∧ A ≤ away C (L.incl h)}
  have hTC : T ⊆ C := by
    rintro _ ⟨h, rfl, hh, -⟩; exact hh
  obtain ⟨T', hT'T, hT'f, hT'⟩ := UniformizerPowers.exists_finite_subset_isUnitIn_cover hCc hTC
  refine ⟨L.incl ⁻¹' T', hT'f.preimage L.incl.injective.injOn, fun h hh => ?_, fun R hR hAR => ?_⟩
  · obtain ⟨h', e, h1, h2, h3⟩ := hT'T hh
    rw [e]; exact ⟨h1, h2, h3⟩
  · obtain ⟨h, h1, h2, h3⟩ := exists_isUnitIn_mem_away hC hR F
      (fun a ha => hAR (by rw [hF]; exact Algebra.subset_adjoin ⟨a, ha, rfl⟩))
    have hT : L.incl h ∈ T := by
      refine ⟨h, rfl, h1, h2.2.1, ?_⟩
      rw [hF]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, ha, rfl⟩
      exact h3 a ha
    obtain ⟨f, hf, hfU⟩ := hT' R hR ⟨_, hT, h2⟩
    obtain ⟨h', rfl, -⟩ := hT'T hf
    exact ⟨h', hf, hfU⟩

def IsCoveredByFiniteChartsAtLevel (L : FunctionFieldFormOver g B₀ K) (W : ModelSpace g.vE K) (M : IdealSheaf g.vE K) : Prop :=
  ∃ s : Set (Subalgebra g.vE.integer K), s.Finite ∧ (∀ C ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart C ∧ IsChartDefinedOverForm L C ∧
    ∃ S : Set L.FormField, S.Finite ∧ S ⊆ (L.restrictSubalgebra C : Set L.FormField) ∧ ∀ R ∈ spec C, M R = span R (L.incl '' S)) ∧
    W = ⋃ C ∈ s, spec C

theorem isCoveredByFiniteChartsAtLevel_of_isCoveredByFormCharts {L : FunctionFieldFormOver g B₀ K} {W : ModelSpace g.vE K} {M : IdealSheaf g.vE K} (h1 : IsCoveredByFormCharts L W) (h2 : IdealHasFormOnCharts L W M) :
    IsCoveredByFiniteChartsAtLevel L W M := by
  obtain ⟨s, hsf, hs, hW⟩ := h1
  refine ⟨s, hsf, fun C hC => ⟨(hs C hC).1, (hs C hC).2, h2 C (hs C hC).1 (hs C hC).2 ?_⟩, hW⟩
  rw [hW]; exact Set.subset_biUnion_of_mem (u := spec) hC

theorem IsCoveredByFiniteChartsAtLevel.exists_finite_chart_cover_over {L : FunctionFieldFormOver g B₀ K} {W : ModelSpace g.vE K} {M : IdealSheaf g.vE K} (h : IsCoveredByFiniteChartsAtLevel L W M)
    {A : Subalgebra g.vE.integer K} (hAfg : A.FG) (hA : IsChartDefinedOverForm L A) :
    ∃ s : Set (Subalgebra g.vE.integer K), s.Finite ∧ (∀ D ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart D ∧ IsChartDefinedOverForm L D ∧ A ≤ D ∧ spec D ⊆ W ∧
      ∃ S : Set L.FormField, S.Finite ∧ S ⊆ (L.restrictSubalgebra D : Set L.FormField) ∧ ∀ R ∈ spec D, M R = span R (L.incl '' S)) ∧
      ∀ R ∈ W, A ≤ R → ∃ D ∈ s, R ∈ spec D := by
  obtain ⟨s0, hs0, hch, rfl⟩ := h
  choose! H hHf hH1 hH2 using fun C (hC : C ∈ s0) => exists_finite_away_cover (hch C hC).1 (hch C hC).2.1 hAfg hA
  refine ⟨⋃ C ∈ s0, (fun h => away C (L.incl h)) '' H C, hs0.biUnion fun C hC => (hHf C hC).image _, ?_, ?_⟩
  · intro D hD
    obtain ⟨C, hC, h, hh, rfl⟩ := Set.mem_iUnion₂.1 hD
    obtain ⟨h1, h2, h3⟩ := hH1 C hC h hh
    have hac := UniformizerPowers.isAffineChart_away (hch C hC).1 h1 h2
    obtain ⟨S, hSf, hSC, hS⟩ := (hch C hC).2.2
    refine ⟨hac.1, isChartDefinedOverForm_away (hch C hC).2.1 h, h3, ?_, S, hSf, fun y hy => UniformizerPowers.le_away C _ (hSC hy), fun R hR => ?_⟩
    · rw [hac.2]
      exact fun R hR => Set.mem_iUnion₂.2 ⟨C, hC, hR.1⟩
    · rw [hac.2] at hR
      exact hS R hR.1
  · intro R hR hAR
    obtain ⟨C, hC, hRC⟩ := Set.mem_iUnion₂.1 hR
    obtain ⟨h, hh, hU⟩ := hH2 C hC R hRC hAR
    obtain ⟨h1, h2, -⟩ := hH1 C hC h hh
    refine ⟨away C (L.incl h), Set.mem_iUnion₂.2 ⟨C, hC, h, hh, rfl⟩, ?_⟩
    rw [(UniformizerPowers.isAffineChart_away (hch C hC).1 h1 h2).2]
    exact ⟨hRC, hU⟩

theorem IsCoveredByFiniteChartsAtLevel.isIdealDefinedOverForm_sections {L : FunctionFieldFormOver g B₀ K} {W : ModelSpace g.vE K} {M : IdealSheaf g.vE K} (h : IsCoveredByFiniteChartsAtLevel L W M)
    {A : Subalgebra g.vE.integer K} (hAfg : A.FG) (hA : IsChartDefinedOverForm L A) :
    IsIdealDefinedOverForm L A {f | f ∈ A ∧ ∀ R ∈ W, A ≤ R → f ∈ M R} := by
  obtain ⟨s, hsf, hs, hcov⟩ := h.exists_finite_chart_cover_over hAfg hA
  choose! S _ _ hS using fun D hD => (hs D hD).2.2.2.2
  have h1 := isIdealDefinedOverForm_finite_inter hA s hsf (fun D => span D (L.incl '' S D))
    (fun D hD => ⟨(hs D hD).2.1, (hs D hD).2.2.1, isIdealDefinedOverForm_span L D _⟩)
  have e : {f | f ∈ A ∧ ∀ R ∈ W, A ≤ R → f ∈ M R} = {f | f ∈ A ∧ ∀ D ∈ s, f ∈ span D (L.incl '' S D)} := by
    ext f
    constructor
    · rintro ⟨hfA, hf⟩
      refine ⟨hfA, fun D hD => LocalSubalgebras.mem_span_iff_forall_mem_spec.2 fun R hR => ?_⟩
      rw [← hS D hD R hR]
      exact hf R ((hs D hD).2.2.2.1 hR) (le_trans (hs D hD).2.2.1 (LocalSubalgebras.le_of_mem_spec hR))
    · rintro ⟨hfA, hf⟩
      refine ⟨hfA, fun R hR hAR => ?_⟩
      obtain ⟨D, hD, hRD⟩ := hcov R hR hAR
      rw [hS D hD R hRD]
      exact LocalSubalgebras.mem_span_iff_forall_mem_spec.1 (hf D hD) R hRD
  rw [e]; exact h1

theorem IsCoveredByFiniteChartsAtLevel.exists_finite_generators_of_span_eq {L : FunctionFieldFormOver g B₀ K} {W : ModelSpace g.vE K} {M : IdealSheaf g.vE K} (h : IsCoveredByFiniteChartsAtLevel L W M)
    {A : Subalgebra g.vE.integer K} (hAfg : A.FG) (hA : IsChartDefinedOverForm L A) {J : IdealSheaf g.vE K} {T : Set K} (hTf : T.Finite)
    (hT : ∀ R ∈ spec A, J R = span R T)
    (hJ : ∀ f, f ∈ span A T ↔ f ∈ A ∧ ∀ R ∈ W, A ≤ R → f ∈ M R) :
    ∃ S : Set L.FormField, S.Finite ∧ S ⊆ (L.restrictSubalgebra A : Set L.FormField) ∧ ∀ R ∈ spec A, J R = span R (L.incl '' S) := by
  have e : span A T = {f | f ∈ A ∧ ∀ R ∈ W, A ≤ R → f ∈ M R} := Set.ext hJ
  have hN : span A T = span A (L.incl '' L.restrictSet (span A T)) := by
    have h1 := h.isIdealDefinedOverForm_sections hAfg hA
    rw [← e] at h1
    exact h1
  have hsubA : L.incl '' L.restrictSet (span A T) ⊆ A := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((hJ _).1 hy).1
  obtain ⟨T0, hT0sub, hT0f, hT0⟩ := LocalSubalgebras.exists_finite_subset_span_eq_of_fg g.vE ⟨T, hTf, hN⟩ hsubA
  have hr : T0 ⊆ Set.range L.incl := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hT0sub hx
    exact ⟨y, rfl⟩
  refine ⟨L.incl ⁻¹' T0, hT0f.preimage L.incl.injective.injOn, fun y hy => hsubA (hT0sub hy), fun R hR => ?_⟩
  have e2 : span A T = span A T0 := hN.trans hT0.symm
  rw [Set.image_preimage_eq_of_subset hr, hT R hR, ← ChartGradings.span_span_of_le (LocalSubalgebras.le_of_mem_spec hR) T, e2,
    ChartGradings.span_span_of_le (LocalSubalgebras.le_of_mem_spec hR) T0]

end Desingularization.SemistableReduction.LevelIdeals.FiniteChartCover
