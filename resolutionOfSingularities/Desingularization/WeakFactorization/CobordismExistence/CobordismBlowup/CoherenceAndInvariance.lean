import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.Regularity
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine

universe u

section
variable {k K L : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K)

theorem div_mem_spanIn_image_div {R : Subalgebra k L} {T : Set L} {x c : L} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R T) :
    x / c ∈ _root_.Desingularization.LogRegularModels.spanIn R ((fun y => y / c) '' T) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_div]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [smul_div_assoc]
    exact Submodule.smul_mem _ r ha

theorem isHomogeneous_mul {x y : L} (hx : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading x) (hy : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading y) : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading (x * y) := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨l', hl'⟩ := hy
  exact ⟨l + l', F.grading.mul l l' x y hl hl'⟩

theorem isHomogeneous_inv {x : L} (hx : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading x) : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading x⁻¹ := by
  obtain ⟨l, hl⟩ := hx
  exact ⟨-l, F.grading.inv l x hl⟩

theorem exceptionalIdeal_eq_spanIn_one {R : Subalgebra k L} (h1 : (1 : L) ∈ twistedIdeal F.embedding F.gradingElement Y I R) :
    twistedIdeal F.embedding F.gradingElement Y I R = _root_.Desingularization.LogRegularModels.spanIn R {1} := by
  apply Set.Subset.antisymm
  · intro f hf
    rw [spanIn_one_eq]
    exact ((mem_exceptionalIdeal F I).1 hf).1
  · intro f hf
    rw [spanIn_one_eq] at hf
    rw [mem_exceptionalIdeal]
    refine ⟨hf, ?_⟩
    have h := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.mul_mem_spanIn hf ((mem_exceptionalIdeal F I).1 h1).2
    rwa [mul_one] at h

theorem spec_adjoin_coordinate_subset_productWithLine {A : Subalgebra k K} (hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y) {v : L} (hv : v = F.gradingElement ∨ v = F.gradingElement⁻¹) :
    _root_.Desingularization.LogRegularModels.spec (adjoinElement F.embedding A v) ⊆ productWithProjectiveLine F.embedding F.gradingElement Y := by
  intro R' hR'
  obtain ⟨R, hRA, hover, hR'R⟩ := exists_base_of_mem_spec_adjoinElement F.embedding hR'
  rw [mem_product_iff]
  refine ⟨R, hAY hRA, ?_, hover⟩
  rcases hv with rfl | rfl
  · exact Or.inl hR'R
  · exact Or.inr hR'R

private theorem spanIn_exceptionalGenerators_eq_of_chart (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {A : Subalgebra k K}
    (hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y) {S : Set K} (hIS : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, I R = _root_.Desingularization.LogRegularModels.spanIn R S)
    {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (hAR : Subalgebra.map F.embedding A ≤ R) :
    ∃ RY ∈ _root_.Desingularization.LogRegularModels.spec A, LiesOver F.embedding R RY ∧
      _root_.Desingularization.LogRegularModels.spanIn R ({F.gradingElement} ∪
        {h | ∃ R₁ ∈ Y, LiesOver F.embedding R R₁ ∧ ∃ g ∈ I R₁, h = F.embedding g / F.gradingElement}) =
      _root_.Desingularization.LogRegularModels.spanIn R ({F.gradingElement} ∪ (fun g => F.embedding g / F.gradingElement) '' S) := by
  obtain ⟨RY, hRY, hover⟩ := exists_center_over F.embedding hR hAR
  refine ⟨RY, hRY, hover, ?_⟩
  rw [exceptionalGenerators_eq_image F I hY hR (hAY hRY) hover, hIS RY hRY]
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn
    rintro x (hx | ⟨g, hg, rfl⟩)
    · exact subset_spanIn (Or.inl hx)
    · have hle : Subalgebra.map F.embedding RY ≤ R := hover.1
      have h1 := map_mem_spanIn_image F.embedding hle hg
      have h2 := div_mem_spanIn_image_div (c := F.gradingElement) h1
      rw [Set.image_image] at h2
      exact spanIn_mono Set.subset_union_right h2
  · apply spanIn_mono
    apply Set.union_subset_union_right
    apply Set.image_mono
    exact subset_spanIn

theorem exists_homogeneous_chart_generators (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) {R' : Subalgebra k L} (h : R' ∈ blowupOfProduct F.embedding F.gradingElement Y I) :
    ∃ (B : Subalgebra k L) (S' : Set L), Desingularization.LogRegularModels.IsAffineChart B ∧ F.grading.IsInvariant B ∧ R' ∈ _root_.Desingularization.LogRegularModels.spec B ∧
      Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn B (twistedIdeal F.embedding F.gradingElement Y I) S' ∧ (∃ f ∈ S', f ≠ 0) ∧ ∀ f ∈ S', Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading f := by
  classical
  have hNBC := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have hz0 : F.gradingElement ≠ 0 := parameter_ne_zero F
  have hPvar := isVariety_product F hY
  have h' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y)
      (gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) fun _ => oneIdeal) := h
  obtain ⟨-, R₀, hR₀, -, -, -, -, hdom⟩ := mem_normalizedBlowup_spec h'
  obtain ⟨A, -, hA, hAY, -, -, -, hR₀A⟩ := exists_chart_at_point F hY hI hR₀
  obtain ⟨S, hSfin, hSA, -, hIS⟩ := hI A hA hAY
  have hR₀R' : R₀ ≤ R' := hdom.1
  rcases hR₀A with hR₀A | hR₀A
  · 
    have hCchart := isChart_adjoinElement F hA
    have hCinv := adjoinElement_invariant F A (isHomogeneous_parameter F)
    have hCP := spec_adjoin_coordinate_subset_productWithLine F hAY (v := F.gradingElement) (Or.inl rfl)
    have hgen := generatedOn_gradedIdeal (i := F.embedding) hY hAY hSA hIS F.gradingElement
    have hCR' : adjoinElement F.embedding A F.gradingElement ≤ R' :=
      (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR₀A).trans hR₀R'
    obtain ⟨s, hsG, hs0, hR'B⟩ := (hNBC.charts hPvar hCP hgen).1 ⟨h', hCR'⟩
    have hGfin : (F.embedding '' S ∪ {F.gradingElement}).Finite := (hSfin.image _).union (Set.finite_singleton _)
    have hGhom : ∀ f ∈ F.embedding '' S ∪ {F.gradingElement}, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading f := by
      rintro f (⟨a, -, rfl⟩ | hf)
      · exact isHomogeneous_map F a
      · rw [Set.mem_singleton_iff.1 hf]; exact isHomogeneous_parameter F
    obtain ⟨hBchart, hBinv⟩ := hNBC.blc_chart (s := s) hCchart hGfin
    have hBinv' := hBinv F.grading hCinv hGhom (hGhom s hsG)
    have hCB := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalizedBlowupChart
      (adjoinElement F.embedding A F.gradingElement) (F.embedding '' S ∪ {F.gradingElement}) s
    have hzB : F.gradingElement ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
        (adjoinElement F.embedding A F.gradingElement) (F.embedding '' S ∪ {F.gradingElement}) s :=
      hCB (mem_adjoinElement_self F.embedding A F.gradingElement)
    rcases hsG with ⟨t, htS, rfl⟩ | hsz
    · 
      refine ⟨_, {1}, hBchart, hBinv', hR'B, ⟨Set.singleton_subset_iff.2 (Subalgebra.one_mem _), ?_⟩,
        ⟨1, rfl, one_ne_zero⟩, fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact isHomogeneous_one F⟩
      intro R hR
      obtain ⟨hRloc, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR
      have hBR := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR
      obtain ⟨RY, hRY, hover⟩ := exists_center_over F.embedding hRloc
        ((map_le_adjoinElement F.embedding A F.gradingElement).trans (hCB.trans hBR))
      apply exceptionalIdeal_eq_spanIn_one F I
      apply one_mem_exceptionalIdeal_of_mul_eq_one F I (y := F.gradingElement / F.embedding t)
        (x := F.embedding t / F.gradingElement)
      · exact hBR (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.div_mem_normalizedBlowupChart _ _ (Or.inr rfl))
      · refine Or.inr ⟨RY, hAY hRY, hover, t, ?_, rfl⟩
        rw [hIS RY hRY]
        exact subset_spanIn htS
      · have ht0 : F.embedding t ≠ 0 := hs0
        field_simp
    · 
      rw [Set.mem_singleton_iff] at hsz
      subst hsz
      have hSB : ({F.gradingElement} ∪ (fun g => F.embedding g / F.gradingElement) '' S : Set L) ⊆
          Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
            (adjoinElement F.embedding A F.gradingElement) (F.embedding '' S ∪ {F.gradingElement}) F.gradingElement := by
        rintro f (hf | ⟨g, hg, rfl⟩)
        · rw [Set.mem_singleton_iff.1 hf]; exact hzB
        · exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.div_mem_normalizedBlowupChart _ _
            (Or.inl ⟨g, hg, rfl⟩)
      refine ⟨_, _, hBchart, hBinv', hR'B, ⟨hSB, ?_⟩, ⟨F.gradingElement, Or.inl rfl, hz0⟩, ?_⟩
      · intro R hR
        obtain ⟨hRloc, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR
        have hBR := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR
        obtain ⟨RY, hRY, hover, hspan⟩ := spanIn_exceptionalGenerators_eq_of_chart F I hY hAY hIS hRloc
          ((map_le_adjoinElement F.embedding A F.gradingElement).trans (hCB.trans hBR))
        ext f
        rw [mem_exceptionalIdeal, hspan]
        exact ⟨fun hf => hf.2, fun hf => ⟨spanIn_subset_of_subset (hSB.trans hBR) hf, hf⟩⟩
      · rintro f (hf | ⟨g, -, rfl⟩)
        · rw [Set.mem_singleton_iff.1 hf]; exact isHomogeneous_parameter F
        · show Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading (F.embedding g / F.gradingElement)
          rw [div_eq_mul_inv]
          exact isHomogeneous_mul F (isHomogeneous_map F g) (isHomogeneous_inv F (isHomogeneous_parameter F))
  · 
    have hCchart := isChart_adjoinElement_inv F hA
    have hCinv := adjoinElement_invariant F A (isHomogeneous_parameter_inv F)
    have hCP := spec_adjoin_coordinate_subset_productWithLine F hAY (v := F.gradingElement⁻¹) (Or.inr rfl)
    have hgen := generatedOn_gradedIdeal_inv (i := F.embedding) hY hAY hSA hIS hz0
    have hCR' : adjoinElement F.embedding A F.gradingElement⁻¹ ≤ R' :=
      (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR₀A).trans hR₀R'
    obtain ⟨s, hs1, -, hR'B⟩ := (hNBC.charts hPvar hCP hgen).1 ⟨h', hCR'⟩
    rw [Set.mem_singleton_iff] at hs1
    subst hs1
    have hone : ∀ f ∈ ({1} : Set L), Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading f := by
      intro f hf; rw [Set.mem_singleton_iff.1 hf]; exact isHomogeneous_one F
    obtain ⟨hBchart, hBinv⟩ := hNBC.blc_chart (s := (1 : L)) hCchart (Set.finite_singleton (1 : L))
    have hBinv' := hBinv F.grading hCinv hone (isHomogeneous_one F)
    have hCB := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalizedBlowupChart
      (adjoinElement F.embedding A F.gradingElement⁻¹) ({1} : Set L) 1
    refine ⟨_, {1}, hBchart, hBinv', hR'B, ⟨Set.singleton_subset_iff.2 (Subalgebra.one_mem _), ?_⟩,
      ⟨1, rfl, one_ne_zero⟩, hone⟩
    intro R hR
    have hBR := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR
    apply exceptionalIdeal_eq_spanIn_one F I
    apply one_mem_exceptionalIdeal_of_mul_eq_one F I (y := F.gradingElement⁻¹) (x := F.gradingElement)
    · exact hBR (hCB (mem_adjoinElement_self F.embedding A F.gradingElement⁻¹))
    · exact Or.inl rfl
    · exact inv_mul_cancel₀ hz0

theorem isCoherentIdeal_exceptionalIdeal (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (blowupOfProduct F.embedding F.gradingElement Y I) (twistedIdeal F.embedding F.gradingElement Y I) := by
  refine (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).loc fun R hR => ?_
  obtain ⟨B, S', hB, -, hRB, hgen, hne, -⟩ := exists_homogeneous_chart_generators F I hY hI hR
  exact ⟨B, S', hB, hRB, hgen, hne⟩

theorem isInvariantIdeal_exceptionalIdeal (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) : F.grading.IsInvariantIdeal (blowupOfProduct F.embedding F.gradingElement Y I) (twistedIdeal F.embedding F.gradingElement Y I) := by
  refine (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).inv_loc fun R hR => ?_
  obtain ⟨B, S', hB, hBinv, hRB, hgen, -, hhom⟩ := exists_homogeneous_chart_generators F I hY hI hR
  exact ⟨B, S', hB, hBinv, hRB, hgen, hhom⟩

theorem mul_mem_exceptionalIdeal {R' : Subalgebra k L} {x y : L} (hy : y ∈ R') (hx : x ∈ ({F.gradingElement} ∪
    {h | ∃ R ∈ Y, LiesOver F.embedding R' R ∧ ∃ g ∈ I R, h = F.embedding g / F.gradingElement})) (hyx : y * x ∈ R') :
    y * x ∈ twistedIdeal F.embedding F.gradingElement Y I R' := by
  rw [mem_exceptionalIdeal]
  exact ⟨hyx, Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.mul_mem_spanIn hy (subset_spanIn hx)⟩

theorem isCosupportedIn_exceptionalIdeal (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) :
    _root_.Desingularization.LogRegularModels.IsCosupportedIn (blowupOfProduct F.embedding F.gradingElement Y I) (twistedIdeal F.embedding F.gradingElement Y I) (_root_.Desingularization.LogRegularModels.pullback (productWithProjectiveLine F.embedding F.gradingElement Y) (pullbackIdeal F.embedding Y I)) := by
  intro R hR
  have hz0 : F.gradingElement ≠ 0 := parameter_ne_zero F
  have hzR := coordinate_mem_or_inv_mem F I hR
  have hclosed : ∀ X : Set L, X ⊆ twistedIdeal F.embedding F.gradingElement Y I R →
      _root_.Desingularization.LogRegularModels.spanIn R X ⊆ twistedIdeal F.embedding F.gradingElement Y I R := by
    intro X hX f hf
    rw [mem_exceptionalIdeal]
    exact ⟨spanIn_subset_of_subset (fun x hx => ((mem_exceptionalIdeal F I).1 (hX hx)).1) hf,
      spanIn_subset_spanIn (fun x hx => ((mem_exceptionalIdeal F I).1 (hX hx)).2) hf⟩
  have hgen : ∀ R₁ ∈ Y, LiesOver F.embedding R R₁ → ∀ g ∈ I R₁,
      F.embedding g ∈ twistedIdeal F.embedding F.gradingElement Y I R := by
    intro R₁ hR₁ hov g hg
    have hle : Subalgebra.map F.embedding R₁ ≤ R := hov.1
    have hgR : F.embedding g ∈ R :=
      hle (Subalgebra.mem_map.2 ⟨g, ideal_subset_of_isCoherentIdeal I hY hI hR₁ hg, rfl⟩)
    have hx : F.embedding g / F.gradingElement ∈ ({F.gradingElement} ∪
        {h | ∃ R₂ ∈ Y, LiesOver F.embedding R R₂ ∧ ∃ g ∈ I R₂, h = F.embedding g / F.gradingElement}) :=
      Or.inr ⟨R₁, hR₁, hov, g, hg, rfl⟩
    rcases hzR with hz | hz
    · have e : F.gradingElement * (F.embedding g / F.gradingElement) = F.embedding g := by field_simp
      have := mul_mem_exceptionalIdeal F I hz hx (by rw [e]; exact hgR)
      rwa [e] at this
    · have e : F.embedding g * F.gradingElement⁻¹ * F.gradingElement = F.embedding g := by field_simp
      have := mul_mem_exceptionalIdeal F I (Y := Y) (x := F.gradingElement) (R.mul_mem hgR hz) (Or.inl rfl)
        (by rw [e]; exact hgR)
      rwa [e] at this
  intro f hf
  have hf' : f ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ R₀ ∈ productWithProjectiveLine F.embedding F.gradingElement Y,
      _root_.Desingularization.LogRegularModels.Dominates R R₀ ∧ f ∈ pullbackIdeal F.embedding Y I R₀} := hf
  have hfJ := hclosed _ (by
    rintro x ⟨R₀, -, hdom, hx⟩
    rw [pullbackIdeal_eq] at hx
    refine hclosed _ ?_ (spanIn_mono_ring hdom.1 hx)
    rintro y ⟨R₁, hR₁, hov, g, hg, rfl⟩
    exact hgen R₁ hR₁ (liesOver_of_dominates F.embedding hdom hov) g hg) hf'
  exact ⟨((mem_exceptionalIdeal F I).1 hfJ).1, 1, by rw [pow_one]; exact subset_spanIn hfJ⟩

end
end Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
