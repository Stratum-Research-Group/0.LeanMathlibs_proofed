import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.FunctionFieldMapRelations
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.VarietyLevelDescent
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.DiscreteValuationRingInteger
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.EtaleChartDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.LevelIdeals.FunctionFieldMaps

theorem isPolytopeMonoid_standardSimplexMonoid {k : Type u} [Field k] (vk : Valuation k ℝ≥0) (ϖ : k) (hne : ϖ ≠ 0) (r : ℕ) : IsPolytopeMonoid vk (standardSimplexMonoid vk ϖ r) := by
  let w : kˣ := Units.mk0 ϖ hne
  let t : Fin (r + 1) → Fin r → kˣ := fun s i => if s = i.succ then w else 1
  refine ⟨r + 1, t, fun h => absurd h (Nat.succ_ne_zero r), ?_⟩
  ext q
  have h0 : ((∏ i, t 0 i ^ q.2 i : kˣ) : k) = 1 := by
    have : (∏ i, t 0 i ^ q.2 i : kˣ) = 1 := Finset.prod_eq_one fun i _ => by
      show (if (0 : Fin (r + 1)) = i.succ then w else 1) ^ q.2 i = 1
      rw [if_neg (Fin.succ_ne_zero i).symm, one_zpow]
    rw [this, Units.val_one]
  have hS : ∀ i₀ : Fin r, ((∏ i, t i₀.succ i ^ q.2 i : kˣ) : k) = ϖ ^ q.2 i₀ := fun i₀ => by
    have : (∏ i, t i₀.succ i ^ q.2 i : kˣ) = w ^ q.2 i₀ := by
      rw [Finset.prod_eq_single i₀]
      · show (if i₀.succ = i₀.succ then w else 1) ^ q.2 i₀ = _
        rw [if_pos rfl]
      · intro b _ hb
        show (if i₀.succ = b.succ then w else 1) ^ q.2 b = 1
        rw [if_neg (fun h => hb (Fin.succ_injective _ h).symm), one_zpow]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [this, Units.val_zpow_eq_zpow_val]
    rfl
  show (vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1) ↔ ∀ s, vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ≤ 1
  constructor
  · rintro ⟨h1, h2⟩ s
    refine Fin.cases ?_ (fun i₀ => ?_) s
    · rw [h0, mul_one]; exact h1
    · rw [hS]; exact h2 i₀
  · intro h
    refine ⟨?_, fun i₀ => ?_⟩
    · have := h 0
      rwa [h0, mul_one] at this
    · have := h i₀.succ
      rwa [hS] at this

theorem isPolytopeMonoid_univ_rank_zero {k : Type u} [Field k] (vk : Valuation k ℝ≥0) : IsPolytopeMonoid vk (Set.univ : Set (k × (Fin 0 → ℤ))) :=
  ⟨0, fun s => s.elim0, fun _ => rfl, (Set.eq_univ_of_forall fun _ s => s.elim0).symm⟩

theorem radical_span {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    (R : Subalgebra vk.integer K) (S : Set K) : radical R (span R S) = radical R S := by
  simp only [radical, span, Submodule.span_eq]

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B B' : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
  {F : FunctionFieldFormOver g B' K} {L : FunctionFieldFormOver g B K}

theorem subfieldUniformizer_ne_zero (F : FunctionFieldFormOver g B' K) : F.subfieldUniformizer ≠ 0 := fun h0 => F.ne (congrArg Subtype.val h0)

theorem mem_standardSimplexMonoid_iff_constantFieldMap (hU : FormLE F L) (hpi : constantFieldMap hU F.subfieldUniformizer = L.subfieldUniformizer) (r : ℕ) (q : F.E × (Fin r → ℤ)) :
    q ∈ standardSimplexMonoid F.valuation F.subfieldUniformizer r ↔ (constantFieldMap hU q.1, q.2) ∈ standardSimplexMonoid L.valuation L.subfieldUniformizer r := by
  have h1 : ∀ i, L.valuation (constantFieldMap hU q.1 * L.subfieldUniformizer ^ q.2 i) = F.valuation (q.1 * F.subfieldUniformizer ^ q.2 i) := fun i => by
    rw [← hpi, ← map_zpow₀, ← map_mul, valuation_constantFieldMap]
  show (F.valuation q.1 ≤ 1 ∧ ∀ i, F.valuation (q.1 * F.subfieldUniformizer ^ q.2 i) ≤ 1) ↔
    (L.valuation (constantFieldMap hU q.1) ≤ 1 ∧ ∀ i, L.valuation (constantFieldMap hU q.1 * L.subfieldUniformizer ^ q.2 i) ≤ 1)
  simp only [h1, valuation_constantFieldMap]

theorem exists_integer_mul_of_mem_standardSimplexMonoid (hU : FormLE F L) (hpi : constantFieldMap hU F.subfieldUniformizer = L.subfieldUniformizer) (r : ℕ) (q : L.E × (Fin r → ℤ)) (hq : q ∈ standardSimplexMonoid L.valuation L.subfieldUniformizer r) :
    ∃ c' : L.valuation.integer, ∃ q' ∈ standardSimplexMonoid F.valuation F.subfieldUniformizer r, q = ((c' : L.E) * constantFieldMap hU q'.1, q'.2) := by
  obtain ⟨c, a⟩ := q
  have hq1 : L.valuation c ≤ 1 := hq.1
  have hq2 : ∀ i, L.valuation (c * L.subfieldUniformizer ^ a i) ≤ 1 := hq.2
  let n : ℕ := Finset.univ.sup fun i => (-(a i)).toNat
  have h0 : L.valuation (c * L.subfieldUniformizer ^ (-((0 : ℕ) : ℤ))) ≤ 1 := by simpa using hq1
  have hn : L.valuation (c * L.subfieldUniformizer ^ (-(n : ℤ))) ≤ 1 := by
    refine Finset.sup_induction (p := fun n : ℕ => L.valuation (c * L.subfieldUniformizer ^ (-(n : ℤ))) ≤ 1) h0 ?_ ?_
    · intro a₁ h₁ a₂ h₂
      rcases le_total a₁ a₂ with h | h
      · rw [sup_eq_right.2 h]; exact h₂
      · rw [sup_eq_left.2 h]; exact h₁
    · intro i _
      by_cases hi : 0 ≤ a i
      · have : (-(a i)).toNat = 0 := Int.toNat_eq_zero.2 (by omega)
        rw [this]; exact h0
      · have : -(((-(a i)).toNat : ℕ) : ℤ) = a i := by
          rw [Int.toNat_of_nonneg (by omega)]; omega
        rw [this]; exact hq2 i
  have hlt : F.valuation F.subfieldUniformizer ≤ 1 := F.lt.le
  refine ⟨⟨c * L.subfieldUniformizer ^ (-(n : ℤ)), hn⟩, (F.subfieldUniformizer ^ n, a), ⟨?_, fun i => ?_⟩, ?_⟩
  · show F.valuation (F.subfieldUniformizer ^ n) ≤ 1
    rw [map_pow]; exact pow_le_one' hlt n
  · show F.valuation (F.subfieldUniformizer ^ n * F.subfieldUniformizer ^ a i) ≤ 1
    have h1 : (-(a i)).toNat ≤ n := Finset.le_sup (f := fun i => (-(a i)).toNat) (Finset.mem_univ i)
    have h2 : -(a i) ≤ ((-(a i)).toNat : ℤ) := Int.self_le_toNat _
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (n : ℤ) + a i by omega)
    rw [← zpow_natCast, ← zpow_add₀ (subfieldUniformizer_ne_zero F), hm, zpow_natCast, map_pow]
    exact pow_le_one' hlt m
  · show (c, a) = (c * L.subfieldUniformizer ^ (-(n : ℤ)) * constantFieldMap hU (F.subfieldUniformizer ^ n), a)
    rw [map_pow, hpi, zpow_neg, zpow_natCast, inv_mul_cancel_right₀ (pow_ne_zero n (subfieldUniformizer_ne_zero L))]

theorem exists_integer_mul_of_rank_zero (hU : FormLE F L) (hpi : constantFieldMap hU F.subfieldUniformizer = L.subfieldUniformizer) (q : L.E × (Fin 0 → ℤ)) :
    ∃ c' : L.valuation.integer, ∃ q' ∈ (Set.univ : Set (F.E × (Fin 0 → ℤ))), q = ((c' : L.E) * constantFieldMap hU q'.1, q'.2) := by
  obtain ⟨c, a⟩ := q
  obtain ⟨N, hN⟩ := exists_pow_mul_valuation_le_one L.valuation L.subfieldUniformizer L.lt fun _ : Fin 1 => c
  refine ⟨⟨L.subfieldUniformizer ^ N * c, hN 0⟩, ((F.subfieldUniformizer ^ N)⁻¹, a), trivial, ?_⟩
  show (c, a) = (L.subfieldUniformizer ^ N * c * constantFieldMap hU (F.subfieldUniformizer ^ N)⁻¹, a)
  rw [map_inv₀, map_pow, hpi, mul_comm (L.subfieldUniformizer ^ N) c, mul_inv_cancel_right₀ (pow_ne_zero N (subfieldUniformizer_ne_zero L))]

theorem monomialTerm_zero {r : ℕ} (e' : Fin r → F.FormFieldˣ) (c : F.E) : monomialTerm e' (c, (0 : Fin r → ℤ)) = algebraMap F.E F.FormField c := by
  unfold monomialTerm
  simp

theorem radical_uniformizerIdeal_eq_monomialTerm_uniformizer {r : ℕ} (e' : Fin r → F.FormFieldˣ) (R : Subalgebra F.valuation.integer F.FormField) :
    radical R (F.uniformizerIdeal R) = radical R {monomialTerm e' (F.subfieldUniformizer, (0 : Fin r → ℤ))} := by
  rw [monomialTerm_zero]
  exact radical_span R _

theorem radical_uniformizerIdeal_eq_of_uniformizerForm_inv_mem (e' : Fin 0 → F.FormFieldˣ) (R : Subalgebra F.valuation.integer F.FormField) (hR : F.uniformizerForm⁻¹ ∈ R) :
    radical R (F.uniformizerIdeal R) = radical R {monomialTerm e' ((1 : F.E), (0 : Fin 0 → ℤ))} := by
  rw [monomialTerm_zero, map_one]
  have hp : F.uniformizerForm ∈ R := R.algebraMap_mem (⟨F.subfieldUniformizer, F.lt.le⟩ : F.valuation.integer)
  have hne : F.uniformizerForm ≠ 0 := (map_ne_zero (algebraMap F.E F.FormField)).2 (subfieldUniformizer_ne_zero F)
  have h1 : Submodule.span R ({F.uniformizerForm} : Set F.FormField) = Submodule.span R ({1} : Set F.FormField) := by
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_span_singleton.2 ⟨⟨F.uniformizerForm, hp⟩, mul_one _⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_span_singleton.2 ⟨⟨F.uniformizerForm⁻¹, hR⟩, inv_mul_cancel₀ hne⟩
  show radical R (span R {F.uniformizerForm}) = _
  rw [radical_span]
  simp only [radical, span, h1]

theorem eventually_isChartDefinedOverForm_and_data_descend (hI : IsDiscreteValuationRingIntegerOfDiscrete.{u}) (hld : LinearIndepOverFieldFormOverSubfield.{u}) (hd : SmallFormsUnderDirected.{u}) (hu : FormIsUnionOfFiniteLevelForms.{u})
    {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
    (L : FunctionFieldForm g K) (F₁ : FunctionFieldFormOverFracField g K) (A : Subalgebra g.vE.integer K) (hF₁ : FormLE F₁ L) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A)
    (hLA : IsChartDefinedOverForm L A) (hchL : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.restrictSubalgebra A)) {r c d : ℕ} (e : Fin r → L.FormFieldˣ) (y : Fin c → L.FormField)
    (W : Fin d → L.FormField) :
    EventuallyAmongSmallFormsUnder L F₁ fun F => ∀ hU : FormLE F L,
      IsChartDefinedOverForm F A ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (F.restrictSubalgebra A) ∧ L.restrictSubalgebra A = Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (F.restrictSubalgebra A : Set F.FormField)) ∧
      ∃ (e' : Fin r → F.FormFieldˣ) (y' : Fin c → F.FormField) (W' : Fin d → F.FormField),
        (∀ i, functionFieldMap hU (e' i) = e i) ∧ (∀ i, functionFieldMap hU (y' i) = y i) ∧ ∀ i, functionFieldMap hU (W' i) = W i := by
  classical
  obtain ⟨S, hS⟩ := hchL.1
  obtain ⟨F₂, h12, h2L, h2⟩ := eventually_subset_range_of_finite hd hu hF₁
    (Y := L.incl '' ((S ∪ Finset.univ.image (fun i => (e i : L.FormField)) ∪ Finset.univ.image y ∪ Finset.univ.image W : Finset L.FormField) :
      Set L.FormField)) ((Finset.finite_toSet _).image _) (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩)
  refine ⟨F₂, h12, h2L, fun F hF hFL hϖ hU => ?_⟩
  have hmem : ∀ x ∈ S ∪ Finset.univ.image (fun i => (e i : L.FormField)) ∪ Finset.univ.image y ∪ Finset.univ.image W,
      ∃ z : F.FormField, functionFieldMap hU z = x := fun x hx => by
    obtain ⟨z, hz⟩ := h2 F hF hFL hϖ (L.incl x) ⟨x, hx, rfl⟩
    exact ⟨z, L.incl.injective (by rw [inclusion_functionFieldMap, hz])⟩
  have hSubsetRange : ∀ x ∈ S, ∃ z : F.FormField, functionFieldMap hU z = x := fun x hx =>
    hmem x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  obtain ⟨hCL, hgen⟩ := isChartDefinedOverForm_of_adjoin_eq hU A hLA (S : Set L.FormField) hS hSubsetRange
  choose z hz using fun i : Fin r => hmem (e i : L.FormField) (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (e i : L.FormField)) (Finset.mem_univ i)))))
  choose y' hy using fun i : Fin c => hmem (y i) (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i))))
  choose W' hW using fun i : Fin d => hmem (W i) (Finset.mem_union_right _ (Finset.mem_image_of_mem W (Finset.mem_univ i)))
  have hz0 : ∀ i, z i ≠ 0 := fun i h0 => (e i).ne_zero (by rw [← hz i, h0, map_zero])
  exact ⟨hCL, ⟨fg_restrictSubalgebra_of_adjoin_finset hI hld hU A S hS hSubsetRange, exists_eq_div_restrictSubalgebra_of_formLE hI hld hU A hgen hchL.2.1, mem_restrictSubalgebra_of_isIntegral F A hA.2.2⟩, hgen,
    fun i => Units.mk0 (z i) (hz0 i), y', W', hz, hy, hW⟩

end Desingularization.SemistableReduction.LevelIdeals.EtaleChartDescent

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.LevelIdeals.FunctionFieldMaps Desingularization.SemistableReduction.LevelIdeals.EtaleChartDescent

theorem semistableLogChartDescends_of_smallFormsUnderDirected (hI : IsDiscreteValuationRingIntegerOfDiscrete.{u}) (hld : LinearIndepOverFieldFormOverSubfield.{u}) (hd : SmallFormsUnderDirected.{u}) (hu : FormIsUnionOfFiniteLevelForms.{u}) : SemistableLogChartDescends.{u} := by
  intro kk _ g K _ _ L F₁ A hF₁ hA hLA hc
  rcases hc with ⟨r, c, d, e, y, W, h⟩ | ⟨c, d, y, W, h⟩
  · obtain ⟨F₂, h12, h2L, h2⟩ := eventually_isChartDefinedOverForm_and_data_descend hI hld hd hu L F₁ A hF₁ hA hLA h.1 e y W
    refine ⟨F₂, h12, h2L, fun F hF hU hϖ => ?_⟩
    obtain ⟨hCL, hch, hgen, e', y', W', he, hy, hW⟩ := h2 F hF hU hϖ hU
    have hpi : constantFieldMap hU F.subfieldUniformizer = L.subfieldUniformizer := Subtype.ext hϖ
    have h' : IsLogChart L.uniformizerIdeal (L.restrictSubalgebra A) e (standardSimplexMonoid L.valuation L.subfieldUniformizer r) y W (constantFieldMap hU F.subfieldUniformizer, (0 : Fin r → ℤ)) := by rw [hpi]; exact h
    exact ⟨hCL, Or.inl ⟨r, c, d, e', y', W', isLogChart_of_functionFieldMap hI hld hU A hch hgen e y W
      (standardSimplexMonoid L.valuation L.subfieldUniformizer r) (F.subfieldUniformizer, 0) e' y' W' (standardSimplexMonoid F.valuation F.subfieldUniformizer r) he hy hW (mem_standardSimplexMonoid_iff_constantFieldMap hU hpi r) (exists_integer_mul_of_mem_standardSimplexMonoid hU hpi r)
      (isPolytopeMonoid_standardSimplexMonoid F.valuation F.subfieldUniformizer (subfieldUniformizer_ne_zero F) r) (fun _ R _ => radical_uniformizerIdeal_eq_monomialTerm_uniformizer e' R) h'⟩⟩
  · obtain ⟨F₂, h12, h2L, h2⟩ := eventually_isChartDefinedOverForm_and_data_descend hI hld hd hu L F₁ A hF₁ hA hLA h.1 (fun i : Fin 0 => i.elim0) y W
    refine ⟨F₂, h12, h2L, fun F hF hU hϖ => ?_⟩
    obtain ⟨hCL, hch, hgen, -, y', W', -, hy, hW⟩ := h2 F hF hU hϖ hU
    have hpi : constantFieldMap hU F.subfieldUniformizer = L.subfieldUniformizer := Subtype.ext hϖ
    have h' : IsLogChart L.uniformizerIdeal (L.restrictSubalgebra A) (r := 0) (fun i => i.elim0) Set.univ y W (constantFieldMap hU (1 : F.E), (0 : Fin 0 → ℤ)) := by
      rw [map_one]; exact h
    refine ⟨hCL, Or.inr ⟨c, d, y', W', isLogChart_of_functionFieldMap hI hld hU A hch hgen (fun i => i.elim0) y W
      Set.univ (1, 0) (fun i => i.elim0) y' W' Set.univ (fun i => i.elim0) hy hW (fun _ => ⟨fun _ => trivial, fun _ => trivial⟩)
      (fun q _ => exists_integer_mul_of_rank_zero hU hpi q) (isPolytopeMonoid_univ_rank_zero F.valuation) (fun hP R hR => radical_uniformizerIdeal_eq_of_uniformizerForm_inv_mem _ R ?_) h'⟩⟩
    obtain ⟨p, -, rfl⟩ := hR
    refine Algebra.subset_adjoin (Or.inl (hP (Algebra.subset_adjoin (Or.inl (Or.inl ⟨(F.subfieldUniformizer⁻¹, 0), trivial, ?_⟩)))))
    rw [monomialTerm_zero, map_inv₀]
    rfl

theorem semistableLogChartDescends_of_linearIndepOverFieldForm (hld : LinearIndepOverFieldFormOverSubfield.{u}) : SemistableLogChartDescends.{u} := semistableLogChartDescends_of_smallFormsUnderDirected isDiscreteValuationRingIntegerOfDiscrete hld smallFormsUnderDirected formIsUnionOfFiniteLevelForms

end Desingularization.SemistableReduction.LevelIdeals
