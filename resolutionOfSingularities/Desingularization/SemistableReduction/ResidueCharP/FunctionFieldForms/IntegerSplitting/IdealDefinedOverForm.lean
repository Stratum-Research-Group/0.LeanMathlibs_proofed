import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.CommonRefinement
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_iff_mem_span_inclusion_restrictSet {L : FunctionFieldFormOver g B K} {R : Subalgebra g.vE.integer K} {S : Set K} (hS : IsIdealDefinedOverForm L R S) (x : K) :
    x ∈ S ↔ x ∈ Submodule.span R (L.incl '' L.restrictSet S) := by
  constructor
  · intro h
    rw [hS] at h
    exact h
  · intro h
    rw [hS]
    exact h

theorem zero_mem_of_isIdealDefinedOverForm {L : FunctionFieldFormOver g B K} {R : Subalgebra g.vE.integer K} {S : Set K} (hS : IsIdealDefinedOverForm L R S) : (0 : K) ∈ S :=
  (mem_iff_mem_span_inclusion_restrictSet hS 0).mpr (Submodule.zero_mem _)

theorem add_mem_of_isIdealDefinedOverForm {L : FunctionFieldFormOver g B K} {R : Subalgebra g.vE.integer K} {S : Set K} (hS : IsIdealDefinedOverForm L R S) {x y : K}
    (hx : x ∈ S) (hy : y ∈ S) : x + y ∈ S :=
  (mem_iff_mem_span_inclusion_restrictSet hS _).mpr (Submodule.add_mem _ ((mem_iff_mem_span_inclusion_restrictSet hS x).mp hx) ((mem_iff_mem_span_inclusion_restrictSet hS y).mp hy))

theorem mul_mem_of_isIdealDefinedOverForm {L : FunctionFieldFormOver g B K} {R : Subalgebra g.vE.integer K} {S : Set K} (hS : IsIdealDefinedOverForm L R S) {r x : K}
    (hr : r ∈ R) (hx : x ∈ S) : r * x ∈ S := by
  have h := Submodule.smul_mem (Submodule.span R (L.incl '' L.restrictSet S)) (⟨r, hr⟩ : R) ((mem_iff_mem_span_inclusion_restrictSet hS x).mp hx)
  rw [Subalgebra.smul_def, smul_eq_mul] at h
  exact (mem_iff_mem_span_inclusion_restrictSet hS _).mpr h

theorem mem_of_mem_span_of_closed (R : Subalgebra g.vE.integer K) (T G : Set K) (h0 : (0 : K) ∈ T)
    (hadd : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) (hmul : ∀ r ∈ R, ∀ x ∈ T, r * x ∈ T) (hG : G ⊆ T) :
    ∀ x ∈ Submodule.span R G, x ∈ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hG hx
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x hx y hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact hmul r r.2 x hx

theorem span_restrictSubalgebra_restrictSet_eq (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) (S : Set K) (hS : IsIdealDefinedOverForm L R S) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) (L.restrictSet S) = L.restrictSet S := by
  apply Set.Subset.antisymm
  · intro y hy
    change y ∈ Submodule.span (L.restrictSubalgebra R) (L.restrictSet S) at hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hy
    | zero =>
      show L.incl 0 ∈ S
      rw [map_zero]
      exact zero_mem_of_isIdealDefinedOverForm hS
    | add y z _ _ hy hz =>
      show L.incl (y + z) ∈ S
      rw [map_add]
      exact add_mem_of_isIdealDefinedOverForm hS hy hz
    | smul r y _ hy =>
      show L.incl (r • y) ∈ S
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      exact mul_mem_of_isIdealDefinedOverForm hS r.2 hy
  · exact Submodule.subset_span

theorem sum_algebraMap_mul_inclusion_mem_span (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) (T : Set L.FormField) {m : ℕ} (e : Fin m → g.Eb)
    (he : ∀ j, g.vE (e j) ≤ 1) (U : Fin m → L.FormField) (hU : ∀ j, U j ∈ T) :
    ∑ j, algebraMap g.Eb K (e j) * L.incl (U j) ∈ Submodule.span R (L.incl '' T) := by
  refine Submodule.sum_mem _ fun j _ => ?_
  have h := Submodule.smul_mem (Submodule.span R (L.incl '' T))
    (⟨algebraMap g.Eb K (e j), R.algebraMap_mem (⟨e j, he j⟩ : g.vE.integer)⟩ : R)
    (Submodule.subset_span ⟨U j, hU j, rfl⟩)
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem sum_integerImage_mul_mem_restrictSet (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) (S : Set K) (hS : IsIdealDefinedOverForm L R S) {n : ℕ}
    (b : Fin n → L.FormField) (hb : ∀ p, b p ∈ L.integerImage) (u : Fin n → L.FormField) (hu : ∀ p, u p ∈ L.restrictSet S) :
    ∑ p, b p * u p ∈ L.restrictSet S := by
  rw [← span_restrictSubalgebra_restrictSet_eq L R S hS]
  show _ ∈ (Submodule.span (L.restrictSubalgebra R) (L.restrictSet S) : Set L.FormField)
  refine Submodule.sum_mem _ fun p _ => ?_
  have h := Submodule.smul_mem (Submodule.span (L.restrictSubalgebra R) (L.restrictSet S)) (⟨b p, integerImage_subset_restrictSubalgebra L R (hb p)⟩ : L.restrictSubalgebra R)
    (Submodule.subset_span (hu p))
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem exists_sum_restrictSet_of_mem {L : FunctionFieldFormOver g B K} {R : Subalgebra g.vE.integer K} (hR : IsChartDefinedOverForm L R) {S : Set K} (hS : IsIdealDefinedOverForm L R S)
    {x : K} (hx : x ∈ S) : ∃ (n : ℕ) (c : Fin n → g.Eb) (u : Fin n → L.FormField), (∀ p, g.vE (c p) ≤ 1) ∧
      (∀ p, u p ∈ L.restrictSet S) ∧ x = ∑ p, algebraMap g.Eb K (c p) * L.incl (u p) := by
  have h1 := mem_integer_span_of_mem_chart_span L R hR (L.restrictSet S) (span_restrictSubalgebra_restrictSet_eq L R S hS) x ((mem_iff_mem_span_inclusion_restrictSet hS x).mp hx)
  obtain ⟨n, f, gg, hsum⟩ := Submodule.mem_span_set'.mp h1
  choose u hu hu' using fun i => (gg i).2
  refine ⟨n, fun i => (f i : g.Eb), u, fun i => (f i).2, hu, ?_⟩
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← hu' i]
  rfl

theorem isIdealDefinedOverForm_self (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) : IsIdealDefinedOverForm L R (R : Set K) := by
  ext x
  constructor
  · intro hx
    show x ∈ (Submodule.span R (L.incl '' L.restrictSet (R : Set K)) : Set K)
    have h := Submodule.smul_mem (Submodule.span R (L.incl '' L.restrictSet (R : Set K))) (⟨x, hx⟩ : R)
      (Submodule.subset_span ⟨1, show L.incl 1 ∈ (R : Set K) by rw [map_one]; exact R.one_mem, rfl⟩)
    rwa [Subalgebra.smul_def, smul_eq_mul, map_one, mul_one] at h
  · intro hx
    change x ∈ (Submodule.span R (L.incl '' L.restrictSet (R : Set K)) : Set K) at hx
    exact mem_of_mem_span_of_closed R (R : Set K) _ R.zero_mem (fun x hx y hy => R.add_mem hx hy) (fun r hr x hx => R.mul_mem hr hx)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy) x hx

theorem isIdealDefinedOverForm_inter (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hL : LinearIndepOverFieldFormOverSubfield.{u}) {L : FunctionFieldFormOver g B K} {A : Subalgebra g.vE.integer K}
    (hA : IsChartDefinedOverForm L A) {I J : Set K} (hI : IsIdealDefinedOverForm L A I) (hJ : IsIdealDefinedOverForm L A J) : IsIdealDefinedOverForm L A (I ∩ J) := by
  ext x
  constructor
  · rintro ⟨hxI, hxJ⟩
    obtain ⟨n, c, u, hc, hu, hx1⟩ := exists_sum_restrictSet_of_mem hA hI hxI
    obtain ⟨n', d, w, hd, hw, hx2⟩ := exists_sum_restrictSet_of_mem hA hJ hxJ
    obtain ⟨m, e, U, he, hxe, hU1, hU2⟩ := exists_common_refinement_of_integer_combinations hS hL L c hc u d hd w x hx1 hx2
    rw [hxe]
    refine sum_algebraMap_mul_inclusion_mem_span L A _ e he U fun j => ⟨?_, ?_⟩
    · obtain ⟨b, hb, hbU⟩ := hU1 j
      have h := sum_integerImage_mul_mem_restrictSet L A I hI b hb u hu
      rw [← hbU] at h
      exact h
    · obtain ⟨b, hb, hbU⟩ := hU2 j
      have h := sum_integerImage_mul_mem_restrictSet L A J hJ b hb w hw
      rw [← hbU] at h
      exact h
  · intro hx
    change x ∈ (Submodule.span A (L.incl '' L.restrictSet (I ∩ J)) : Set K) at hx
    exact mem_of_mem_span_of_closed A (I ∩ J) _ ⟨zero_mem_of_isIdealDefinedOverForm hI, zero_mem_of_isIdealDefinedOverForm hJ⟩
      (fun x hx y hy => ⟨add_mem_of_isIdealDefinedOverForm hI hx.1 hy.1, add_mem_of_isIdealDefinedOverForm hJ hx.2 hy.2⟩)
      (fun r hr x hx => ⟨mul_mem_of_isIdealDefinedOverForm hI hr hx.1, mul_mem_of_isIdealDefinedOverForm hJ hr hx.2⟩)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy) x hx

theorem isIdealDefinedOverForm_inter_subalgebra_of_le (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hL : LinearIndepOverFieldFormOverSubfield.{u}) {L : FunctionFieldFormOver g B K} {A A' : Subalgebra g.vE.integer K}
    (hA : IsChartDefinedOverForm L A) (hA' : IsChartDefinedOverForm L A') (hAA' : A ≤ A') {I' : Set K} (hI' : IsIdealDefinedOverForm L A' I') :
    IsIdealDefinedOverForm L A (I' ∩ A) := by
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    obtain ⟨n, c, u, hc, hu, he1⟩ := exists_sum_restrictSet_of_mem hA' hI' hx1
    obtain ⟨n', d, w, hd, hw, he2⟩ := exists_sum_restrictSet_of_mem hA (isIdealDefinedOverForm_self L A) hx2
    obtain ⟨m, e, U, he, hxe, hU1, hU2⟩ := exists_common_refinement_of_integer_combinations hS hL L c hc u d hd w x he1 he2
    rw [hxe]
    refine sum_algebraMap_mul_inclusion_mem_span L A _ e he U fun j => ⟨?_, ?_⟩
    · obtain ⟨b, hb, hbU⟩ := hU1 j
      have h := sum_integerImage_mul_mem_restrictSet L A' I' hI' b hb u hu
      rw [← hbU] at h
      exact h
    · obtain ⟨b, hb, hbU⟩ := hU2 j
      have h := sum_integerImage_mul_mem_restrictSet L A (A : Set K) (isIdealDefinedOverForm_self L A) b hb w hw
      rw [← hbU] at h
      exact h
  · intro hx
    change x ∈ (Submodule.span A (L.incl '' L.restrictSet (I' ∩ (A : Set K))) : Set K) at hx
    exact mem_of_mem_span_of_closed A (I' ∩ (A : Set K)) _ ⟨zero_mem_of_isIdealDefinedOverForm hI', A.zero_mem⟩
      (fun x hx y hy => ⟨add_mem_of_isIdealDefinedOverForm hI' hx.1 hy.1, A.add_mem hx.2 hy.2⟩)
      (fun r hr x hx => ⟨mul_mem_of_isIdealDefinedOverForm hI' (hAA' hr) hx.1, A.mul_mem hr hx.2⟩)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy) x hx

end

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
