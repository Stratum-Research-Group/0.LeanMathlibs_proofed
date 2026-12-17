import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LinearIndependenceOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_integerImage_combination_of_inclusion_eq_sum (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hL : LinearIndepOverFieldFormOverSubfield.{u}) (L : FunctionFieldFormOver g B K) {n : ℕ} (c : Fin n → g.Eb)
    (hc : ∀ p, g.vE (c p) ≤ 1) (u : Fin n → L.FormField) (y : L.FormField)
    (h : L.incl y = ∑ p, algebraMap g.Eb K (c p) * L.incl (u p)) :
    ∃ b : Fin n → L.FormField, (∀ p, b p ∈ L.integerImage) ∧ y = ∑ p, b p * u p := by
  obtain ⟨m', e, a, he0, heb, hind, haE, hca⟩ := hS kk g B L.toDiscreteSubfieldOver n c hc
  choose a' ha' using fun i j => L.exists_inclusion_eq_algebraMap_of_mem_subfield (a i j) (haE i j).1
  set z : Fin (m' + 1) → L.FormField := fun j => ∑ i, a' i j * u i with hz'
  have hz : ∀ j, L.incl (z j) = ∑ i, algebraMap g.Eb K (a i j) * L.incl (u i) := by
    intro j; simp only [hz', map_sum, map_mul, ha']
  have hy' : L.incl y = ∑ j, algebraMap g.Eb K (e j) * L.incl (z j) := by
    rw [h]
    simp only [hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hca i, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  have hrel : ∑ j, algebraMap g.Eb K (e j) * L.incl (z j - if j = 0 then y else 0) = 0 := by
    have h2 : ∀ j, algebraMap g.Eb K (e j) * L.incl (if j = 0 then y else 0) =
        if j = 0 then L.incl y else 0 := by
      intro j
      split_ifs with h
      · subst h; rw [he0, map_one, one_mul]
      · rw [map_zero, mul_zero]
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ← hy']
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_ite_eq']
    simp
  have h3 := hL kk g B K L (m' + 1) e _ hind hrel 0
  simp only [if_true, sub_eq_zero] at h3
  exact ⟨fun i => a' i 0, fun i => ⟨a i 0, (haE i 0).1, (haE i 0).2, ha' i 0⟩, by rw [← h3]⟩

theorem integerImage_subset_restrictSubalgebra (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) :
    L.integerImage ⊆ (L.restrictSubalgebra R : Set L.FormField) := by
  rintro y ⟨x, _, hx1, hxy⟩
  rw [SetLike.mem_coe]
  show L.incl y ∈ R
  rw [hxy]
  exact Subalgebra.algebraMap_mem _ (⟨x, hx1⟩ : g.vE.integer)

theorem mem_integer_span_of_mem_chart_span (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) (hR : IsChartDefinedOverForm L R) (I' : Set L.FormField)
    (hI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) I' = I') :
    ∀ x ∈ Submodule.span R (L.incl '' I'), x ∈ Submodule.span g.vE.integer (L.incl '' I') := by
  set M := Submodule.span g.vE.integer (L.incl '' I') with hM
  have hclos : ∀ r ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R), ∀ x ∈ M, r * x ∈ M := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      obtain ⟨t, ht, rfl⟩ := hr
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        rw [← map_mul]
        apply Submodule.subset_span
        refine ⟨t * i, ?_, rfl⟩
        have h := Submodule.smul_mem (Submodule.span (L.restrictSubalgebra R) I') (⟨t, ht⟩ : L.restrictSubalgebra R)
          (Submodule.subset_span hi)
        rw [Subalgebra.smul_def, smul_eq_mul] at h
        unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at hI
        rw [← hI]
        exact h
      | zero => rw [mul_zero]; exact M.zero_mem
      | add x y _ _ hx hy => rw [mul_add]; exact M.add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact M.smul_mem c hx
    | algebraMap c => intro x hx; rw [← Algebra.smul_def]; exact M.smul_mem c hx
    | add r1 r2 _ _ h1 h2 => intro x hx; rw [add_mul]; exact M.add_mem (h1 x hx) (h2 x hx)
    | mul r1 r2 _ _ h1 h2 => intro x hx; rw [mul_assoc]; exact h1 _ (h2 x hx)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact M.zero_mem
  | add x y _ _ hx hy => exact M.add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact hclos r (le_of_eq hR r.2) x hx

theorem restrictSet_extendIdeal_eq (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hL : LinearIndepOverFieldFormOverSubfield.{u}) (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K)
    (hR : IsChartDefinedOverForm L R) (I' : Set L.FormField) (hI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) I' = I') :
    L.restrictSet (L.extendIdeal R I') = I' := by
  ext y
  constructor
  · intro hy
    have h1 := mem_integer_span_of_mem_chart_span L R hR I' hI (L.incl y) hy
    obtain ⟨n, f, gg, hsum⟩ := Submodule.mem_span_set'.mp h1
    choose u hu hu' using fun i => (gg i).2
    obtain ⟨b, hb, hyb⟩ := exists_integerImage_combination_of_inclusion_eq_sum hS hL L (fun i => (f i : g.Eb)) (fun i => (f i).2) u y (by
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, ← hu' i]
      rfl)
    rw [hyb]
    have h2 : ∑ p, b p * u p ∈ Submodule.span (L.restrictSubalgebra R) I' := by
      refine Submodule.sum_mem _ fun p _ => ?_
      have h := Submodule.smul_mem (Submodule.span (L.restrictSubalgebra R) I')
        (⟨b p, integerImage_subset_restrictSubalgebra L R (hb p)⟩ : L.restrictSubalgebra R) (Submodule.subset_span (hu p))
      rwa [Subalgebra.smul_def, smul_eq_mul] at h
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at hI
    rw [← hI]
    exact h2
  · intro hy
    exact Submodule.subset_span ⟨y, hy, rfl⟩

end

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
