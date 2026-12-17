import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.DiscreteSubfield
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.Compositum
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B B' : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem SubfieldCompositum.le_iff_subfield_le_and_fieldRange_le (F N : FunctionFieldFormOver g B K) : F ≤ N ↔ F.E ≤ N.E ∧ F.incl.fieldRange ≤ N.incl.fieldRange := Iff.rfl

theorem SubfieldCompositum.inclusion_mem_compositum_of_eq_sum (F : FunctionFieldFormOver g B' K) (L : FunctionFieldFormOver g B K) (hU : FormLE F L) (y : L.FormField) :
    ∀ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → F.FormField), L.incl y = ∑ i, algebraMap g.Eb K (c i) * F.incl (f i) →
      L.incl y ∈ SubfieldCompositum.compositum F L.E := by
  intro n
  induction n with
  | zero =>
    intro c f h
    rw [h, Fin.sum_univ_zero]
    exact zero_mem _
  | succ n ih =>
    intro c f h
    have hpre : ∀ i, ∃ z : L.FormField, L.incl z = F.incl (f i) := fun i => hU.2 ⟨f i, rfl⟩
    choose z hz using hpre
    have hrel : ∑ i : Fin (n + 1 + 1), algebraMap g.Eb K ((Fin.cons (-1) c : Fin (n + 1 + 1) → g.Eb) i) *
        L.incl ((Fin.cons y z : Fin (n + 1 + 1) → L.FormField) i) = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hz]
      rw [← h, map_neg, map_one]; ring
    obtain ⟨e, heE, he0, hes⟩ := L.ld (n + 1 + 1) (Fin.cons y z) (Fin.cons (-1) c) hrel
      ⟨0, by rw [Fin.cons_zero]; exact neg_ne_zero.mpr one_ne_zero⟩
    rw [Fin.sum_univ_succ] at hes
    simp only [Fin.cons_zero, Fin.cons_succ, hz] at hes
    by_cases h0 : e 0 = 0
    · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), e j.succ ≠ 0 := by
        obtain ⟨i, hi⟩ := he0
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact absurd h0 hi
        · exact ⟨j, hi⟩
      rw [h0, map_zero, zero_mul, zero_add, Fin.sum_univ_succAbove _ j] at hes
      rw [Fin.sum_univ_succAbove _ j] at h
      have ha : algebraMap g.Eb K (e j.succ) ≠ 0 := (map_ne_zero _).mpr hj
      refine ih (fun i => c (j.succAbove i) - c j * (e j.succ)⁻¹ * e (j.succAbove i).succ) (fun i => f (j.succAbove i)) ?_
      have e2 : ∑ i, algebraMap g.Eb K (c (j.succAbove i) - c j * (e j.succ)⁻¹ * e (j.succAbove i).succ) *
            F.incl (f (j.succAbove i)) =
          ∑ i, algebraMap g.Eb K (c (j.succAbove i)) * F.incl (f (j.succAbove i)) -
            algebraMap g.Eb K (c j) * (algebraMap g.Eb K (e j.succ))⁻¹ *
              ∑ i, algebraMap g.Eb K (e (j.succAbove i).succ) * F.incl (f (j.succAbove i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sub, map_mul, map_mul, map_inv₀]; ring
      have e3 : F.incl (f j) = -((algebraMap g.Eb K (e j.succ))⁻¹ *
          ∑ i, algebraMap g.Eb K (e (j.succAbove i).succ) * F.incl (f (j.succAbove i))) := by
        rw [eq_neg_of_add_eq_zero_right hes, mul_neg, neg_neg, inv_mul_cancel_left₀ ha]
      rw [h, e2, e3]; ring
    · have ha : algebraMap g.Eb K (e 0) ≠ 0 := (map_ne_zero _).mpr h0
      have e3 : L.incl y = -((algebraMap g.Eb K (e 0))⁻¹ * ∑ i : Fin (n + 1), algebraMap g.Eb K (e i.succ) * F.incl (f i)) := by
        rw [eq_neg_of_add_eq_zero_right hes, mul_neg, neg_neg, inv_mul_cancel_left₀ ha]
      rw [e3]
      exact neg_mem (mul_mem (inv_mem (SubfieldCompositum.algebraMap_mem_compositum F L.E _ (heE 0)))
        (sum_mem fun i _ => mul_mem (SubfieldCompositum.algebraMap_mem_compositum F L.E _ (heE _)) (SubfieldCompositum.inclusion_mem_compositum F L.E _)))

theorem SubfieldCompositum.inclusion_mem_compositum_subfield_of_formLE (F : FunctionFieldFormOver g B' K) (L : FunctionFieldFormOver g B K) (hU : FormLE F L) (y : L.FormField) :
    L.incl y ∈ SubfieldCompositum.compositum F L.E := by
  obtain ⟨n, c, f, h⟩ := F.gen (L.incl y)
  exact SubfieldCompositum.inclusion_mem_compositum_of_eq_sum F L hU y n c f h

theorem SubfieldCompositum.compositum_le_fieldRange (F : FunctionFieldFormOver g B' K) (L : FunctionFieldFormOver g B K) (hU : FormLE F L) (E' : Subfield g.Eb) (hE : E' ≤ L.E) :
    SubfieldCompositum.compositum F E' ≤ L.incl.fieldRange :=
  SubfieldCompositum.compositum_le F E' _ (fun y => hU.2 ⟨y, rfl⟩) fun x hx => ⟨algebraMap L.E L.FormField ⟨x, hE hx⟩, L.compat _⟩

theorem SubfieldCompositum.exists_finset_mem_compositum_of_mem (F : FunctionFieldFormOver g B' K) (E' : Subfield g.Eb) (x : K) (hx : x ∈ SubfieldCompositum.compositum F E') :
    ∃ t : Finset g.Eb, (∀ a ∈ t, a ∈ E') ∧ ∀ E'' : Subfield g.Eb, (∀ a ∈ t, a ∈ E'') → x ∈ SubfieldCompositum.compositum F E'' := by
  classical
  have two : ∀ (op : K → K → K), (∀ (T : Subfield K) (a b : K), a ∈ T → b ∈ T → op a b ∈ T) → ∀ a b : K,
      (∃ t : Finset g.Eb, (∀ a ∈ t, a ∈ E') ∧ ∀ E'' : Subfield g.Eb, (∀ a ∈ t, a ∈ E'') → a ∈ SubfieldCompositum.compositum F E'') →
      (∃ t : Finset g.Eb, (∀ a ∈ t, a ∈ E') ∧ ∀ E'' : Subfield g.Eb, (∀ a ∈ t, a ∈ E'') → b ∈ SubfieldCompositum.compositum F E'') →
      ∃ t : Finset g.Eb, (∀ a ∈ t, a ∈ E') ∧ ∀ E'' : Subfield g.Eb, (∀ a ∈ t, a ∈ E'') → op a b ∈ SubfieldCompositum.compositum F E'' := by
    rintro op hop a b ⟨t1, h1, h1'⟩ ⟨t2, h2, h2'⟩
    exact ⟨t1 ∪ t2, fun a ha => (Finset.mem_union.1 ha).elim (h1 a) (h2 a), fun E'' h =>
      hop _ _ _ (h1' E'' fun a ha => h a (Finset.mem_union_left _ ha)) (h2' E'' fun a ha => h a (Finset.mem_union_right _ ha))⟩
  refine Subfield.closure_induction (motive := fun x _ => ∃ t : Finset g.Eb, (∀ a ∈ t, a ∈ E') ∧
    ∀ E'' : Subfield g.Eb, (∀ a ∈ t, a ∈ E'') → x ∈ SubfieldCompositum.compositum F E'') ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ (⟨y, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨∅, fun a ha => absurd ha (Finset.notMem_empty a), fun E'' _ => SubfieldCompositum.inclusion_mem_compositum F E'' y⟩
    · exact ⟨{a}, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact ha,
        fun E'' h => SubfieldCompositum.algebraMap_mem_compositum F E'' a (h a (Finset.mem_singleton_self a))⟩
  · exact ⟨∅, fun a ha => absurd ha (Finset.notMem_empty a), fun E'' _ => one_mem _⟩
  · exact fun a b _ _ ha hb => two (· + ·) (fun T _ _ => T.add_mem) a b ha hb
  · rintro a _ ⟨t, h1, h2⟩
    exact ⟨t, h1, fun E'' h => neg_mem (h2 E'' h)⟩
  · rintro a _ ⟨t, h1, h2⟩
    exact ⟨t, h1, fun E'' h => inv_mem (h2 E'' h)⟩
  · exact fun a b _ _ ha hb => two (· * ·) (fun T _ _ => T.mul_mem) a b ha hb

theorem SubfieldCompositum.fieldRange_le_of_generators_mem (F : FunctionFieldFormOver g B' K) (T : Subfield K) (sK : Finset F.FormField)
    (hK : IntermediateField.adjoin F.E (sK : Set F.FormField) = ⊤) (h1 : ∀ c ∈ F.E, algebraMap g.Eb K c ∈ T)
    (h2 : ∀ x ∈ sK, F.incl x ∈ T) : F.incl.fieldRange ≤ T := by
  rintro _ ⟨y, rfl⟩
  have hle : (IntermediateField.adjoin F.E (sK : Set F.FormField)).toSubfield ≤ T.comap F.incl := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | hy)
    · show F.incl (algebraMap F.E F.FormField c) ∈ T
      rw [F.compat]; exact h1 _ c.2
    · exact h2 _ hy
  apply hle
  show y ∈ IntermediateField.adjoin F.E (sK : Set F.FormField)
  rw [hK]; trivial

theorem SubfieldCompositum.exists_discreteSubfield_le_with_uniformizer_eq (L : DiscreteSubfieldOver g B) (hB : g.F₀ ≤ L.E) (S : Finset g.Eb) (hS : ∀ a ∈ S, a ∈ L.E) :
    ∃ M : DiscreteSubfieldOverFracField g, M.E ≤ L.E ∧ (∀ a ∈ S, a ∈ M.E) ∧ M.ϖ = L.ϖ := by
  classical
  have hEL : Subfield.closure ((g.F₀ : Set g.Eb) ∪ ((insert L.ϖ S : Finset g.Eb) : Set g.Eb)) ≤ L.E := by
    refine Subfield.closure_le.mpr ?_
    rintro x (hx | hx)
    · exact hB hx
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx
      · exact L.mem
      · exact hS x hx
  refine ⟨SubfieldCompositum.restrictToSubfield L _ (fun x hx => Subfield.subset_closure (Or.inl hx)) ⟨insert L.ϖ S, rfl⟩
    (Subfield.subset_closure (Or.inl g.π_mem))
    (Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))) hEL, hEL, fun a ha => ?_, rfl⟩
  exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ha)))

theorem SubfieldCompositum.subfield_le_of_base_le_of_generators_mem (F : DiscreteSubfieldOver g B') (s : Finset g.Eb) (hs : F.E = Subfield.closure ((B' : Set g.Eb) ∪ (s : Set g.Eb)))
    (E : Subfield g.Eb) (h1 : B' ≤ E) (h2 : ∀ a ∈ s, a ∈ E) : F.E ≤ E := by
  rw [hs]
  refine Subfield.closure_le.mpr ?_
  rintro x (hx | hx)
  · exact h1 hx
  · exact h2 x hx

theorem SubfieldCompositum.mem_subfield_of_eq_closure (F : DiscreteSubfieldOver g B') (s : Finset g.Eb) (hs : F.E = Subfield.closure ((B' : Set g.Eb) ∪ (s : Set g.Eb)))
    (a : g.Eb) (ha : a ∈ s) : a ∈ F.E := by
  rw [hs]; exact Subfield.subset_closure (Or.inr ha)

end Desingularization.SemistableReduction.LevelIdeals
