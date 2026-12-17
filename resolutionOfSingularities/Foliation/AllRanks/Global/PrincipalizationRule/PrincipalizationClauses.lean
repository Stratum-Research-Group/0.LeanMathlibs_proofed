import Foliation.AllRanks.Global.PrincipalizationRule.KollarPrincipalization
import ResolutionCharZero.Blowup.NoSuperfluous
import ResolutionCharZero.Blowup.NoetherianBlowup
import ResolutionCharZero.Blowup.Sequence
import ResolutionCharZero.Principalization.Seq.MarkedSeqLevels
import ResolutionCharZero.Principalization.Seq.TransportedDivisor
import ResolutionCharZero.Blowup.StrictTransform
import Foliation.Compat.Blowups.BlowupProper

open AlgebraicGeometry CategoryTheory Hironaka

universe u

namespace Foliation.AllRanks.Global.PrincipalizationRule

theorem idealSheafData_vanishingLocus_comap {Y Z : Scheme.{u}} (f : Y ⟶ Z) (J : Z.IdealSheafData) :
    ((J.comap f).support : Set Y) = f.base ⁻¹' (J.support : Set Z) := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

theorem idealSheafData_vanishingLocus_mul {Y : Scheme.{u}} (A B : Y.IdealSheafData) :
    ((A * B).support : Set Y) = (A.support : Set Y) ∪ (B.support : Set Y) := by
  simp [Scheme.IdealSheafData.support_mul]

section Seq

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData}

theorem preimage_vanishingLocus_eq_union_boundary (s : MarkedSeq p I [])
    (hN : ∀ i, i ≤ s.toBlowupSeq.length → IsLocallyNoetherian (s.toBlowupSeq.obj i)) :
    ∀ i, i ≤ s.toBlowupSeq.length →
      (s.toBlowupSeq.structMap i).base ⁻¹' (I.support : Set X) =
        ((s.ideal i).support : Set (s.toBlowupSeq.obj i)) ∪
          ⋃ D ∈ s.boundary i, (D.support : Set (s.toBlowupSeq.obj i)) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [s.ideal_zero, s.boundary_zero, idealSheafData_vanishingLocus_comap]
    simp
  | succ n ih =>
    intro hn
    have hlt : n < s.toBlowupSeq.length := hn
    have := hN (n + 1) hn
    have ih' := ih hlt.le
    set f := s.toBlowupSeq.blowupMap n
    set Z := s.toBlowupSeq.center n
    have hpre : (s.toBlowupSeq.structMap (n + 1)).base ⁻¹' (I.support : Set X) =
        f.base ⁻¹' ((s.toBlowupSeq.structMap n).base ⁻¹' (I.support : Set X)) := by
      rw [BlowupSeq.structMap_succ]; ext x; simp; exact Iff.rfl
    have hid : f.base ⁻¹' ((s.ideal n).support : Set _) =
        ((Z.comap f).support : Set _) ∪ ((s.ideal (n + 1)).support : Set _) := by
      rw [← idealSheafData_vanishingLocus_comap, ← s.ideal_succ n hlt, idealSheafData_vanishingLocus_mul]; rfl
    rw [hpre, ih', Set.preimage_union, hid, s.boundary_succ n hlt]
    apply Set.Subset.antisymm
    · intro x hx
      rcases hx with (hx | hx) | hx
      · refine Or.inr (Set.mem_iUnion₂.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hx⟩)
      · exact Or.inl hx
      · rw [Set.mem_preimage, Set.mem_iUnion₂] at hx
        obtain ⟨D, hD, hxD⟩ := hx
        by_cases hxZ : x ∈ ((Z.comap f).support : Set _)
        · refine Or.inr (Set.mem_iUnion₂.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hxZ⟩)
        · refine Or.inr (Set.mem_iUnion₂.mpr ⟨Desingularization.Blowup.strictTransform f Z D,
            List.mem_append_left _ (List.mem_map_of_mem hD), ?_⟩)
          rw [support_strictTransform_comap]
          refine subset_closure ⟨?_, hxZ⟩
          rw [idealSheafData_vanishingLocus_comap]; exact hxD
    · intro x hx
      rcases hx with hx | hx
      · exact Or.inl (Or.inr hx)
      · rw [Set.mem_iUnion₂] at hx
        obtain ⟨D', hD', hx⟩ := hx
        rcases List.mem_append.mp hD' with h | h
        · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h
          refine Or.inr ?_
          rw [Set.mem_preimage, Set.mem_iUnion₂]
          exact ⟨D, hD, TransportedDivisor.support_strictTransform_subset f Z D hx⟩
        · rw [List.mem_singleton] at h
          subst h
          exact Or.inl (Or.inl hx)

theorem markedSeq_centersOver (s : MarkedSeq p I [])
    (hN : ∀ i, i ≤ s.toBlowupSeq.length → IsLocallyNoetherian (s.toBlowupSeq.obj i)) :
    s.toBlowupSeq.CentersOver (I.support : Set X) := by
  intro i hi x hx
  have h1 : x ∈ ((s.ideal i).support : Set _) :=
    Scheme.IdealSheafData.support_antitone (s.ideal_vanishes i hi) hx
  have h2 := preimage_vanishingLocus_eq_union_boundary s hN i hi.le
  have h3 : x ∈ (s.toBlowupSeq.structMap i).base ⁻¹' (I.support : Set X) := by
    rw [h2]; exact Or.inl h1
  exact h3

theorem preimage_vanishingLocus_top_eq_iUnion_finalBoundary (s : MarkedSeq p I [])
    (hN : ∀ i, i ≤ s.toBlowupSeq.length → IsLocallyNoetherian (s.toBlowupSeq.obj i))
    (hfin : s.finalIdeal = ⊤) :
    s.toBlowupSeq.topMap.base ⁻¹' (I.support : Set X) =
      ⋃ D ∈ s.finalBoundary, (D.support : Set s.toBlowupSeq.top) := by
  have h := preimage_vanishingLocus_eq_union_boundary s hN _ le_rfl
  rw [MarkedSeq.finalIdeal_eq] at hfin
  rw [hfin] at h
  rw [BlowupSeq.topMap_eq_structMap, h, MarkedSeq.finalBoundary_eq]
  simp [Scheme.IdealSheafData.support_top]

end Seq

open Classical in

theorem iUnion_filter_ne_top {Y : Scheme.{u}} (L : List Y.IdealSheafData) :
    ⋃ D ∈ L.filter (fun D => decide (D ≠ ⊤)), (D.support : Set Y) = ⋃ D ∈ L, (D.support : Set Y) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨D, hD, hDx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨D, (List.mem_filter.mp hD).1, hDx⟩
  · intro x hx
    rw [Set.mem_iUnion₂] at hx ⊢
    obtain ⟨D, hD, hx⟩ := hx
    refine ⟨D, List.mem_filter.mpr ⟨hD, ?_⟩, hx⟩
    rw [decide_eq_true_eq]
    rintro rfl
    simp [Scheme.IdealSheafData.support_top] at hx

theorem isSNCPosition_of_sublist {k : Type u} [Field k] {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)}
    {E L : List Y.IdealSheafData} (hE : IsSNCPosition q E) (hL : L.Sublist E) : IsSNCPosition q L := by
  refine ⟨fun D hD => hE.1 D (hL.subset hD), fun x => ?_⟩
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hL
  have hget : ∀ i (hi : i < L.length), L[i] = E[(f ⟨i, hi⟩).1] := by
    intro i hi
    have := hf ⟨i, hi⟩
    simpa using this
  let a' : ℕ → Option (Fin m) := fun i => if h : i < L.length then a (f ⟨i, h⟩).1 else none
  refine ⟨U, hxU, m, c, a', ?_, ?_, ?_⟩
  · intro i hi j hj t hai haj
    simp only [a', dif_pos hi, dif_pos hj] at hai haj
    have h := h1 _ (f ⟨i, hi⟩).2 _ (f ⟨j, hj⟩).2 t hai haj
    have h' := f.injective (Fin.ext h)
    simpa using congrArg Fin.val h'
  · intro i hi hnone
    simp only [a', dif_pos hi] at hnone
    rw [hget i hi]
    exact h2 _ (f ⟨i, hi⟩).2 hnone
  · intro i hi t ht
    simp only [a', dif_pos hi] at ht
    rw [hget i hi]
    exact h3 _ (f ⟨i, hi⟩).2 t ht

theorem dense_compl_of_not_irreducibleComponent_subset {Y : Type*} [TopologicalSpace Y] (F : Set Y) (hF : IsClosed F)
    (h : ∀ C ∈ irreducibleComponents Y, ¬ C ⊆ F) : Dense Fᶜ := by
  rw [dense_iff_inter_open]
  intro V hV ⟨x, hx⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hVF : V ⊆ F := fun y hy => by
    by_contra hyF
    have : y ∈ V ∩ Fᶜ := ⟨hy, hyF⟩
    rw [hne] at this
    exact this
  apply h (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  have hC : irreducibleComponent x ⊆ closure (irreducibleComponent x ∩ V) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen isIrreducible_irreducibleComponent.isPreirreducible
      hV ⟨x, mem_irreducibleComponent, hx⟩
  exact hC.trans (closure_minimal (Set.inter_subset_right.trans hVF) hF)

theorem dense_compl_iUnion_vanishingLocus_of_isEffectiveCartier {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (hL : ∀ D ∈ L, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) :
    Dense (⋃ D ∈ L, (D.support : Set Y))ᶜ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : Dense (a.support : Set Y)ᶜ :=
      dense_compl_of_not_irreducibleComponent_subset _ a.support.2
        (fun C hC hCs => effectiveCartierNoComponent Y a (hL a List.mem_cons_self) C hC hCs)
    have hrest := ih (fun D hD => hL D (List.mem_cons_of_mem _ hD))
    have heq : (⋃ D ∈ a :: L, (D.support : Set Y))ᶜ =
        (a.support : Set Y)ᶜ ∩ (⋃ D ∈ L, (D.support : Set Y))ᶜ := by
      simp [Set.compl_union]
    rw [heq]
    exact ha.inter_of_isOpen_left hrest a.support.2.isOpen_compl

theorem isProper_blowupSeq_structMap {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] (s : BlowupSeq X) :
    ∀ i : ℕ, i ≤ s.length → IsProper (s.structMap i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [BlowupSeq.structMap_zero s]
    infer_instance
  | succ n ih =>
    intro hn
    have hlt : n < s.length := hn
    have : AlgebraicGeometry.IsNoetherian (s.obj n) := isNoetherian_blowupSeq_obj s n (le_of_lt hlt)
    have : IsProper (s.structMap n) := ih (le_of_lt hlt)
    have : IsProper (s.blowupMap n) := Desingularization.Blowup.blowupIsProper _ _ _ _ (s.isBlowup_blowupMap n hlt)
    rw [BlowupSeq.structMap_succ]
    infer_instance

end Foliation.AllRanks.Global.PrincipalizationRule
