import Foliation.Statement.PrincipalizationRule
import ResolutionCharZero.Principalization.MarkedOrderReduction.PullbackCompare
import ResolutionCharZero.Blowup.Sequence

open AlgebraicGeometry CategoryTheory Limits Hironaka

universe u

namespace Foliation.AllRanks.Global.PrincipalizationRule

noncomputable def pullbackComparisonOfData {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSeq X') (s : BlowupSeq X)
    (r : ℕ → ℕ)
    (e : ∀ i, i ≤ s'.length → (s'.obj i ≅ pullback φ (s.structMap (r i))))
    (hr : r s'.length = s.length)
    (h1 : ∀ i, i < s'.length → r i < s.length)
    (h2 : ∀ i j, j ≤ s'.length → i < j → r i < r j)
    (h3 : ∀ i, i < s.length →
      ((∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structMap i))).support) ↔
        ∃ j, j < s'.length ∧ r j = i))
    (h4 : ∀ i, ∀ hi : i ≤ s'.length,
      (e i hi).hom ≫ pullback.fst φ (s.structMap (r i)) = s'.structMap i)
    (h5 : ∀ i, ∀ hi : i < s'.length, ∀ hr' : r i ≤ r (i + 1),
      s'.blowupMap i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ s.pullbackMap φ hr')
    (h6 : ∀ i, ∀ hi : i < s'.length,
      s'.center i = (s.center (r i)).comap ((e i hi.le).hom ≫ pullback.snd φ (s.structMap (r i)))) :
    PullbackComparison φ s' s where
  idx := r
  map j hj := (e j hj).hom ≫ pullback.snd φ (s.structMap (r j))
  idx_length := hr
  idx_lt := h1
  idx_strictMono j hj := h2 j (j + 1) hj (Nat.lt_succ_self j)
  isPullback j hj := by
    refine (IsPullback.of_iso_pullback ⟨?_⟩ (e j hj) (h4 j hj) rfl).flip
    rw [← h4 j hj, Category.assoc, pullback.condition, Category.assoc]
  step j hj := by
    rw [← Category.assoc, h5 j hj, Category.assoc, BlowupSeq.pullbackMap_snd, Category.assoc]
  center_comap j hj := h6 j hj
  center_ne_top j hj := by
    obtain ⟨x, hx⟩ := (h3 (r j) (h1 j hj)).2 ⟨j, hj, rfl⟩
    rw [Statement.ne_top_iff_support_nonempty, h6 j hj]
    refine ⟨(e j hj.le).inv.base x, ?_⟩
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.support_comap]
    have hxx : (e j hj.le).hom ((e j hj.le).inv x) = x := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    rw [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, hxx]
    exact hx
  omitted i hi hmiss z hz x' hx' := by
    obtain ⟨w, -, hw2⟩ := Scheme.Pullback.exists_preimage_pullback (f := φ) (g := s.structMap i) x' z hx'
    have hex : ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structMap i))).support := by
      refine ⟨w, ?_⟩
      rw [← hw2] at hz
      rw [Scheme.IdealSheafData.support_comap]
      exact hz
    obtain ⟨j, hj, hji⟩ := (h3 i hi).1 hex
    exact hmiss j hj hji

theorem pullbackComparisonOfData_topMap {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSeq X') (s : BlowupSeq X)
    (r : ℕ → ℕ)
    (e : ∀ i, i ≤ s'.length → (s'.obj i ≅ pullback φ (s.structMap (r i))))
    (hr : r s'.length = s.length) (h1 h2 h3 h4 h5 h6) :
    (pullbackComparisonOfData φ s' s r e hr h1 h2 h3 h4 h5 h6).topMap
      = (e s'.length le_rfl).hom ≫ pullback.snd φ (s.structMap (r s'.length)) ≫ s.down hr.ge := by
  have key : ∀ (a b : ℕ) (h : a = b), s.down h.ge = eqToHom (congrArg s.obj h) := by
    intro a b h
    subst h
    exact s.tower.map_id _
  show ((e s'.length le_rfl).hom ≫ pullback.snd φ (s.structMap (r s'.length))) ≫
      eqToHom (congrArg s.obj hr) = _
  rw [key _ _ hr, Category.assoc]

end Foliation.AllRanks.Global.PrincipalizationRule
