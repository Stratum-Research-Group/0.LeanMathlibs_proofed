import Foliation.AllRanks.Global.PrincipalizationRule.KollarPrincipalization
import ResolutionCharZero.Principalization.MarkedOrderReduction.PullbackMarkedTransport

open AlgebraicGeometry CategoryTheory Limits Hironaka

universe u

namespace Foliation.AllRanks.Global.PrincipalizationRule

theorem boundaryEquiv_append_top {X : Scheme.{u}} (L : List X.IdealSheafData) :
    MarkedTriple.BoundaryEquiv (L ++ [⊤]) L := by
  rw [MarkedTriple.boundaryEquiv_iff]
  induction L with
  | nil => simp [MarkedTriple.nontrivialPart]
  | cons D t ih =>
      simp only [MarkedTriple.nontrivialPart, List.cons_append, List.filter_cons] at ih ⊢
      rw [ih]

theorem map_comap_eqToHom_list {F : ℕ → Scheme.{u}} (G : ∀ n, List (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).map (fun D => D.comap (f ≫ eqToHom (congrArg F h)))
      = (G a).map (fun D => D.comap f) := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e]
  simp

theorem boundary_succ_of_center_pullback_top {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (s : MarkedSeq p I E) (n : ℕ) (hn : n < s.toBlowupSeq.length)
    {W : Scheme.{u}} (f : W ⟶ s.toBlowupSeq.obj (n + 1))
    (hnoe : AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj (n + 1)))
    (hf : (s.toBlowupSeq.center n).comap (f ≫ s.toBlowupSeq.blowupMap n) = ⊤) :
    MarkedTriple.BoundaryEquiv ((s.boundary (n + 1)).map (fun D => D.comap f))
      ((s.boundary n).map (fun D => D.comap (f ≫ s.toBlowupSeq.blowupMap n))) := by
  have := hnoe
  have he : ((s.toBlowupSeq.center n).comap (s.toBlowupSeq.blowupMap n)).comap f = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hf
  have hfun : ((fun D : (s.toBlowupSeq.obj (n + 1)).IdealSheafData => D.comap f) ∘
      Desingularization.Blowup.strictTransform (s.toBlowupSeq.blowupMap n) (s.toBlowupSeq.center n))
      = fun D => D.comap (f ≫ s.toBlowupSeq.blowupMap n) := by
    funext D
    simp only [Function.comp_apply]
    rw [strictTransform_comap_of_comap_center_eq_top _ _ D f he,
      ← Scheme.IdealSheafData.comap_comp]
  rw [s.boundary_succ n hn, List.map_append, List.map_map, List.map_cons, List.map_nil,
    Desingularization.Blowup.exceptionalIdeal_eq_comap, he, hfun]
  exact boundaryEquiv_append_top _

theorem topTransport_boundary {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
    {g : Y ⟶ X} [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : MarkedSeq p I E) (s' : MarkedSeq q I' E')
    (c : PullbackComparison g s'.toBlowupSeq s.toBlowupSeq)
    (hE : MarkedTriple.BoundaryEquiv E' (E.map (fun D => D.comap g)))
    (hN : ∀ i : ℕ, i ≤ s.toBlowupSeq.length → AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.toBlowupSeq.length →
      AlgebraicGeometry.IsNoetherian (s'.toBlowupSeq.obj j)) :
    MarkedTriple.BoundaryEquiv (s'.boundary s'.toBlowupSeq.length)
      ((s.boundary s.toBlowupSeq.length).map (fun D => D.comap c.topMap)) := by
  have hrun : ∀ (j : ℕ) (hj : j ≤ s'.toBlowupSeq.length) (b : ℕ) (hb : b ≤ c.idx j) (a : ℕ)
      (hab : a ≤ b),
      (∀ t : ℕ, a ≤ t → t < b → ∀ j' : ℕ, j' < s'.toBlowupSeq.length → c.idx j' ≠ t) →
        MarkedTriple.BoundaryEquiv
          ((s.boundary a).map (fun D => D.comap (c.mapTo j hj a (le_trans hab hb))))
          ((s.boundary b).map (fun D => D.comap (c.mapTo j hj b hb))) := by
    intro j hj b
    induction b with
    | zero =>
        intro hb a hab _
        have ha0 : a = 0 := Nat.le_zero.1 hab
        subst ha0
        exact MarkedTriple.BoundaryEquiv.refl _
    | succ nn ihb =>
        intro hb a hab hun
        rcases Nat.lt_or_ge a (nn + 1) with h | h
        · have han : a ≤ nn := Nat.lt_succ_iff.1 h
          have hnb : nn ≤ c.idx j := le_trans (Nat.le_succ nn) hb
          have b1 := ihb hnb a han (fun t ht ht2 => hun t ht (Nat.lt_succ_of_lt ht2))
          have hnlt : nn < c.idx j := lt_of_lt_of_le (Nat.lt_succ_self nn) hb
          have hlen : c.idx j ≤ s.toBlowupSeq.length := c.idx_le_length j hj
          have hnlen : nn < s.toBlowupSeq.length := lt_of_lt_of_le hnlt hlen
          have hntop : (s.toBlowupSeq.center nn).comap (c.mapTo j hj nn hnb) = ⊤ :=
            c.comap_center_mapTo_eq_top j hj nn hnlt (hun nn han (Nat.lt_succ_self nn))
          have hmt : c.mapTo j hj nn hnb
              = c.mapTo j hj (nn + 1) hb ≫ s.toBlowupSeq.blowupMap nn :=
            c.mapTo_blowupMap j hj nn hnlt
          have htop2 : (s.toBlowupSeq.center nn).comap
              (c.mapTo j hj (nn + 1) hb ≫ s.toBlowupSeq.blowupMap nn) = ⊤ := by
            rw [← hmt]
            exact hntop
          have b2 := boundary_succ_of_center_pullback_top s nn hnlen (c.mapTo j hj (nn + 1) hb) (hN (nn + 1) hnlen) htop2
          refine b1.trans ?_
          rw [hmt]
          exact b2.symm
        · have hae : a = nn + 1 := le_antisymm hab h
          subst hae
          exact MarkedTriple.BoundaryEquiv.refl _
  have main : ∀ (j : ℕ) (hj : j ≤ s'.toBlowupSeq.length),
      MarkedTriple.BoundaryEquiv (s'.boundary j)
        ((s.boundary (c.idx j)).map (fun D => D.comap (c.map j hj))) := by
    intro j
    induction j with
    | zero =>
        intro hj0
        have hz : (0 : ℕ) ≤ c.idx 0 := Nat.zero_le _
        have r2 := hrun 0 hj0 (c.idx 0) le_rfl 0 hz
          (fun t _ ht => c.idx_unmatched_of_lt_idx_zero t ht)
        have hmi : c.mapTo 0 hj0 (c.idx 0) le_rfl = c.map 0 hj0 := c.mapTo_idx 0 hj0
        have hmap : MarkedTriple.BoundaryEquiv
            (E'.map (fun D => D.comap (s'.toBlowupSeq.structMap 0)))
            ((E.map (fun D => D.comap g)).map (fun D => D.comap (s'.toBlowupSeq.structMap 0))) :=
          MarkedTriple.BoundaryEquiv.map _ (by simp) hE
        have hlist : (E.map (fun D => D.comap g)).map (fun D => D.comap (s'.toBlowupSeq.structMap 0))
            = (E.map (fun D => D.comap (s.toBlowupSeq.structMap 0))).map
              (fun D => D.comap (c.mapTo 0 hj0 0 hz)) := by
          simp only [List.map_map]
          apply List.map_congr_left
          intro D _
          simp only [Function.comp_apply]
          rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
            c.mapTo_structMap]
        rw [s'.boundary_zero]
        refine hmap.trans ?_
        rw [hlist, ← s.boundary_zero, ← hmi]
        exact r2
    | succ n ih =>
        intro hj
        have hn : n < s'.toBlowupSeq.length := hj
        have hnle : n ≤ s'.toBlowupSeq.length := le_of_lt hn
        have ihB := ih hnle
        have hidxlt : c.idx n < s.toBlowupSeq.length := c.idx_lt n hn
        have hstr : c.idx n < c.idx (n + 1) := c.idx_strictMono n hn
        have hcen : s'.toBlowupSeq.center n
            = (s.toBlowupSeq.center (c.idx n)).comap (c.map n hnle) := c.center_comap n hn
        have hsq : IsPullback (c.mapTo (n + 1) hj (c.idx n + 1) hstr) (s'.toBlowupSeq.blowupMap n)
            (s.toBlowupSeq.blowupMap (c.idx n)) (c.map n hnle) := c.isPullback_step n hn
        have hw := hsq.w
        have hexc : (s'.toBlowupSeq.center n).comap (s'.toBlowupSeq.blowupMap n)
            = ((s.toBlowupSeq.center (c.idx n)).comap (s.toBlowupSeq.blowupMap (c.idx n))).comap
              (c.mapTo (n + 1) hj (c.idx n + 1) hstr) := by
          rw [hcen, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
        have hblow : Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.toBlowupSeq.blowupMap (c.idx n)) (s.toBlowupSeq.center (c.idx n)) :=
          s.toBlowupSeq.isBlowup_blowupMap _ hidxlt
        have : AlgebraicGeometry.Flat (c.map n hnle) := c.flat_map n hnle
        have := hN (c.idx n + 1) hidxlt
        have := hN' (n + 1) hj
        have hST : ∀ D : (s.toBlowupSeq.obj (c.idx n)).IdealSheafData,
            (Desingularization.Blowup.strictTransform (s.toBlowupSeq.blowupMap (c.idx n)) (s.toBlowupSeq.center (c.idx n)) D).comap
                (c.mapTo (n + 1) hj (c.idx n + 1) hstr)
              = Desingularization.Blowup.strictTransform (s'.toBlowupSeq.blowupMap n) (s'.toBlowupSeq.center n)
                (D.comap (c.map n hnle)) := by
          intro D
          rw [comap_strictTransform_of_flat_of_isLocallyNoetherian (s.toBlowupSeq.blowupMap (c.idx n))
            (c.map n hnle) (s'.toBlowupSeq.blowupMap n)
            (c.mapTo (n + 1) hj (c.idx n + 1) hstr) hsq
            (s.toBlowupSeq.center (c.idx n)) D hblow, ← hcen]
        have hB2 : ((s.boundary (c.idx n)).map (fun D => D.comap (c.map n hnle))).map
              (Desingularization.Blowup.strictTransform (s'.toBlowupSeq.blowupMap n) (s'.toBlowupSeq.center n)) ++
                [(s'.toBlowupSeq.center n).comap (s'.toBlowupSeq.blowupMap n)]
            = (s.boundary (c.idx n + 1)).map
              (fun D => D.comap (c.mapTo (n + 1) hj (c.idx n + 1) hstr)) := by
          rw [s.boundary_succ (c.idx n) hidxlt, List.map_append, List.map_map, List.map_map,
            List.map_cons, List.map_nil, Desingularization.Blowup.exceptionalIdeal_eq_comap, ← hexc]
          congr 1
          apply List.map_congr_left
          intro D _
          exact (hST D).symm
        have hB1 : MarkedTriple.BoundaryEquiv (s'.boundary (n + 1))
            (((s.boundary (c.idx n)).map (fun D => D.comap (c.map n hnle))).map
              (Desingularization.Blowup.strictTransform (s'.toBlowupSeq.blowupMap n) (s'.toBlowupSeq.center n)) ++
                [(s'.toBlowupSeq.center n).comap (s'.toBlowupSeq.blowupMap n)]) := by
          rw [s'.boundary_succ n hn, Desingularization.Blowup.exceptionalIdeal_eq_comap]
          exact (MarkedTriple.BoundaryEquiv.map _ (strictTransform_of_top _ _) ihB).append
            (MarkedTriple.BoundaryEquiv.refl _)
        have r2 := hrun (n + 1) hj (c.idx (n + 1)) le_rfl (c.idx n + 1) hstr
          (fun t ht ht2 => c.idx_unmatched_of_between n hj t (by omega) ht2)
        have hmi : c.mapTo (n + 1) hj (c.idx (n + 1)) le_rfl = c.map (n + 1) hj :=
          c.mapTo_idx (n + 1) hj
        refine hB1.trans ?_
        rw [hB2, ← hmi]
        exact r2
  have hmB := main s'.toBlowupSeq.length le_rfl
  have e2 : (s.boundary s.toBlowupSeq.length).map (fun D => D.comap c.topMap)
      = (s.boundary (c.idx s'.toBlowupSeq.length)).map
        (fun D => D.comap (c.map s'.toBlowupSeq.length le_rfl)) :=
    map_comap_eqToHom_list (F := s.toBlowupSeq.obj) (fun n => s.boundary n) c.idx_length
      (c.map s'.toBlowupSeq.length le_rfl)
  rw [e2]
  exact hmB

end Foliation.AllRanks.Global.PrincipalizationRule
