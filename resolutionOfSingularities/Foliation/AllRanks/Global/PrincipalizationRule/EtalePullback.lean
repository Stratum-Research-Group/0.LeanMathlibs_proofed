import Foliation.AllRanks.Global.PrincipalizationRule.BoundaryTransport
import Foliation.AllRanks.Global.PrincipalizationRule.PullbackComparisonOfData
import ResolutionCharZero.Principalization.Seq.MarkedSeqLevels
import ResolutionCharZero.Blowup.NoetherianBlowup

open AlgebraicGeometry CategoryTheory Limits Hironaka

universe u

namespace Foliation.AllRanks.Global.PrincipalizationRule

open Classical in

theorem filter_ne_map_filter_ne {α β : Type*} (T : α) (T' : β) (f : α → β) (hf : f T = T') (L : List α) :
    ((L.filter (fun D => decide (D ≠ T))).map f).filter (fun D => decide (D ≠ T'))
      = (L.map f).filter (fun D => decide (D ≠ T')) := by
  induction L with
  | nil => rfl
  | cons D t ih =>
      by_cases hD : D = T
      · subst hD
        rw [List.filter_cons_of_neg (by simp), List.map_cons, List.filter_cons_of_neg (by simp [hf]), ih]
      · rw [List.filter_cons_of_pos (by simpa using hD), List.map_cons, List.map_cons,
          List.filter_cons, List.filter_cons, ih]

open Classical in

theorem filter_eq_nontrivialPart {X : Scheme.{u}} (L : List X.IdealSheafData) :
    L.filter (fun D => decide (D ≠ ⊤)) = MarkedTriple.nontrivialPart L := by
  unfold MarkedTriple.nontrivialPart
  apply List.filter_congr
  intro D _
  rw [Bool.eq_iff_iff]
  simp

open Classical in
open Classical in

theorem filter_ne_top_eq_of_boundaryEquiv {X Y : Scheme.{u}} (B' : List Y.IdealSheafData)
    (B : List X.IdealSheafData) (q : Y ⟶ X)
    (h : MarkedTriple.BoundaryEquiv B' (B.map (fun D => D.comap q))) :
    B'.filter (fun D => decide (D ≠ ⊤))
      = ((B.filter (fun D => decide (D ≠ ⊤))).map (fun D => D.comap q)).filter
          (fun D => decide (D ≠ ⊤)) := by
  rw [filter_ne_map_filter_ne (⊤ : X.IdealSheafData) (⊤ : Y.IdealSheafData) (fun D : X.IdealSheafData => D.comap q)
      (Scheme.IdealSheafData.comap_top q), filter_eq_nontrivialPart, filter_eq_nontrivialPart]
  exact h

theorem kollarPrincipalizationRule_pullback_etale : ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (p' : X' ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    [Smooth p'] [LocallyOfFiniteType p'] [QuasiCompact p']
    (φ : X' ⟶ X) [Etale φ], φ ≫ p = p' →
    ∀ (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) (hI' : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap φ)),
      Statement.IsPullbackOutput φ (kollarPrincipalizationRule k X' p' (I.comap φ) hI') (kollarPrincipalizationRule k X p I hI) := by
  intro k _ _ X X' p p' _ _ _ _ _ _ φ _ hφ I hI hI'
  have hseq : IsPullbackSeq φ (kollarMarkedSeq k X' p' (I.comap φ) hI').toBlowupSeq
      (kollarMarkedSeq k X p I hI).toBlowupSeq :=
    isPrincAlg_kollarPrincipalization.smooth_pullback k X p I (effectiveCartierNoComponent X I hI)
      [] (isSNCPosition_nil p) X' p' φ hφ (effectiveCartierNoComponent X' (I.comap φ) hI')
      (isSNCPosition_nil p')
  obtain ⟨r, e, h1, h2, hr, h3, h4, h5, h6⟩ := hseq
  refine ⟨r, e, hr, h1, h2, h3, h4, h5, h6, ?_⟩
  have hNX : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  have hNX' : AlgebraicGeometry.IsNoetherian X' := isNoetherian_of_locallyOfFiniteType p'
  have hB := topTransport_boundary (g := φ) (kollarMarkedSeq k X p I hI) (kollarMarkedSeq k X' p' (I.comap φ) hI')
    (pullbackComparisonOfData φ _ _ r e hr h1 h2 h3 h4 h5 h6) (MarkedTriple.BoundaryEquiv.refl _)
    (fun i hi => (kollarMarkedSeq k X p I hI).isNoetherian_obj i hi)
    (fun j hj => (kollarMarkedSeq k X' p' (I.comap φ) hI').isNoetherian_obj j hj)
  rw [pullbackComparisonOfData_topMap] at hB
  exact filter_ne_top_eq_of_boundaryEquiv _ _ _ hB

end Foliation.AllRanks.Global.PrincipalizationRule
