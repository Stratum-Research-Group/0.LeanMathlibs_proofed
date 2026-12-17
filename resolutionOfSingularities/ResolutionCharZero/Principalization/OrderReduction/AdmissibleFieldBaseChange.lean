import Mathlib
import ResolutionCharZero.Charts.BlowupChartRules
import ResolutionCharZero.Coordinates.ChartRing
import ResolutionCharZero.Coordinates.FieldBaseChange
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Coordinates.SmoothCenterChart
import ResolutionCharZero.Derivations.DerivFieldBaseChange
import Foliation.Compat.Blowups.IdealSheafData
import ResolutionCharZero.MaximalContact.AdmissibleHypersurface
import ResolutionCharZero.MaximalContact.BalancedInvariant
import ResolutionCharZero.MaximalContact.MaxContact
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.Monomial.MonomialLocalCompare
import ResolutionCharZero.Principalization.Monomial.MonomialRelabel
import ResolutionCharZero.Principalization.OrderReduction.OrderRedFieldFunctoriality
import ResolutionCharZero.Principalization.PrincipalizationSpec
import ResolutionCharZero.Principalization.Seq.IsoInvariant
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

theorem isAdmissibleHypersurface_comap_fieldBaseChange {k K : Type u} [Field k] [Field K]
    [CharZero k] [CharZero K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (Spec.map φ))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : IsAdmissibleHypersurface k p A m H) :
    IsAdmissibleHypersurface K (pullback.snd p (Spec.map φ))
      (A.comap (pullback.fst p (Spec.map φ))) m
      (H.comap (pullback.fst p (Spec.map φ))) := by
  intro y
  obtain ⟨U, hU, hxU, hcase⟩ := h ((pullback.fst p (Spec.map φ)).base y)
  have hVaff : IsAffineOpen (pullback.fst p (Spec.map φ) ⁻¹ᵁ U) :=
    hU.preimage (pullback.fst p (Spec.map φ))
  refine ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, hVaff, hxU, ?_⟩
  rcases hcase with ⟨hdisj, hHtop⟩ | ⟨n, c, j, hH, hmc⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [coSupport_comap_fieldBaseChange p φ A m, Set.disjoint_left]
      intro a ha ha'
      exact Set.disjoint_left.mp hdisj ha ha'
    · have h1 := restrictIdeal_comap (pullback.fst p (Spec.map φ)) H U
      rw [hHtop, Scheme.IdealSheafData.comap_top] at h1
      exact h1
  · right
    refine ⟨n, c.fieldBaseChange (isPullback_specMapPullback p φ), j, ?_, ?_⟩
    · refine restrictIdeal_eq_coordIdeal_of_ideal_eq_span hVaff
        (c.fieldBaseChange (isPullback_specMapPullback p φ))
        (H.comap (pullback.fst p (Spec.map φ))) {j} ?_
      rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE H (pullback.fst p (Spec.map φ))
          ⟨U, hU⟩ ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, hVaff⟩ le_rfl,
        c.ideal_eq_span_coord hU H {j} hH, Ideal.map_span]
      simp only [Finset.coe_singleton, Set.image_singleton]
      rw [EtaleChart.fieldBaseChange_coord]
    · refine (isMaxContactCoord_iff_coord_mem K (pullback.snd p (Spec.map φ))
        (A.comap (pullback.fst p (Spec.map φ))) m hVaff
        (c.fieldBaseChange (isPullback_specMapPullback p φ)) j).mpr ?_
      rw [maxContactIdeal_comap_fieldBaseChange p φ m A,
        Scheme.IdealSheafData.comap_ideal_eq_map_appLE (maxContactIdeal k p A m)
          (pullback.fst p (Spec.map φ)) ⟨U, hU⟩
          ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, hVaff⟩ le_rfl,
        EtaleChart.fieldBaseChange_coord]
      exact Ideal.mem_map_of_mem _ ((isMaxContactCoord_iff_coord_mem k p A m hU c j).mp hmc)

namespace OrderRedFBC

private theorem isAdmissibleHypersurface_comap_specMapField (k L : Type u) [Field k] [Field L]
    [CharZero k] [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (f : k →+* L)
    [hft : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (specMapField k L f))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : IsAdmissibleHypersurface k p A m H) :
    IsAdmissibleHypersurface L (pullback.snd p (specMapField k L f))
      (A.comap (pullback.fst p (specMapField k L f))) m
      (H.comap (pullback.fst p (specMapField k L f))) := by
  revert hft
  rw [specMapField_eq k L f]
  intro hft
  exact @isAdmissibleHypersurface_comap_fieldBaseChange k L _ _ _ _ X p _ _
    (CommRingCat.ofHom f) hft A m H h

private theorem isSNCPosition_comap_specMapField (k L : Type u) [Field k] [Field L]
    {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : k →+* L)
    (H : X.IdealSheafData) (hsnc : IsSNCPosition p [H]) :
    IsSNCPosition (pullback.snd p (specMapField k L f))
      [H.comap (pullback.fst p (specMapField k L f))] := by
  rw [specMapField_eq k L f]
  exact isSNCPosition_comap_specMapPullback p (CommRingCat.ofHom f) [H] hsnc

theorem baseChangeAdmissible : BaseChangeAdmissible.{u} := by
  intro S L instL instCZ f hV hV' H hadm hsnc
  refine ⟨?_, ?_⟩
  · rw [S.baseChange_structMap L f, S.baseChange_ideal L f, S.baseChange_mult L f]
    intro hlft
    exact @isAdmissibleHypersurface_comap_specMapField S.base L S.instField instL hV.charZero
      instCZ S.scheme S.structMap hV.smooth hV.locallyOfFiniteType f hlft S.ideal S.mult H
      (@hadm hV.locallyOfFiniteType)
  · rw [S.baseChange_structMap L f]
    exact @isSNCPosition_comap_specMapField S.base L S.instField instL S.scheme S.structMap
      hV.smooth f H hsnc

end OrderRedFBC

end Hironaka

end
