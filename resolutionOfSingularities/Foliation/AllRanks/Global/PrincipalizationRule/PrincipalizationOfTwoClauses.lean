import Foliation.AllRanks.Global.PrincipalizationRule.PrincipalizationClauses
import Foliation.AllRanks.Global.PrincipalizationRule.CentersNonempty
import ResolutionCharZero.Coordinates.SmoothRegular

open AlgebraicGeometry CategoryTheory Hironaka

universe u

namespace Foliation.AllRanks.Global.PrincipalizationRule

theorem isNoetherian_of_locallyOfFiniteType_quasiCompact {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_locallyOfFiniteType p

section

variable (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
  [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p] (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I)

theorem kollarMarkedSeq_isLocallyNoetherian_obj :
    ∀ i, i ≤ (kollarMarkedSeq k X p I hI).toBlowupSeq.length → IsLocallyNoetherian ((kollarMarkedSeq k X p I hI).toBlowupSeq.obj i) := by
  intro i hi
  have := isNoetherian_of_locallyOfFiniteType_quasiCompact p
  have := isNoetherian_blowupSeq_obj (kollarMarkedSeq k X p I hI).toBlowupSeq i hi
  infer_instance

theorem kollarMarkedSeq_finalIdeal : (kollarMarkedSeq k X p I hI).finalIdeal = ⊤ :=
  isPrincAlg_kollarPrincipalization.final_eq_top k X p I _ [] _

theorem kollarPrincipalizationRule_preimage_vanishingLocus :
    (kollarPrincipalizationRule k X p I hI).seq.topMap.base ⁻¹' (I.support : Set X) =
      ⋃ D ∈ (kollarPrincipalizationRule k X p I hI).divisors, (D.support : Set (kollarPrincipalizationRule k X p I hI).seq.top) := by
  classical
  change (kollarMarkedSeq k X p I hI).toBlowupSeq.topMap.base ⁻¹' (I.support : Set X) =
      ⋃ D ∈ (kollarMarkedSeq k X p I hI).finalBoundary.filter (fun D => decide (D ≠ ⊤)), (D.support : Set _)
  rw [iUnion_filter_ne_top]
  exact preimage_vanishingLocus_top_eq_iUnion_finalBoundary (kollarMarkedSeq k X p I hI) (kollarMarkedSeq_isLocallyNoetherian_obj k X p I hI) (kollarMarkedSeq_finalIdeal k X p I hI)

theorem kollarPrincipalizationRule_snc : IsSNCPosition ((kollarPrincipalizationRule k X p I hI).seq.topMap ≫ p) (kollarPrincipalizationRule k X p I hI).divisors := by
  have := isNoetherian_of_locallyOfFiniteType_quasiCompact p
  have h := MarkedSeq.isSNCPosition_boundary_of_isNoetherian (kollarMarkedSeq k X p I hI) (isSNCPosition_nil p) _ le_rfl
  exact isSNCPosition_of_sublist h (List.filter_sublist)

theorem kollarPrincipalizationRule_dense :
    Dense ((kollarPrincipalizationRule k X p I hI).seq.topMap.base ⁻¹' (I.support.compl : Set X)) := by
  have h : (kollarPrincipalizationRule k X p I hI).seq.topMap.base ⁻¹' (I.support.compl : Set X) =
      (⋃ D ∈ (kollarPrincipalizationRule k X p I hI).divisors, (D.support : Set (kollarPrincipalizationRule k X p I hI).seq.top))ᶜ := by
    rw [← kollarPrincipalizationRule_preimage_vanishingLocus]; rfl
  rw [h]
  exact dense_compl_iUnion_vanishingLocus_of_isEffectiveCartier _ (fun D hD => ((kollarPrincipalizationRule_snc k X p I hI).1 D hD).1)

theorem kollarPrincipalizationRule_smooth : Smooth ((kollarPrincipalizationRule k X p I hI).seq.topMap ≫ p) :=
  (kollarMarkedSeq k X p I hI).smooth_structMapOver _ le_rfl

theorem kollarPrincipalizationRule_isPrincipalization_of_parts (hinv : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap (kollarPrincipalizationRule k X p I hI).seq.topMap))
    (haff : Statement.FiniteSubsetsInAffines (kollarPrincipalizationRule k X p I hI).seq) : (kollarPrincipalizationRule k X p I hI).IsPrincipalization I := by
  have := isNoetherian_of_locallyOfFiniteType_quasiCompact p
  have hco := markedSeq_centersOver (kollarMarkedSeq k X p I hI) (kollarMarkedSeq_isLocallyNoetherian_obj k X p I hI)
  refine
    { center_support_nonempty := kollarMarkedSeq_centers_nonempty k X p I hI
      divisor_ne_top := ?_
      centersOver := hco
      smooth := kollarPrincipalizationRule_smooth k X p I hI
      proper := isProper_blowupSeq_structMap (kollarMarkedSeq k X p I hI).toBlowupSeq _ le_rfl
      isIso_restrict_compl_support := isIso_restrict_topMap_of_centersOver (kollarMarkedSeq k X p I hI).toBlowupSeq _ _
        disjoint_compl_left hco
      dense_preimage_compl_support := kollarPrincipalizationRule_dense k X p I hI
      isEffectiveCartier := hinv
      snc := kollarPrincipalizationRule_snc k X p I hI
      finiteSubsetsInAffines := haff
      preimage_support_eq_iUnion := kollarPrincipalizationRule_preimage_vanishingLocus k X p I hI }
  classical
  intro D hD
  change D ∈ (kollarMarkedSeq k X p I hI).finalBoundary.filter (fun D => decide (D ≠ ⊤)) at hD
  exact of_decide_eq_true (List.mem_filter.mp hD).2

theorem kollarPrincipalizationRule_isReduced_top : AlgebraicGeometry.IsReduced (kollarPrincipalizationRule k X p I hI).seq.top := by
  have := kollarPrincipalizationRule_smooth k X p I hI
  exact isReduced_of_smooth ((kollarPrincipalizationRule k X p I hI).seq.topMap ≫ p)

end

end Foliation.AllRanks.Global.PrincipalizationRule
