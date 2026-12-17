import Foliation.AllRanks.Global.Assembly.SchemeSectionBridge
import Foliation.AllRanks.Global.Assembly.ReductionHypothesisFree
import Foliation.AllRanks.Global.Assembly.RegularFreeStronglyGoodLocusOpen

noncomputable section

universe u

namespace Foliation.AllRanks.Global.Assembly

open AlgebraicGeometry CategoryTheory Statement RationalCharts Local.GoodLocus

def GoodLocusOfChartOpen : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k] (F : Submodule K (Derivation k K K))
    (_hinv : ∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) (S : Subalgebra k K) (_hS : S.FG)
    (_hfrac : ∀ z : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b) (P : Ideal S) [_hP : P.IsPrime]
    (_hreg : IsRegularLocalRing (localizationAt S P)) (_hgg : IsFreeStronglyGoodAtSubring F (localizationAt S P)),
    ∃ g : S, g ∉ P ∧ ∀ (Q : Ideal S) [Q.IsPrime], g ∉ Q → IsRegularLocalRing (localizationAt S Q) ∧ IsFreeStronglyGoodAtSubring F (localizationAt S Q)

theorem badLocus_isClosed_of_goodLocusOfChartOpen (hGO : GoodLocusOfChartOpen.{u}) : BadLocusIsClosed.{u} := by
  intro k _ _ _ X f _ _ F hinv
  letI := functionFieldAlgebra f
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hx' : IsGoodPoint f F x := not_not.mp hx
  obtain ⟨U, hU, hxU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ (⊤ : X.Opens) from trivial)
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hUa : IsAffineOpen U := hU
  have hreg : IsRegularLocalRing (localizationAt (sectionSubalgebra f U) (vanishingPrimeOfPoint f U x hxU)) := by
    rw [← stalkSubalgebra_eq_subalgebraLocalization_vanishingPrime f U hUa x hxU]
    exact (isRegularLocalRing_stalk_iff_stalkSubalgebra f x).mp hx'.1
  have hgg : IsFreeStronglyGoodAtSubring F (localizationAt (sectionSubalgebra f U) (vanishingPrimeOfPoint f U x hxU)) := by
    rw [← stalkSubalgebra_eq_subalgebraLocalization_vanishingPrime f U hUa x hxU]
    exact (isFreeStronglyGoodStalk_iff_isFreeStronglyGoodAtSubring_stalkSubalgebra f F x).mp hx'.2
  obtain ⟨g, hgP, hgood⟩ := hGO F hinv (sectionSubalgebra f U) (sectionSubalgebra_fg f U hUa)
    (sectionSubalgebra_exists_div f U hUa) (vanishingPrimeOfPoint f U x hxU) hreg hgg
  obtain ⟨s, rfl⟩ := sectionToSubalgebra_surjective f U g
  refine ⟨(X.basicOpen s : Set X), ?_, (X.basicOpen s).isOpen, ?_⟩
  · intro y hy
    have hyU : y ∈ U := X.basicOpen_le s hy
    have hyQ : sectionToSubalgebra f U s ∉ vanishingPrimeOfPoint f U y hyU := by
      rw [sectionToSubalgebra_mem_vanishingPrimeOfPoint_iff, not_not]
      exact hy
    obtain ⟨hr, hg⟩ := hgood (vanishingPrimeOfPoint f U y hyU) hyQ
    rw [← stalkSubalgebra_eq_subalgebraLocalization_vanishingPrime f U hUa y hyU] at hr hg
    show ¬ ¬ IsGoodPoint f F y
    exact not_not.mpr ⟨(isRegularLocalRing_stalk_iff_stalkSubalgebra f y).mpr hr, (isFreeStronglyGoodStalk_iff_isFreeStronglyGoodAtSubring_stalkSubalgebra f F y).mpr hg⟩
  · have := hgP
    rw [sectionToSubalgebra_mem_vanishingPrimeOfPoint_iff, not_not] at this
    exact this

theorem badLocus_isClosed : BadLocusIsClosed.{u} :=
  badLocus_isClosed_of_goodLocusOfChartOpen (fun F hinv S hS hfrac P _ hreg hgg => Foliation.AllRanks.Global.Assembly.exists_basicOpen_isRegularLocalRing_isFreeStronglyGoodAtSubring F hinv S hS hfrac P hreg hgg)

end Foliation.AllRanks.Global.Assembly

end
