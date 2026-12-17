import Foliation.AllRanks.Global.Assembly.ResolutionGoodAtClosedPointsStatement
import Foliation.AllRanks.Global.Assembly.RegularFreeStronglyGoodLocusOpen
import ResolutionCharZero.Coordinates.SmoothRegular

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts Foliation.AllRanks.Global.Assembly

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem regular_good_of_specializes {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (hinv : letI := functionFieldAlgebra f; ∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) {x y : X} (h : x ⤳ y)
    (hreg : IsRegularLocalRing (X.presheaf.stalk y)) (hgg : IsFreeStronglyGoodStalk f F y) :
    IsRegularLocalRing (X.presheaf.stalk x) ∧ IsFreeStronglyGoodStalk f F x := by
  letI := functionFieldAlgebra f
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hyU' : y ∈ U := hyU
  have hxU : x ∈ U := h.mem_open U.isOpen hyU'
  haveI : Nonempty U := ⟨⟨y, hyU'⟩⟩
  have hreg' : IsRegularLocalRing (localizationAt (sectionSubalgebra f U) (vanishingPrimeOfPoint f U y hyU')) := by
    rw [← stalkSubalgebra_eq_subalgebraLocalization_vanishingPrime f U hU y hyU']
    exact (isRegularLocalRing_stalk_iff_stalkSubalgebra f y).1 hreg
  have hgg' : IsFreeStronglyGoodAtSubring F (localizationAt (sectionSubalgebra f U) (vanishingPrimeOfPoint f U y hyU')) := by
    rw [← stalkSubalgebra_eq_subalgebraLocalization_vanishingPrime f U hU y hyU']
    exact (isFreeStronglyGoodStalk_iff_isFreeStronglyGoodAtSubring_stalkSubalgebra f F y).1 hgg
  obtain ⟨g, hgP, hgood⟩ := Foliation.AllRanks.Global.Assembly.exists_basicOpen_isRegularLocalRing_isFreeStronglyGoodAtSubring F hinv (sectionSubalgebra f U) (sectionSubalgebra_fg f U hU)
    (sectionSubalgebra_exists_div f U hU) (vanishingPrimeOfPoint f U y hyU') hreg' hgg'
  obtain ⟨s, rfl⟩ := sectionToSubalgebra_surjective f U g
  have hy : y ∈ X.basicOpen s := by
    by_contra hc
    exact hgP ((sectionToSubalgebra_mem_vanishingPrimeOfPoint_iff f U y hyU' s).2 hc)
  have hx : x ∈ X.basicOpen s := h.mem_open (X.basicOpen s).isOpen hy
  have hxQ : sectionToSubalgebra f U s ∉ vanishingPrimeOfPoint f U x hxU := fun hc =>
    ((sectionToSubalgebra_mem_vanishingPrimeOfPoint_iff f U x hxU s).1 hc) hx
  obtain ⟨h1, h2⟩ := hgood (vanishingPrimeOfPoint f U x hxU) hxQ
  rw [← stalkSubalgebra_eq_subalgebraLocalization_vanishingPrime f U hU x hxU] at h1 h2
  exact ⟨(isRegularLocalRing_stalk_iff_stalkSubalgebra f x).2 h1, (isFreeStronglyGoodStalk_iff_isFreeStronglyGoodAtSubring_stalkSubalgebra f F x).2 h2⟩

theorem exists_isClosed_specializes_not_mem {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {Z : Set X} (hZ : IsClosed Z) {x : X} (hx : x ∉ Z) : ∃ y : X, IsClosed ({y} : Set X) ∧ y ∉ Z ∧ x ⤳ y := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hlc : IsLocallyClosed (closure ({x} : Set X) ∩ Zᶜ) :=
    ⟨Zᶜ, closure {x}, hZ.isOpen_compl, isClosed_closure, Set.inter_comm _ _⟩
  have hne : (closure ({x} : Set X) ∩ Zᶜ).Nonempty := ⟨x, subset_closure rfl, hx⟩
  obtain ⟨y, ⟨hyc, hyZ⟩, hycl⟩ := nonempty_inter_closedPoints hne hlc
  exact ⟨y, mem_closedPoints_iff.1 hycl, hyZ, specializes_iff_mem_closure.2 hyc⟩

theorem goodAtClosedPointsImpliesGoodOffZ : GoodAtClosedPointsImpliesGoodOffZ.{u} := by
  intro k _ _ _ X f _ _ _ F hinv Z hZ hcl x hx
  obtain ⟨y, hy, hyZ, hxy⟩ := exists_isClosed_specializes_not_mem f hZ hx
  exact (regular_good_of_specializes f F hinv hxy (Hironaka.isRegularLocalRing_stalk_of_smooth f y) (hcl y hy hyZ)).2

theorem foliationReductionAnyRankGoodAtClosedPoints_of_foliationReductionAnyRank (hT : FoliationReductionAnyRank.{u}) : FoliationReductionAnyRankGoodAtClosedPoints.{u} := by
  intro k _ _ _ X f _ _ _ F hinv Z hZ hne hcl
  exact hT k X f F hinv Z hZ hne (goodAtClosedPointsImpliesGoodOffZ k X f F hinv Z hZ hcl)

theorem foliationReductionAnyRank_of_foliationReductionAnyRankGoodAtClosedPoints (hT : FoliationReductionAnyRankGoodAtClosedPoints.{u}) : FoliationReductionAnyRank.{u} := by
  intro k _ _ _ X f _ _ _ F hinv Z hZ hne hall
  exact hT k X f F hinv Z hZ hne (fun x _ hx => hall x hx)

end Foliation.AllRanks.Global.Assembly
