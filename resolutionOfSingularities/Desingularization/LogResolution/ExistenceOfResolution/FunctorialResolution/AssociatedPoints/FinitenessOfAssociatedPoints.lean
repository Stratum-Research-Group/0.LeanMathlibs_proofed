import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.StalkIdealSums
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.FinitenessOfAssociatedPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

local instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.isNoetherianRing_uLiftInt : IsNoetherianRing (ULift.{u} ℤ) :=
  isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.isLocallyNoetherian_intVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsLocallyNoetherian V.X := by
  have := V.lft
  exact LocallyOfFiniteType.isLocallyNoetherian V.s

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.associatedPointsOfSum {X : Scheme.{u}} (J1 J2 : X.IdealSheafData) (U : X.affineOpens) : Set X :=
  U.2.fromSpec '' {p : PrimeSpectrum Γ(X, U.1) |
    p.asIdeal ∈ associatedPrimes Γ(X, U.1) (Γ(X, U.1) ⧸ (J1.ideal U ⊔ J2.ideal U))}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.associatedPointsOfSum_finite {X : Scheme.{u}} [IsLocallyNoetherian X] (J1 J2 : X.IdealSheafData)
    (U : X.affineOpens) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.associatedPointsOfSum J1 J2 U).Finite := by
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  apply Set.Finite.image
  exact (associatedPrimes.finite Γ(X, U.1) (Γ(X, U.1) ⧸ (J1.ideal U ⊔ J2.ideal U))).preimage
    (fun p _ q _ h => PrimeSpectrum.ext h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.exists_finite_avoiding_set : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.ExistsFiniteSetOfNonZeroDivisors.{u} := by
  intro V Y Xv Xy P Py a ma hP hpb J1 J2
  have hPy : IsProper Py := MorphismProperty.of_isPullback (P := @IsProper) hpb hP
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.isLocallyNoetherian_intVariety Y
  have := Y.qc
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.s
  have : IsLocallyNoetherian Xy := LocallyOfFiniteType.isLocallyNoetherian Py
  have : CompactSpace Xy := QuasiCompact.compactSpace_of_compactSpace Py
  have hcov : Set.univ ⊆ ⋃ U : Xy.affineOpens, ((U : Xy.Opens) : Set Xy) := by
    intro x _
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Xy.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : Xy.affineOpens => ((U : Xy.Opens) : Set Xy)) (fun U => U.1.isOpen) hcov
  refine ⟨⋃ U ∈ t, Py '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.associatedPointsOfSum J1 J2 U, ?_, ?_⟩
  · exact t.finite_toSet.biUnion fun U _ => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.associatedPointsOfSum_finite J1 J2 U).image _
  intro f hf x r h
  obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.mem_stalkIdeal_sup_of_mul_mem J1 J2 U (Py.appTop f) ?_ x hxU r h
  intro p hp
  have hw : Py (U.2.fromSpec p) ∈ Y.X.basicOpen f :=
    hf _ (Set.mem_iUnion₂.2 ⟨U, hUt, ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩)
  rw [← Scheme.preimage_basicOpen_top]
  exact hw

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.exists_finite_set_of_nonZeroDivisors : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.ExistsFiniteSetOfNonZeroDivisors.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.exists_finite_avoiding_set

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.FinitenessOfAssociatedPoints
