import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.StalkUnits
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.exists_specializes_isUnit_iff_notMem (X : Scheme.{u}) (x : X) (q : Ideal (X.presheaf.stalk x)) [hq : q.IsPrime] :
    ∃ (x' : X) (h : x' ⤳ x), ∀ a : X.presheaf.stalk x,
      IsUnit (X.presheaf.stalkSpecializes h a) ↔ a ∉ q := by
  let y : Spec (X.presheaf.stalk x) := ⟨q, hq⟩
  have hmem : X.fromSpecStalk x y ∈ Set.range (X.fromSpecStalk x) := ⟨y, rfl⟩
  rw [Scheme.range_fromSpecStalk] at hmem
  refine ⟨X.fromSpecStalk x y, hmem, fun a => ?_⟩
  have e1 := Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := X) hmem
  have e2 := Scheme.fromSpecStalk_closedPoint (X := X) (x := X.fromSpecStalk x y)
  rw [← e1] at e2
  have e3 := (X.fromSpecStalk x).isEmbedding.injective e2
  have e4 : q = Ideal.comap (X.presheaf.stalkSpecializes hmem).hom (maximalIdeal _) := by
    have h := congrArg PrimeSpectrum.asIdeal e3
    exact h.symm
  rw [e4, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.natCast_not_isUnit_stalk_of_mem_support (X : Scheme.{u}) (I : X.IdealSheafData) (n : ℕ)
    (hn : ∀ U : X.affineOpens, ((n : ℕ) : Γ(X, U)) ∈ I.ideal U) (x : X) (hx : x ∈ (I.support : Set X)) :
    ¬ IsUnit ((n : ℕ) : X.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := ⟨U, hU⟩) hxU).1 hx
  rw [Scheme.mem_zeroLocus_iff] at h1
  have h2 := h1 _ (hn ⟨U, hU⟩)
  rw [Scheme.mem_basicOpen _ _ _ hxU] at h2
  simpa using h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.StalkUnits
