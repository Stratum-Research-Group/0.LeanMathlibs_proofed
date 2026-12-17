import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.PurityAndTransverseElements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.AffineFromSpec
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec {V : Scheme.{u}} (W : V.affineOpens) : Spec Γ(V, W.1) ⟶ V :=
  (show IsAffineOpen (W : V.Opens) from W.2).fromSpec

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_range {V : Scheme.{u}} (W : V.affineOpens) : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base = ((W : V.Opens) : Set V) :=
  (show IsAffineOpen (W : V.Opens) from W.2).range_fromSpec

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem {V : Scheme.{u}} (W : V.affineOpens) (a : PrimeSpectrum Γ(V, W.1)) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a ∈ W.1 := by
  have h : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a ∈ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base := ⟨a, rfl⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_range] at h
  exact h

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.exists_affineFromSpec_eq {V : Scheme.{u}} (W : V.affineOpens) {z : V} (hz : z ∈ W.1) : ∃ a, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a = z := by
  have h : z ∈ ((W : V.Opens) : Set V) := hz
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_range] at h
  exact h

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem_basicOpen_iff {V : Scheme.{u}} (W : V.affineOpens) (a : PrimeSpectrum Γ(V, W.1)) (f : Γ(V, W.1)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a ∈ V.basicOpen f ↔ f ∉ a.asIdeal := by
  have hy := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem W a
  let _ : Algebra Γ(V, W.1) (V.presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a)) := (V.presheaf.germ W.1 _ hy).hom.toAlgebra
  have hloc : IsLocalization.AtPrime (V.presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a)) a.asIdeal :=
    (show IsAffineOpen (W : V.Opens) from W.2).isLocalization_stalk' a hy
  rw [Scheme.mem_basicOpen _ _ _ hy]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (V.presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a)) a.asIdeal f

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem_support_iff {V : Scheme.{u}} (I : V.IdealSheafData) (W : V.affineOpens)
    (a : PrimeSpectrum Γ(V, W.1)) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a ∈ I.support ↔ I.ideal W ≤ a.asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem W a), V.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    by_contra hn
    exact h f hf ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem_basicOpen_iff W a f).2 hn)
  · intro h f hf hb
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem_basicOpen_iff W a f).1 hb (h hf)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_specializes_iff {V : Scheme.{u}} (W : V.affineOpens) (a b : PrimeSpectrum Γ(V, W.1)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base b ⤳ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a ↔ b.asIdeal ≤ a.asIdeal := by
  have h := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).isOpenEmbedding.isInducing.specializes_iff (x := b) (y := a)
  refine h.trans ?_
  exact (PrimeSpectrum.le_iff_specializes b a).symm.trans Iff.rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.ringKrullDim_stalk_affineFromSpec {V : Scheme.{u}} (W : V.affineOpens) (a : PrimeSpectrum Γ(V, W.1)) :
    ringKrullDim (V.presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a)) = a.asIdeal.height := by
  have hy := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem W a
  let _ : Algebra Γ(V, W.1) (V.presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a)) := (V.presheaf.germ W.1 _ hy).hom.toAlgebra
  have hloc : IsLocalization.AtPrime (V.presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a)) a.asIdeal :=
    (show IsAffineOpen (W : V.Opens) from W.2).isLocalization_stalk' a hy
  exact IsLocalization.AtPrime.ringKrullDim_eq_height a.asIdeal _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.ringKrullDim_stalk_openImmersion {X Y : Scheme.{u}} (h : X ⟶ Y) [IsOpenImmersion h] (x : X) :
    ringKrullDim (Y.presheaf.stalk (h.base x)) = ringKrullDim (X.presheaf.stalk x) :=
  ringKrullDim_eq_of_ringEquiv (asIso (h.stalkMap x)).commRingCatIsoToRingEquiv

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.AffineFromSpec
