import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.SequenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalSequences
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.StalkBaseChange.FlatStalkIsomorphisms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.NonRegularLocusInClosedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.nonRegularLocus_subset_closedFiber : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.NonRegularLocusInClosedFiber.{u} := by
  intro j R V ξ hg _ z hz
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.StalkBaseChange.isIso_stalkMap_pullback_fst_fromSpecStalk _ _ ((R.T V).p j) ξ z
  have hx : pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ) z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus ((R.T V).Y j) :=
    fun h => hz ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isRegularLocalRing_stalk_iff_of_isIso (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) z).mp h)
  have hc : (R.T V).p j (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ) z) =
      V.X.fromSpecStalk ξ (R.localSchemeToSpecStalk V ξ z) := by
    have h := congrArg (fun f => f.base z)
      (pullback.condition (f := (R.T V).p j) (g := V.X.fromSpecStalk ξ))
    simp only [Scheme.Hom.comp_base] at h
    exact h
  have hsp : (R.T V).p j (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ) z) ⤳ ξ := by
    rw [hc]
    have hr : V.X.fromSpecStalk ξ (R.localSchemeToSpecStalk V ξ z) ∈ Set.range (V.X.fromSpecStalk ξ) :=
      ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hr
    exact hr
  have heq := hg.2 _ ⟨_, hx, rfl⟩ hsp
  show R.localSchemeToSpecStalk V ξ z = IsLocalRing.closedPoint (V.X.presheaf.stalk ξ)
  apply (V.X.fromSpecStalk ξ).isEmbedding.injective
  rw [← hc, heq, Scheme.fromSpecStalk_closedPoint]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.NonRegularLocusInClosedFibre
