import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SequenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.HironakaTheorem
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ReducedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.HironakaTheoremSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

section

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.hironaka : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ResolutionCentersNowhereDense.{u} := by
  intro R hR k _ _ X f _ _ _
  obtain ⟨-, -, -, -, hcen, -⟩ := hR k X f
  set s := R k X f with hs
  have key : ∀ i ≤ s.length, IsReduced (s.schemeAt i) ∧
      Dense ((s.projectionToBase i).base ⁻¹' (f.smoothLocus : Set X)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : IsIso (s.projectionToBase 0) := by
        have he : (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0).op = 𝟙 (Opposite.op 0) := rfl
        have hid : s.transitionMap (Nat.zero_le 0) = 𝟙 (s.schemeAt 0) := by
          unfold _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.transitionMap
          rw [he]
          exact s.tower.map_id (Opposite.op 0)
        unfold _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.projectionToBase
        rw [hid, Category.id_comp]
        infer_instance
      refine ⟨isReduced_of_isOpenImmersion (s.projectionToBase 0), ?_⟩
      exact (f.dense_smoothLocus_of_perfectField).preimage (s.projectionToBase 0).isOpenEmbedding.isOpenMap
    | succ i ih =>
      intro hi
      have hi' : i < s.length := hi
      obtain ⟨hred, hD⟩ := ih hi'.le
      have hbl : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.tower.map (homOfLE (Nat.le_succ i)).op) (s.center i) :=
        s.isBlowup i hi'
      refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowupReducedAndDense _ _ _ _ hbl hred).1, ?_⟩
      have hsd : s.transitionMap (Nat.le_succ i) ≫ s.projectionToBase i = s.projectionToBase (i + 1) :=
        s.transitionMap_comp_projectionToBase (Nat.le_succ i)
      rw [← hsd]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.DensePreimageBlowup.dense_preimage_of_isBlowupAlongIdealSheaf _ _ hbl hred _ hD
  intro i hi
  obtain ⟨-, hD⟩ := key i hi.le
  have hsub : ((s.center i).support : Set (s.schemeAt i)) ⊆ ((s.projectionToBase i).base ⁻¹' (f.smoothLocus : Set X))ᶜ := by
    intro x hxs hx
    exact hcen i hi x hxs hx
  refine IsNowhereDense.mono hsub ?_
  have hopen : IsOpen ((s.projectionToBase i).base ⁻¹' (f.smoothLocus : Set X)) :=
    f.smoothLocus.isOpen.preimage (s.projectionToBase i).base.hom.continuous
  rw [hopen.isClosed_compl.isNowhereDense_iff, interior_compl, hD.closure_eq, Set.compl_univ]

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.HironakaTheoremSupplement
