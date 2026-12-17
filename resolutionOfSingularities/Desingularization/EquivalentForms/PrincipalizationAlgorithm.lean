import Desingularization.Statements
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.FunctorialPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.IdealBlowupSequenceBoundary
import Desingularization.HironakaResolution.Schemes.IdealSheafData

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization

theorem isSNCPosition_of_hasSimpleNormalCrossings {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} (h : HasSimpleNormalCrossings p E) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.InStrictNormalCrossingPosition p E := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨U, hx, m, c, hc, he, a, h1, h2, h3⟩ := h.2 x
  exact ⟨U, hx, m, ⟨c, hc, he⟩, a, h1, h2, h3⟩

theorem hasSimpleNormalCrossingsWith_of_hasSNCWith {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.HasStrictNormalCrossingsWith p Z E) : HasSimpleNormalCrossingsWith p Z E := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
  exact ⟨U, hxU, m, c.map, c.comp_struct, c.isEtale, a, S, h1, h2, h3, h4⟩

noncomputable def blowupSequenceOfMarkedSeq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (M : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I E) : BlowupSequence X :=
  ⟨M.length, M.tower, M.isoZero, M.center, M.isBlowup⟩

theorem hasSimpleNormalCrossings_of_isSNCPosition {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.InStrictNormalCrossingPosition p E) :
    HasSimpleNormalCrossings p E := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨U, hx, m, c, a, h1, h2, h3⟩ := h.2 x
  exact ⟨U, hx, m, c.map, c.comp_struct, c.isEtale, a, h1, h2, h3⟩

theorem isPrincipalizingSequence_of_markedSeq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (M : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I E) (hE : Desingularization.LogResolution.CharZeroEmbeddedResolution.InStrictNormalCrossingPosition p E) (hM : M.lastIdeal = ⊤) :
    IsPrincipalizingSequence p I E (blowupSequenceOfMarkedSeq M) := by
  have : AlgebraicGeometry.IsNoetherian X := Desingularization.LogResolution.CharZeroEmbeddedResolution.isNoetherian_of_locallyOfFiniteType p
  have key : ∀ i, i ≤ M.length →
      I.comap ((blowupSequenceOfMarkedSeq M).structMap i) =
        (blowupSequenceOfMarkedSeq M).exceptionalProduct i *
          (show ((blowupSequenceOfMarkedSeq M).obj i).IdealSheafData from M.ideal i) := by
    intro i
    induction i with
    | zero =>
      intro _
      change _ = ⊤ * _
      rw [← Scheme.IdealSheafData.one_eq_top, one_mul]
      exact M.ideal_zero.symm
    | succ n ih =>
      intro hn
      have hlt : n < M.length := hn
      have hcomp : (blowupSequenceOfMarkedSeq M).structMap (n + 1) =
          (blowupSequenceOfMarkedSeq M).blowupMap n ≫ (blowupSequenceOfMarkedSeq M).structMap n :=
        ((blowupSequenceOfMarkedSeq M).structMap_down (Nat.le_succ n)).symm
      have hsucc : (M.center n).comap ((blowupSequenceOfMarkedSeq M).blowupMap n) *
          (show ((blowupSequenceOfMarkedSeq M).obj (n + 1)).IdealSheafData from M.ideal (n + 1)) =
          (show ((blowupSequenceOfMarkedSeq M).obj n).IdealSheafData from M.ideal n).comap
            ((blowupSequenceOfMarkedSeq M).blowupMap n) := M.ideal_succ n hlt
      rw [hcomp, Scheme.IdealSheafData.comap_comp, ih hlt.le, Scheme.IdealSheafData.comap_mul, ← hsucc,
        ← mul_assoc]
      rfl
  refine ⟨M.ideal, M.boundary, M.ideal_zero, M.boundary_zero, M.center_smooth,
    fun i hi => hasSimpleNormalCrossingsWith_of_hasSNCWith (M.center_snc i hi), M.ideal_vanishes,
    M.ideal_succ, M.boundary_succ, hM, ?_, fun i hi => M.smooth_structureMorphism i hi,
    fun i hi => hasSimpleNormalCrossings_of_isSNCPosition (M.inStrictNormalCrossingPosition_boundary_of_isNoetherian hE i hi)⟩
  have hfin : (show ((blowupSequenceOfMarkedSeq M).obj M.length).IdealSheafData from M.ideal M.length) = ⊤ := hM
  refine (key M.length le_rfl).trans ?_
  rw [hfin, ← Scheme.IdealSheafData.one_eq_top, mul_one]
  rfl

noncomputable def principalizationRuleCharZeroOfPrincipalizationAlgorithm (A : Desingularization.LogResolution.CharZeroEmbeddedResolution.PrincipalizationAlgorithm.{u}) : PrincipalizationRuleCharZero.{u} :=
  fun k _ _ X p _ _ _ I hI E hE =>
    blowupSequenceOfMarkedSeq (A k X p I hI E (isSNCPosition_of_hasSimpleNormalCrossings hE))

theorem functorialPrincipalizationCharZero_of_isFunctorialPrincipalization (A : Desingularization.LogResolution.CharZeroEmbeddedResolution.PrincipalizationAlgorithm.{u}) (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsFunctorialPrincipalization A) :
    FunctorialPrincipalizationCharZero.{u} := by
  refine ⟨Desingularization.principalizationRuleCharZeroOfPrincipalizationAlgorithm A, ?_, ?_, ?_⟩
  · intro k _ _ X p _ _ _ I hI E hE
    exact isPrincipalizingSequence_of_markedSeq _ (isSNCPosition_of_hasSimpleNormalCrossings hE)
      (h.lastIdeal_eq_top k X p I hI E (isSNCPosition_of_hasSimpleNormalCrossings hE))
  · intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ hφ hI' hE'
    exact h.smooth_pullback k X p I hI E (isSNCPosition_of_hasSimpleNormalCrossings hE) X' p' φ hφ hI'
      (isSNCPosition_of_hasSimpleNormalCrossings hE')
  · intro k _ _ X p _ _ _ I hI E hE K _ _ _ hI' hE'
    exact h.base_change k X p I hI E (isSNCPosition_of_hasSimpleNormalCrossings hE) K (algebraMap k K) hI'
      (isSNCPosition_of_hasSimpleNormalCrossings hE')

end Desingularization
