import Mathlib
import ResolutionCharZero.Blowup.NoetherianBlowup
import ResolutionCharZero.Blowup.Sequence
import ResolutionCharZero.Charts.BlowupSmoothness
import ResolutionCharZero.Charts.SNCBlowup
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Coordinates.SNCEmpty
import ResolutionCharZero.Descent.AffineRule
import ResolutionCharZero.Principalization.PrincipalizationSpec
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Resolution.AffineCase
import ResolutionCharZero.Resolution.Extract
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

private theorem centersSNC_of_setup {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) :
    S.CentersSNC := by
  intro i hi
  exact S.princSeq.center_snc i hi

private theorem levelsSmooth_of_setup {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) :
    ∀ i, i ≤ S.len → AlgebraicGeometry.Smooth (S.levelStruct i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth S.ambientStruct := S.ambient_smooth
      rw [ExtractSetup.levelStruct_def, BlowupSeq.structMap_zero]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < S.len := hn
      have hsm0 : AlgebraicGeometry.Smooth (S.ambientSeq.structMap n ≫ S.ambientStruct) :=
        ih (Nat.le_of_lt hlt)
      have hZE : HasSNCWith (S.ambientSeq.structMap n ≫ S.ambientStruct) (S.ambientSeq.center n)
          (S.princSeq.boundary n) := S.princSeq.center_snc n hlt
      have hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf (S.ambientSeq.blowupMap n) (S.ambientSeq.center n) :=
        S.ambientSeq.isBlowup_blowupMap n hlt
      have hres := smooth_comp_of_isBlowup hZE hb
      rw [ExtractSetup.levelStruct_def, BlowupSeq.structMap_succ, Category.assoc]
      exact hres

private theorem boundarySNC_of_setup {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) :
    S.BoundarySNC := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth (S.levelStruct 0) :=
        levelsSmooth_of_setup S 0 (Nat.zero_le _)
      have h0 : S.boundary 0 = ([] : List (S.level 0).IdealSheafData) := by
        rw [ExtractSetup.boundary_def, MarkedSeq.boundary_zero]
        rfl
      rw [h0]
      exact isSNCPosition_nil (S.levelStruct 0)
  | succ n ih =>
      intro hn
      have hlt : n < S.len := hn
      have : AlgebraicGeometry.IsNoetherian (S.level (n + 1)) :=
        isNoetherian_extractLevel S (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(S.level (n + 1)) := inferInstance
      have hE : IsSNCPosition (S.ambientSeq.structMap n ≫ S.ambientStruct)
          (S.princSeq.boundary n) := ih (Nat.le_of_lt hlt)
      have hZE : HasSNCWith (S.ambientSeq.structMap n ≫ S.ambientStruct) (S.ambientSeq.center n)
          (S.princSeq.boundary n) := S.princSeq.center_snc n hlt
      have hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf (S.ambientSeq.blowupMap n) (S.ambientSeq.center n) :=
        S.ambientSeq.isBlowup_blowupMap n hlt
      have hres := isSNCPosition_strictTransform_boundary
        (S.ambientSeq.structMap n ≫ S.ambientStruct) (S.ambientSeq.blowupMap n)
        (S.ambientSeq.center n) (S.princSeq.boundary n) hb hE hZE
      rw [ExtractSetup.levelStruct_def, BlowupSeq.structMap_succ, Category.assoc,
        ExtractSetup.boundary_def, S.princSeq.boundary_succ n hlt]
      exact hres

theorem affineCentersSNC (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) :
    AffineCentersSNC A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _
  exact centersSNC_of_setup (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY)

theorem affineLevelsSmooth (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) :
    AffineLevelsSmooth A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _
  exact levelsSmooth_of_setup (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY)

theorem affineBoundarySNC (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) :
    AffineBoundarySNC A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _
  exact boundarySNC_of_setup (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY)

end Hironaka

end
