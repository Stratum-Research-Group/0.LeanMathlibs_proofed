import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BlowupFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isBlowupModel_normalizedBlowup (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) : F.IsBlowupModel (normalizedBlowup F.X F.π) :=
  hM.isModel_blowup (hM.self F).1 (hM.self F).2

theorem normalizedBlowup_isNormalVariety_and_isModification (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) :
    IsNormalVariety (normalizedBlowup F.X F.π) ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup F.X F.π) ∧ IsModification (normalizedBlowup F.X F.π) F.X ∧
    F.IsAdmissibleIdeal (normalizedBlowup F.X F.π) (pullback F.X F.π) ∧ F.tube (normalizedBlowup F.X F.π) = F.tube F.X ∧
    ∀ R, (R ∈ normalizedBlowup F.X F.π ∧ (1 : K) ∈ pullback F.X F.π R) ↔ (R ∈ F.X ∧ (1 : K) ∈ F.π R) :=
  hM.var (isBlowupModel_normalizedBlowup hM F)

noncomputable def normalizedBlowupBoundaryFrame (hI : IdealSheafProperties k) (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) : EquivariantBoundaryVariety k K 0 where
  X := normalizedBlowup F.X F.π
  G := F.G
  π := pullback F.X F.π
  var := (normalizedBlowup_isNormalVariety_and_isModification hM F).1
  inv := (normalizedBlowup_isNormalVariety_and_isModification hM F).2.1
  idl := (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.2.1.1
  πinv := (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.2.1.2.1
  reg := by
    intro R hR h1
    obtain ⟨hRX, h1'⟩ := ((normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.2.2.2 R).1 ⟨hR, h1⟩
    have e := hI.pull_self F.var F.idl hRX
    have g := F.reg R hRX h1'
    unfold IsLogRegular at *
    rw [e]; exact g
  p := F.p
  p_prime := F.p_prime
  p_nonunit := F.p_nonunit
  pπ := by
    intro R hR
    obtain ⟨R0, hR0, hd⟩ := (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.1.1 R hR
    exact Submodule.subset_span ⟨R0, hR0, hd, F.pπ R0 hR0⟩
  πdeg0 := by
    intro R hR
    obtain ⟨A, hA, hAinv, hRA, hAX⟩ := (normalizedBlowup_isNormalVariety_and_isModification hM F).2.1 R hR
    obtain ⟨S, -, hgen, hhom, -, -⟩ :=
      hI.inv_fin (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.2.1.1 (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.2.1.2.1 hA hAinv hAX
    refine ⟨A, hA, hAinv, hRA, hAX, S, hgen.1, fun f hf => ?_, hgen.2⟩
    obtain ⟨l, hl⟩ := hhom f hf
    rwa [Subsingleton.elim l 0] at hl

section
variable (hI : IdealSheafProperties k) (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0)

@[simp] theorem normalizedBlowupBoundaryFrame_space : (normalizedBlowupBoundaryFrame hI hM F).X = normalizedBlowup F.X F.π := rfl
@[simp] theorem normalizedBlowupBoundaryFrame_boundaryIdeal : (normalizedBlowupBoundaryFrame hI hM F).π = pullback F.X F.π := rfl
@[simp] theorem normalizedBlowupBoundaryFrame_grading : (normalizedBlowupBoundaryFrame hI hM F).G = F.G := rfl

theorem tube_normalizedBlowupBoundaryFrame (A : PointSpace k K) : (normalizedBlowupBoundaryFrame hI hM F).tube A = F.tube A := by
  ext w
  show (w.R ∈ normalizedBlowup F.X F.π ∧ (1 : K) ∈ pullback F.X F.π w.R ∧ _) ↔ (w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ _)
  rw [← and_assoc, ← and_assoc, (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.2.2.2 w.R]

end

theorem pullback_pullback_boundaryIdeal (hI : IdealSheafProperties k) (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) {R : Subalgebra k K} (hR : R ∈ normalizedBlowup F.X F.π) :
    pullback (normalizedBlowup F.X F.π) (pullback F.X F.π) R = pullback F.X F.π R :=
  hI.pull_self (normalizedBlowup_isNormalVariety_and_isModification hM F).1 (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.2.1.1 hR

theorem isAdmissibleIdeal_blowupFrame_iff (hI : IdealSheafProperties k) (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) (J : IdealSheaf k K) :
    (normalizedBlowupBoundaryFrame hI hM F).IsAdmissibleIdeal (normalizedBlowup F.X F.π) J ↔ F.IsAdmissibleIdeal (normalizedBlowup F.X F.π) J := by
  show (IsCoherentIdeal _ J ∧ F.G.IsHomogeneousIdeal _ J ∧ IsCosupportedIn _ J (pullback (normalizedBlowup F.X F.π) (pullback F.X F.π))) ↔
    (IsCoherentIdeal _ J ∧ F.G.IsHomogeneousIdeal _ J ∧ IsCosupportedIn _ J (pullback F.X F.π))
  have : IsCosupportedIn (normalizedBlowup F.X F.π) J (pullback (normalizedBlowup F.X F.π) (pullback F.X F.π)) ↔
      IsCosupportedIn (normalizedBlowup F.X F.π) J (pullback F.X F.π) := by
    unfold IsCosupportedIn
    refine forall₂_congr fun R hR => ?_
    rw [pullback_pullback_boundaryIdeal hI hM F hR]
  rw [this]

theorem normSphere_blowupFrame_subset (hI : IdealSheafProperties k) (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) (hP : ValuativePointProperties k) {w : LocalSeminorm k K} (hw : w ∈ (normalizedBlowupBoundaryFrame hI hM F).normSphere) : w ∈ F.normSphere := by
  obtain ⟨ht, hn⟩ := hw
  have ht' : w ∈ F.tube F.X := by
    rw [← (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.2.2.1, ← tube_normalizedBlowupBoundaryFrame hI hM F]; exact ht
  refine ⟨ht', ?_⟩
  obtain ⟨-, -, R, hR, hc⟩ := ht
  rw [← hn]
  exact (hP.norm_pull F.var (normalizedBlowup_isNormalVariety_and_isModification hM F).1 (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.1.1 F.idl ⟨R, hR, hc⟩).symm

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BlowupFrames
