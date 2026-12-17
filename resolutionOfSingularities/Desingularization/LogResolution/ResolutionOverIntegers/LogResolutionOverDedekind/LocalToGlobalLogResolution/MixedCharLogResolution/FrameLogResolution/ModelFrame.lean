import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupFrameLogPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelFrame
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

noncomputable def modelFrame (hI : IdealSheafProperties k) (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) (W : PointSpace k K) (hW : F.IsBlowupModel W) :
    EquivariantBoundaryVariety k K 0 where
  X := W
  G := F.G
  π := pullback F.X F.π
  var := (hM.var hW).1
  inv := (hM.var hW).2.1
  idl := (hM.var hW).2.2.2.1.1
  πinv := (hM.var hW).2.2.2.1.2.1
  reg := by
    intro R hR h1
    obtain ⟨hRX, h1'⟩ := ((hM.var hW).2.2.2.2.2 R).1 ⟨hR, h1⟩
    have e := hI.pull_self F.var F.idl hRX
    have g := F.reg R hRX h1'
    show Nonempty (LogCoordinates R (pullback F.X F.π R))
    rw [e]; exact g
  p := F.p
  p_prime := F.p_prime
  p_nonunit := F.p_nonunit
  pπ := by
    intro R hR
    obtain ⟨R0, hR0, hd⟩ := (hM.var hW).2.2.1.1 R hR
    exact Submodule.subset_span ⟨R0, hR0, hd, F.pπ R0 hR0⟩
  πdeg0 := by
    intro R hR
    obtain ⟨A, hA, hAinv, hRA, hAX⟩ := (hM.var hW).2.1 R hR
    obtain ⟨S, -, hgen, hhom, -, -⟩ :=
      hI.inv_fin (hM.var hW).2.2.2.1.1 (hM.var hW).2.2.2.1.2.1 hA hAinv hAX
    refine ⟨A, hA, hAinv, hRA, hAX, S, hgen.1, fun f hf => ?_, hgen.2⟩
    obtain ⟨l, hl⟩ := hhom f hf
    rwa [Subsingleton.elim l 0] at hl

section
variable (hI : IdealSheafProperties k) (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) (W : PointSpace k K) (hW : F.IsBlowupModel W)
include hI hM hW

@[simp] theorem modelFrame_space : (modelFrame hI hM F W hW).X = W := rfl
@[simp] theorem modelFrame_boundaryIdeal : (modelFrame hI hM F W hW).π = pullback F.X F.π := rfl
@[simp] theorem modelFrame_grading : (modelFrame hI hM F W hW).G = F.G := rfl
@[simp] theorem modelFrame_residueChar : (modelFrame hI hM F W hW).p = F.p := rfl

theorem modelFrame_tube (A : PointSpace k K) : (modelFrame hI hM F W hW).tube A = F.tube A := by
  ext w
  show (w.R ∈ W ∧ (1 : K) ∈ pullback F.X F.π w.R ∧ _) ↔ (w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ _)
  rw [← and_assoc, ← and_assoc, (hM.var hW).2.2.2.2.2 w.R]

theorem pullback_pullback_boundaryIdeal_of_mem {R : Subalgebra k K} (hR : R ∈ W) : pullback W (pullback F.X F.π) R = pullback F.X F.π R :=
  hI.pull_self (hM.var hW).1 (hM.var hW).2.2.2.1.1 hR

theorem modelFrame_isAdmissibleIdeal_iff (J : IdealSheaf k K) : (modelFrame hI hM F W hW).IsAdmissibleIdeal W J ↔ F.IsAdmissibleIdeal W J := by
  show (IsCoherentIdeal _ J ∧ F.G.IsHomogeneousIdeal _ J ∧ IsCosupportedIn _ J (pullback W (pullback F.X F.π))) ↔
    (IsCoherentIdeal _ J ∧ F.G.IsHomogeneousIdeal _ J ∧ IsCosupportedIn _ J (pullback F.X F.π))
  have : IsCosupportedIn W J (pullback W (pullback F.X F.π)) ↔ IsCosupportedIn W J (pullback F.X F.π) := by
    unfold IsCosupportedIn
    refine forall₂_congr fun R hR => ?_
    rw [pullback_pullback_boundaryIdeal_of_mem hI hM F W hW hR]
  rw [this]

theorem modelFrame_normSphere (hP : ValuativePointProperties k) : (modelFrame hI hM F W hW).normSphere = F.normSphere := by
  ext w
  constructor
  · rintro ⟨ht, hn⟩
    have ht' : w ∈ F.tube F.X := by
      rw [← (hM.var hW).2.2.2.2.1, ← modelFrame_tube hI hM F W hW]; exact ht
    refine ⟨ht', ?_⟩
    obtain ⟨-, -, R, hR, hc⟩ := ht
    rw [← hn]
    exact (hP.norm_pull F.var (hM.var hW).1 (hM.var hW).2.2.1.1 F.idl ⟨R, hR, hc⟩).symm
  · rintro ⟨ht, hn⟩
    obtain ⟨R, ⟨hR, hc⟩, -⟩ := hM.centre hW ht
    refine ⟨?_, ?_⟩
    · rw [modelFrame_tube]; show w ∈ F.tube W; rw [(hM.var hW).2.2.2.2.1]; exact ht
    · show idealNorm W (pullback F.X F.π) w = _
      rw [← hn]
      exact hP.norm_pull F.var (hM.var hW).1 (hM.var hW).2.2.1.1 F.idl ⟨R, hR, hc⟩

theorem exists_isCentredAt_of_mem_normSphere {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) : ∃ R ∈ W, w.IsCentredAt R := by
  obtain ⟨R, ⟨hR, hc⟩, -⟩ := hM.centre hW hw.1
  exact ⟨R, hR, hc⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelFrame
